import * as assert from 'assert';
import * as path from 'path';
import * as vscode from 'vscode';
import * as fs from 'fs';
import * as os from 'os';
import { parseSpec, transpilePlusCal } from '../../../src/commands/parseModule';
import { FileParameter, ParseModuleTool } from '../../../src/lm/SANYTool';
import * as main from '../../../src/main';

suite('Parsing when Java fails', () => {
    const configuration = () => vscode.workspace.getConfiguration('tlaplus.java');
    let tempDir: string;

    const writeModule = (name: string, body: string): vscode.Uri => {
        const filePath = path.join(tempDir, `${name}.tla`);
        fs.writeFileSync(filePath, `---- MODULE ${name} ----\n${body}\n====\n`);
        return vscode.Uri.file(filePath);
    };

    setup(() => {
        tempDir = fs.mkdtempSync(path.join(os.tmpdir(), 'tlaplus-java-failure-'));
    });

    teardown(async () => {
        await configuration().update('options', undefined, vscode.ConfigurationTarget.Global);
        await configuration().update('home', undefined, vscode.ConfigurationTarget.Global);
        fs.rmSync(tempDir, { recursive: true, force: true });
    });

    test('A JVM that does not start is an error, not a clean parse', async function() {
        this.timeout(30000);
        await configuration().update('options', '-Xbogus', vscode.ConfigurationTarget.Global);
        const uri = writeModule('Broken', 'A == 1 +');

        await assert.rejects(parseSpec(uri), /tla2sany\.SANY \(exit code 1\)[^]*Unrecognized option: -Xbogus/);
        await assert.rejects(transpilePlusCal(uri), /pcal\.trans \(exit code 1\)[^]*Unrecognized option: -Xbogus/);
    });

    test('A JVM that is killed is an error, not a clean parse', async function() {
        if (process.platform === 'win32') {
            this.skip();    // The fake java is a shell script.
        }
        this.timeout(30000);
        const java = path.join(tempDir, 'bin', 'java');
        fs.mkdirSync(path.dirname(java));
        fs.writeFileSync(java, '#!/bin/sh\n'
            + 'case "$*" in *-version*) echo \'openjdk version "17.0.1"\' >&2;; *) kill -9 $$;; esac\n',
        { mode: 0o755 });
        await configuration().update('home', tempDir, vscode.ConfigurationTarget.Global);

        await assert.rejects(parseSpec(writeModule('Spec', 'A == 1')), /tla2sany\.SANY \(killed by SIGKILL\)/);
    });

    test('The chat tool returns the Java error', async function() {
        this.timeout(30000);
        await configuration().update('options', '-Xbogus', vscode.ConfigurationTarget.Global);
        const options = {
            toolInvocationToken: undefined,
            input: { fileName: writeModule('Broken', 'A == 1 +').fsPath }
        } satisfies vscode.LanguageModelToolInvocationOptions<FileParameter>;
        // This copy of the module is not activated, so it has no diagnostic collection of its own.
        const mainMutable = main as { getDiagnostic: typeof main.getDiagnostic };
        const originalGetDiagnostic = mainMutable.getDiagnostic;
        const diagnostics = vscode.languages.createDiagnosticCollection('java-failure-test');
        mainMutable.getDiagnostic = () => diagnostics;

        try {
            const result = await new ParseModuleTool().invoke(options, new vscode.CancellationTokenSource().token);

            const text = result.content
                .map(part => part instanceof vscode.LanguageModelTextPart ? part.value : '').join();
            assert.match(text, /Unrecognized option: -Xbogus/);
        } finally {
            mainMutable.getDiagnostic = originalGetDiagnostic;
            diagnostics.dispose();
        }
    });

    test('A module that SANY rejects, or without PlusCal, still parses to messages', async function() {
        this.timeout(30000);
        const uri = writeModule('Broken', 'A == 1 +');

        // Both tools exit with 255 here: a verdict on the module, not a failure to run.
        assert.notStrictEqual((await parseSpec(uri)).dCollection.getMessages().length, 0);
        assert.strictEqual((await transpilePlusCal(uri)).getMessages().length, 0);
    });
});

suite('Parse Module Stream Merging Tests', () => {
    let tempDir: string;
    let diagnosticCollection: vscode.DiagnosticCollection;

    setup(() => {
        tempDir = fs.mkdtempSync(path.join(os.tmpdir(), 'tlaplus-test-'));
        diagnosticCollection = vscode.languages.createDiagnosticCollection('parseModule-test');
    });

    teardown(() => {
        diagnosticCollection.clear();
        diagnosticCollection.dispose();
        if (fs.existsSync(tempDir)) {
            fs.rmSync(tempDir, { recursive: true, force: true });
        }
    });

    test('ToolProcessInfo merges stdout and stderr streams with syntax errors', async function() {
        const isWin = process.platform === 'win32';
        this.timeout(isWin ? 60000 : 10000);

        // This test verifies that our stream merging implementation works correctly
        // by checking that SANY error messages are captured in the mergedOutput stream
        //
        // The module below produces 4 semantic errors when parsed by SANY:
        // - Unknown operator: `x'
        // - Unknown operator: `y'
        // - Unknown operator: `undefinedVar' (appears twice)
        //
        // These errors verify that stderr is being merged with stdout.
        // and regardless of where they are printed, they should appear.

        const moduleName = 'ParseError';
        const filePath = path.join(tempDir, `${moduleName}.tla`);
        const fileContent = `---- MODULE ParseError ----
EXTENDS Naturals

Foo == (x \\in {42}) /\\ (y \\in Nat)

Init == undefinedVar
Next == undefinedVar

Spec == Init /\\ Next
====`;

        fs.writeFileSync(filePath, fileContent, 'utf-8');

        const { runSany } = await import('../../../src/tla2tools');
        const procInfo = await runSany(filePath);

        // Capture data from merged stream
        let capturedOutput = '';
        procInfo.mergedOutput.on('data', (chunk) => {
            capturedOutput += chunk.toString();
        });

        // Wait for stream to end (production code ensures this happens)
        await new Promise<void>((resolve, reject) => {
            if (procInfo.mergedOutput.readableEnded) {
                resolve();
                return;
            }
            const timer = setTimeout(
                () => reject(new Error('mergedOutput did not end in time')),
                isWin ? 30000 : 5000
            );
            procInfo.mergedOutput.once('end', () => {
                clearTimeout(timer);
                resolve();
            });
        });

        // Verify that mergedOutput captured output
        assert.ok(capturedOutput.length > 0, 'mergedOutput should capture process output');

        // The output should contain SANY error messages (proving stderr is merged with stdout)
        const hasErrorMessage = capturedOutput.includes('line 4, col 9 to line 4, col 9 of module ParseError') &&
                                capturedOutput.includes('Unknown operator: `x') &&
                                capturedOutput.includes('*** Errors: 4');

        assert.ok(hasErrorMessage, `mergedOutput should contain error messages. Got: ${capturedOutput.substring(0, 300)}`);

        // Verify the semantic errors are captured
        const hasUndefinedVarError = capturedOutput.toLowerCase().includes('undefinedvar') ||
                                    capturedOutput.toLowerCase().includes('unknown') ||
                                    capturedOutput.toLowerCase().includes('identifier');
        assert.ok(hasUndefinedVarError,
            `Should capture SANY semantic errors about undefinedVar. Output: ${capturedOutput.substring(0, 500)}`);
    });

});
