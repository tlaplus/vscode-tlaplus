import * as assert from 'assert';
import * as http from 'http';
import * as os from 'os';
import * as path from 'path';
import { ChildProcess } from 'child_process';
import { EventEmitter } from 'events';
import { MCPServer } from '../../../src/lm/MCPServer';
import * as checkModel from '../../../src/commands/checkModel';
import * as common from '../../../src/common';
import * as tla2tools from '../../../src/tla2tools';
import { ToolProcessInfo } from '../../../src/tla2tools';
import { SpecFiles } from '../../../src/model/check';

class MockProcess extends EventEmitter {
    public stdout = new EventEmitter();
    public stderr = new EventEmitter();
    public killed = false;
    public exitCode: number | null = null;
    public signalCode: NodeJS.Signals | null = null;
    public pid = 99999;

    kill(): boolean {
        this.killed = true;
        this.emit('killed');
        return true;
    }
}

interface TlcRun {
    extraOpts: string[];
    extraJavaOpts: string[];
    process: MockProcess;
}

type Mutable<T> = { -readonly [K in keyof T]: T[K] };
type PathChecks = {
    resolveFilePath(fileName: string): string;
    validateWorkspacePath(absolutePath: string): string;
};

async function listening(server: MCPServer): Promise<{ host: string; port: number }> {
    const httpServer = (server as unknown as { mcpServer?: http.Server }).mcpServer;
    assert.ok(httpServer, 'MCP HTTP server should be created');
    if (!httpServer.listening) {
        await new Promise<void>(resolve => httpServer.once('listening', () => resolve()));
    }
    const address = httpServer.address();
    assert.ok(address && typeof address === 'object');
    return { host: address.address, port: address.port };
}

function post(
    target: { host: string; port: number },
    body: unknown,
    headers: Record<string, string> = {}
): { response: Promise<{ status: number | undefined; body: string }>; request: http.ClientRequest } {
    let request!: http.ClientRequest;
    const response = new Promise<{ status: number | undefined; body: string }>((resolve, reject) => {
        request = http.request({
            hostname: target.host,
            port: target.port,
            path: '/mcp',
            method: 'POST',
            headers: {
                'Content-Type': 'application/json',
                'Accept': 'application/json, text/event-stream',
                ...headers
            }
        }, res => {
            let text = '';
            res.setEncoding('utf8');
            res.on('data', chunk => { text += chunk; });
            res.on('end', () => resolve({ status: res.statusCode, body: text }));
        });
        request.on('error', reject);
        request.end(JSON.stringify(body));
    });
    return { response, request };
}

function callTlcTool(name: string, args: Record<string, unknown>) {
    return {
        jsonrpc: '2.0',
        id: 1,
        method: 'tools/call',
        params: { name, arguments: { fileName: tlaFile, ...args } }
    };
}

function callTlcCheck(args: Record<string, unknown>) {
    return callTlcTool('tlaplus_mcp_tlc_check', args);
}

const tlaFile = path.join(os.tmpdir(), 'BrowserCaller.tla');

suite('MCP server refuses browser pages and trusts other callers', () => {
    let runs: TlcRun[];
    let tlcStarted: EventEmitter;
    let closeTlcAtOnce: boolean;
    let server: MCPServer;
    const restore: (() => void)[] = [];

    function replace<T extends object, K extends keyof T>(target: T, key: K, value: T[K]) {
        const mutable = target as Mutable<T>;
        const original = mutable[key];
        mutable[key] = value;
        restore.push(() => { mutable[key] = original; });
    }

    setup(() => {
        runs = [];
        tlcStarted = new EventEmitter();
        closeTlcAtOnce = true;
        const prototype = MCPServer.prototype as unknown as PathChecks;
        replace(prototype, 'resolveFilePath', (fileName: string) => fileName);
        replace(prototype, 'validateWorkspacePath', (absolutePath: string) => absolutePath);
        replace(common, 'exists', async () => true);
        replace(checkModel, 'getSpecFiles', async () => new SpecFiles(tlaFile, tlaFile.replace(/\.tla$/, '.cfg')));
        replace(checkModel.outChannel, 'bindTo', () => { /* no output channel in tests */ });
        replace(tla2tools, 'runTlc', async (
            _tla: string, _cfg: string, _prompt: boolean, extraOpts: string[] = [], extraJavaOpts: string[] = []
        ) => {
            const process = new MockProcess();
            runs.push({ extraOpts, extraJavaOpts, process });
            tlcStarted.emit('started', process);
            if (closeTlcAtOnce) {
                setImmediate(() => process.emit('close', 0));
            }
            return new ToolProcessInfo('tlc', process as unknown as ChildProcess);
        });
        server = new MCPServer(0);
    });

    teardown(() => {
        server.dispose();
        for (const run of runs) {
            run.process.emit('close', 0);
        }
        restore.splice(0).reverse().forEach(undo => undo());
    });

    for (const origin of ['http://attacker.example', 'http://localhost:3000', 'null']) {
        test(`A request from a web page (Origin ${origin}) is refused before any tool runs`, async () => {
            const target = await listening(server);
            const { response } = post(target, callTlcCheck({}), { Origin: origin });
            const { status } = await response;
            assert.strictEqual(status, 403);
            assert.strictEqual(runs.length, 0, 'TLC must not start for a request from a browser page');
        });
    }

    for (const host of ['localhost', '127.0.0.1', 'host.docker.internal']) {
        test(`A client without an Origin header reaches TLC through Host ${host}`, async () => {
            const target = await listening(server);
            const { response } = post(target, callTlcCheck({}), { Host: `${host}:${target.port}` });
            const { status } = await response;
            assert.strictEqual(status, 200);
            assert.strictEqual(runs.length, 1);
        });
    }

    test('A TLC tool call passes its TLC and Java options to TLC unchanged', async () => {
        const target = await listening(server);
        const extraOpts = ['-workers', 'auto', '-dumptrace', 'tlcTESpec', 'Trace.tla', '-metadir', 'meta'];
        const extraJavaOpts = ['-Xmx4g', '-XX:+HeapDumpOnOutOfMemoryError', '-Dtlc2.TLC.stopAfter=60'];
        await post(target, callTlcCheck({ extraOpts, extraJavaOpts })).response;
        assert.strictEqual(runs.length, 1);
        assert.deepStrictEqual(runs[0].extraOpts, ['-cleanup', '-modelcheck', ...extraOpts]);
        assert.deepStrictEqual(runs[0].extraJavaOpts.slice(0, extraJavaOpts.length), extraJavaOpts);
    });

    test('TLC stops when the client drops the request', async () => {
        closeTlcAtOnce = false;
        const target = await listening(server);
        const started = new Promise<MockProcess>(resolve => tlcStarted.once('started', resolve));
        const { request, response } = post(target, callTlcCheck({}));
        response.catch(() => { /* the request is dropped on purpose */ });
        const tlc = await started;
        const killed = new Promise<void>(resolve => tlc.once('killed', () => resolve()));
        request.destroy();
        await killed;
    });
});
