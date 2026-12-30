import * as cp from 'child_process';
import { ChildProcess, spawn } from 'child_process';
import * as fs from 'fs';
import * as fsp from 'fs/promises';
import * as path from 'path';
import { PassThrough, Readable, Transform } from 'stream';
import { StringDecoder } from 'string_decoder';
import * as paths from './paths';
import * as vscode from 'vscode';
import { CFG_TLC_STATISTICS_TYPE, ShareOption } from './commands/tlcStatisticsCfg';
import { pathToUri } from './common';
import { ToolOutputChannel } from './outputChannels';
import { JavaVersionParser } from './parsers/javaVersion';

// CFG_EXTENSION can be used to fetch all the settings for this extension
const CFG_EXTENSION = '@ext:tlaplus.vscode-ide';

const CFG_JAVA_HOME = 'tlaplus.java.home';
const CFG_JAVA_OPTIONS = 'tlaplus.java.options';
const CFG_TLC_OPTIONS = 'tlaplus.tlc.modelChecker.options';
const CFG_PLUSCAL_OPTIONS = 'tlaplus.pluscal.options';
const CFG_TLC_OPTIONS_PROMPT = 'tlaplus.tlc.modelChecker.optionsPrompt';
const CFG_TLA_PDF_NUMBER_LINES = 'tlaplus.pdf.numberLines';
const CFG_TLA_PDF_NO_PCAL_SHADE = 'tlaplus.pdf.noPcalShade';
const CFG_TLA_PDF_COMMENTS_SHADE = 'tlaplus.pdf.commentsShade';
const CFG_TLA_PDF_COMMENTS_SHADE_COLOR = 'tlaplus.pdf.commentsShadeColor';

const VAR_TLC_SPEC_NAME = /\$\{specName\}/g;
const VAR_TLC_MODEL_NAME = /\$\{modelName\}/g;

const NO_ERROR = 0;
const MIN_TLA_ERROR = 10;           // Exit codes not related to tooling start from this number
const LOWEST_JAVA_VERSION = 8;
const DEFAULT_GC_OPTION = '-XX:+UseParallelGC';
export const TLA_CMODS_LIB_NAME = 'CommunityModules-deps.jar';
export const TLA_TOOLS_LIB_NAME = 'tla2tools.jar';
const TLA_TOOLS_LIB_NAME_END_UNIX = '/' + TLA_TOOLS_LIB_NAME;
const TLA_TOOLS_LIB_NAME_END_WIN = '\\' + TLA_TOOLS_LIB_NAME;
const toolsJarPath = path.resolve(__dirname, '../tools/' + TLA_TOOLS_LIB_NAME);
const cmodsJarPath = path.resolve(__dirname, '../tools/' + TLA_CMODS_LIB_NAME);
const javaCmd = 'java' + (process.platform === 'win32' ? '.exe' : '');
const javaVersionChannel = new ToolOutputChannel('TLA+ Java version');
const TLA_TOOLS_STANDARD_MODULES = '/tla2sany/StandardModules';
const TLA_TOOLS_PLUSCAL_PARAM_SKIP_CFG_CREATION = '-nocfg';

let lastUsedJavaHome: string | undefined;
let cachedJavaPath: string | undefined;

let supressConfigWarnings = false;

export enum TlaTool {
    PLUS_CAL = 'pcal.trans',
    REPL = 'tlc2.REPL',
    SANY = 'tla2sany.SANY',
    XMLExporter = 'tla2sany.xml.XMLExporter',
    TLC = 'tlc2.TLC',
    TEX = 'tla2tex.TLA'
}

/**
 * Owns a spawned tool process and exposes its stdout and stderr merged into one UTF-8 stream.
 * The streams are merged at line boundaries, so a line from one never splits a line of the other.
 * `mergedOutput` ends once both stdio streams have closed and all their data has been written,
 * so consumers must wait for its `end`, not for the process `close`, to see the complete output.
 */
export class ToolProcessInfo {
    readonly mergedOutput = new PassThrough();

    /**
     * @param failure Settles when the process has closed: with an error if the tool could not do its job,
     * so that its output says nothing about the module. A tool that rejects the module has not failed.
     */
    constructor(
        readonly commandLine: string,
        readonly process: ChildProcess,
        readonly failure: Promise<ToolingError | undefined> = Promise.resolve(undefined)
    ) {
        const sources = [process.stdout, process.stderr]
            .filter((s): s is Readable => typeof s?.pipe === 'function');
        if (sources.length === 0) {
            process.once('close', () => this.mergedOutput.end());
            return;
        }
        let open = sources.length;
        for (const source of sources) {
            const lines = completeLines();
            lines.pipe(this.mergedOutput, { end: false });
            lines.once('end', () => {
                open--;
                if (open === 0) {
                    this.mergedOutput.end();
                }
            });
            source.pipe(lines, { end: false });
            // 'close' also covers a source destroyed by an error, which never emits 'end'.
            if (source.closed) {
                lines.end();
            } else {
                source.once('close', () => lines.end());
            }
        }
    }
}

/**
 * A transform that decodes UTF-8 and only emits whole lines; a final unterminated line is
 * emitted with a newline appended. Built per call so the web build, which stubs `stream`,
 * never evaluates it.
 */
function completeLines(): Transform {
    const decoder = new StringDecoder('utf8');
    let partial = '';
    return new Transform({
        transform(chunk: Buffer, _encoding, callback) {
            const text = partial + decoder.write(chunk);
            const cut = text.lastIndexOf('\n') + 1;
            partial = text.substring(cut);
            callback(null, cut > 0 ? text.substring(0, cut) : undefined);
        },
        flush(callback) {
            const rest = partial + decoder.end();
            callback(null, rest !== '' ? rest + '\n' : undefined);
        }
    });
}

/**
 * Thrown when there's some problem with Java or TLA+ tooling.
 */
export class ToolingError extends Error {
    constructor(message: string) {
        super(message);
    }
}

export class JavaVersion {
    static UNKNOWN_VERSION = '?';

    constructor(
        readonly version: string,
        readonly fullOutput: string[]
    ) { }
}

function makeTlaLibraryJavaOpt(): string {
    const libPaths = paths.moduleSearchPaths.
        getOtherPaths(paths.TLC).
        filter(p => !p.startsWith('jar:')). // TODO: Support archive paths as well.
        join(path.delimiter);
    return '-DTLA-Library=' + libPaths;
}

export async function runPlusCal(tlaFilePath: string): Promise<ToolProcessInfo> {
    const customOptions = getConfigOptions(CFG_PLUSCAL_OPTIONS);
    return runTool(
        TlaTool.PLUS_CAL,
        tlaFilePath,
        buildPlusCalOptions(tlaFilePath, customOptions),
        [],
        false
    );
}

export async function runSany(tlaFilePath: string): Promise<ToolProcessInfo> {
    return runTool(
        TlaTool.SANY,
        tlaFilePath,
        [path.basename(tlaFilePath)],
        [makeTlaLibraryJavaOpt()],
        false
    );
}

export async function runXMLExporter(
    uri: vscode.Uri, showFailure: boolean = true, includeExtendedModules: boolean = false
): Promise<ToolProcessInfo> {
    // If the URI scheme is our 'jarfile' scheme, SANY accepts the file name as is.
    // Otherwise, we need to convert it to a file system path.
    const fsPath = uri.scheme === 'jarfile' ? path.basename(uri.fsPath) : uri.fsPath;

    const toolOptions = ['-o', '-u']; // -o turns XML schema validation off. -u removes comment markup from pre-comments.
    if (!includeExtendedModules) {
        toolOptions.push('-r'); // -r restricts to current module only
    }
    toolOptions.push(path.basename(fsPath));

    return runTool(
        TlaTool.XMLExporter,
        fsPath,
        toolOptions,
        [makeTlaLibraryJavaOpt()],
        showFailure
    );
}

export function buildTexOptions(
    tlaFilePath: string,
    shadeComments: boolean,
    commentColor: number,
    numberLines: boolean,
    noPcalShade: boolean,
    latexCommand?: string): string[] {
    const toolArgs = [path.basename(tlaFilePath)];

    if (latexCommand) {
        toolArgs.unshift('-latexCommand', latexCommand);
    }

    if (shadeComments) {
        toolArgs.unshift('-nops',
            '-shade',
            '-grayLevel',
            commentColor.toString());
    }

    if (numberLines) {
        toolArgs.unshift('-number');
    }

    if (noPcalShade) {
        toolArgs.unshift('-noPcalShade');
    }
    return toolArgs;
}

export async function runTex(tlaFilePath: string, latexCommand?: string): Promise<ToolProcessInfo> {
    const shadeComments = vscode.workspace.getConfiguration().get<boolean>(CFG_TLA_PDF_COMMENTS_SHADE, true);
    const commentColor = vscode.workspace.getConfiguration().get<number>(CFG_TLA_PDF_COMMENTS_SHADE_COLOR, 0.85);
    const numberLines = vscode.workspace.getConfiguration().get<boolean>(CFG_TLA_PDF_NUMBER_LINES, false);
    const noPcalShade = vscode.workspace.getConfiguration().get<boolean>(CFG_TLA_PDF_NO_PCAL_SHADE, false);

    const options = buildTexOptions(tlaFilePath, shadeComments, commentColor, numberLines, noPcalShade, latexCommand);

    return runTool(
        TlaTool.TEX,
        tlaFilePath,
        options,
        []
    );
}

export async function runReplTerminal(): Promise<void> {
    const javaPath = await obtainJavaPath();
    const args = buildJavaOptions(getConfigOptions(CFG_JAVA_OPTIONS), toolsJarPath);
    args.push(TlaTool.REPL);
    vscode.window.createTerminal({ shellPath: javaPath, shellArgs: args }).show();
}

export async function runTlc(
    tlaFilePath: string,
    cfgFilePath: string,
    showOptionsPrompt: boolean,
    extraOpts: string[] = [],
    extraJavaOpts: string[] = []
): Promise<ToolProcessInfo | undefined> {
    const promptedOptions = await getTlcOptions(showOptionsPrompt);
    if (promptedOptions === undefined) {
        // Command cancelled by user
        return undefined;
    }
    const customOptions = extraOpts.concat(promptedOptions);
    const javaOptions = [makeTlaLibraryJavaOpt()];
    const shareStats = vscode.workspace.getConfiguration().get<ShareOption>(CFG_TLC_STATISTICS_TYPE);
    if (shareStats !== ShareOption.DoNotShare) {
        javaOptions.push('-Dtlc2.TLC.ide=vscode');
    }
    return runTool(
        TlaTool.TLC,
        tlaFilePath,
        await buildTlcOptions(tlaFilePath, cfgFilePath, customOptions),
        javaOptions.concat(extraJavaOpts)
    );
}

/**
 * @param showFailure Pass `false` if the caller reports `ToolProcessInfo.failure` itself.
 */
async function runTool(
    toolName: string,
    filePath: string,
    toolOptions: string[],
    javaOptions: string[],
    showFailure: boolean = true
): Promise<ToolProcessInfo> {
    // log the arugments:
    //console.log(toolName + ': ' + filePath + ' ' + toolOptions.join(' ') + ' ' + javaOptions.join(' '));
    const javaPath = await obtainJavaPath();
    // TODO: Merge cfgOptions with javaOptions to avoid complete overrides.
    const cfgOptions = getConfigOptions(CFG_JAVA_OPTIONS);
    const args = buildJavaOptions(cfgOptions, toolsJarPath).concat(javaOptions);
    args.push(toolName);
    toolOptions.forEach(opt => args.push(opt));
    return await new Promise<ToolProcessInfo>((resolve, reject) => {
        const proc = spawn(javaPath, args, { cwd: path.dirname(filePath) });

        const cleanup = () => {
            proc.removeListener('error', onError);
            proc.removeListener('spawn', onSpawn);
        };

        const onError = (err: Error) => {
            cleanup();
            reject(new ToolingError(`Failed to launch ${toolName} using "${javaPath}": ${err.message}`));
        };

        const onSpawn = () => {
            cleanup();
            const failure = watchForFailure(proc, toolName);
            if (showFailure) {
                void failure.then(err => err && vscode.window.showErrorMessage(err.message));
            }
            resolve(new ToolProcessInfo(buildCommandLine(javaPath, args), proc, failure));
        };

        proc.once('error', onError);
        proc.once('spawn', onSpawn);
    });
}

export function moduleSearchPaths(): string[] {
    // In the Java ecosystem, paths often use the jar:file:... scheme. However, many non-Java environments—such as
    // JavaScript/TypeScript—do not handle this scheme correctly. To avoid compatibility issues, we use the
    // jarfile:... scheme instead, even though tools like TLC/SANY still emit jar:file:... in places such as their
    // startup banners.
    return [
        'jarfile:' + toolsJarPath + '!' + TLA_TOOLS_STANDARD_MODULES,
        'jarfile:' + cmodsJarPath + '!' + '/'
    ];
}

/**
 * Kills the given process.
 */
export function stopProcess(p: cp.ChildProcess): void {
    if (!p.killed) {
        p.kill('SIGINT');
    }
}

export function getJavaPath(): string {
    const javaHome = vscode.workspace.getConfiguration().get<string>(CFG_JAVA_HOME);
    if (cachedJavaPath && javaHome === lastUsedJavaHome) {
        return cachedJavaPath;
    }
    const javaPath = buildJavaPath();
    cachedJavaPath = javaPath;
    lastUsedJavaHome = javaHome;
    return javaPath;
}

async function obtainJavaPath(): Promise<string> {
    const javaPath = getJavaPath();
    await checkJavaVersion(javaPath);
    return javaPath;
}

/**
 * Builds path to the Java executable based on the configuration.
 */
function buildJavaPath(): string {
    const javaHome = vscode.workspace.getConfiguration().get<string>(CFG_JAVA_HOME);
    if (javaHome) {
        const javaExec = buildJavaPathFromHome(javaHome);
        if (!javaExec) {
            throw new ToolingError(`Java executable not found in "${javaHome}". Check the Java Home setting.`);
        }
        return javaExec;
    }

    const envHomes = collectJavaHomesFromEnv();
    for (const envHome of envHomes) {
        const javaExec = buildJavaPathFromHome(envHome);
        if (javaExec) {
            return javaExec;
        }
    }

    // Fall back to resolving java from PATH
    return javaCmd;
}

/**
 * Builds a full path to the Java executable given a JAVA_HOME-like path.
 * Returns undefined when the computed path does not exist.
 */
function buildJavaPathFromHome(javaHome: string): string | undefined {
    const homeUri = pathToUri(javaHome);
    const candidate = path.join(homeUri.fsPath, 'bin', javaCmd);
    return fs.existsSync(candidate) ? candidate : undefined;
}

/**
 * Collects possible Java home locations from environment variables commonly
 * set on CI machines (including GitHub Actions on Windows).
 */
function collectJavaHomesFromEnv(): string[] {
    const envVars = [
        'JAVA_HOME',
        'JDK_HOME',
        'JAVA_HOME_21_X64',
        'JAVA_HOME_17_X64',
        'JAVA_HOME_11_X64',
        'JAVA_HOME_8_X64'
    ];
    const seen = new Set<string>();
    const homes: string[] = [];
    envVars.forEach((name) => {
        const val = process.env[name];
        if (val && !seen.has(val)) {
            homes.push(val);
            seen.add(val);
        }
    });
    return homes;
}

/**
 * Builds an array of options to pass to Java process when running TLA tools.
 */
export function buildJavaOptions(customOptions: string[], defaultClassPath: string): string[] {
    const opts = customOptions.slice(0);
    mergeClassPathOption(opts, defaultClassPath);
    mergeGCOption(opts, DEFAULT_GC_OPTION);
    return opts;
}

export function buildConfigJavaOptions(): string[] {
    const opts = getConfigOptions(CFG_JAVA_OPTIONS).slice(0);
    mergeClassPathOption(opts, toolsJarPath);
    mergeGCOption(opts, DEFAULT_GC_OPTION);
    return opts;
}

/**
 * Builds the trace file path for TLC dump with structured filename.
 * Pattern: {modelName}_trace_T{timestamp}_F{fp}_W{workers}_M{mode}.tlc
 */
async function buildTraceFilePath(
    cfgFilePath: string,
    customOptions: string[],
    fpValue: number | undefined
): Promise<string> {
    const modelName = path.parse(cfgFilePath).name;
    const traceDir = path.dirname(cfgFilePath);

    // Try to create the trace directory if it doesn't exist
    // Using recursive: true creates parent directories and doesn't fail if already exists
    try {
        await fsp.mkdir(traceDir, { recursive: true });
    } catch (err) {
        // Silently ignore directory creation errors - TLC will report if it can't write the trace
        console.debug(`Could not create trace directory: ${err}`);
    }

    // Extract parameters from options
    const timestamp = new Date().toISOString().replace(/[:.]/g, '-').replace('T', '_').substring(0, 19);
    const fp = fpValue !== undefined ? fpValue : 0;

    // Extract workers from options (default to 1 if not present)
    const workersIndex = customOptions.indexOf('-workers');
    const workers = (workersIndex >= 0 && workersIndex < customOptions.length - 1)
        ? customOptions[workersIndex + 1]
        : '1';

    // Mode is always 'bfs' for non-simulation mode
    const mode = 'bfs';

    // Build filename: {modelName}_trace_T{timestamp}_F{fp}_W{workers}_M{mode}.tlc
    const traceFileName = `${modelName}_trace_T${timestamp}_F${fp}_W${workers}_M${mode}.tlc`;
    const traceFilePath = path.join(traceDir, traceFileName);

    return traceFilePath;
}

/**
 * Finds the latest trace file for a given TLA+ specification.
 * Trace files are stored alongside the model config and follow the naming pattern:
 * {modelName}_trace_T{timestamp}_F{fp}_W{workers}_M{mode}.tlc
 * 
 * @param tlaFilePath Path to the TLA+ specification file
 * @returns Path to the latest trace file, or undefined if none exists
 */
export async function findLatestTraceFile(
    tlaFilePath: string,
    cfgFilePath?: string
): Promise<string | undefined> {
    const modelName = cfgFilePath ? path.parse(cfgFilePath).name : path.basename(tlaFilePath, '.tla');
    const traceDir = cfgFilePath ? path.dirname(cfgFilePath) : path.join(path.dirname(tlaFilePath), '.vscode', 'tlc');
    
    try {
        const files = await fsp.readdir(traceDir);
        // Match files with pattern: {modelName}_trace_T{timestamp}_F{fp}_W{workers}_Mbfs.tlc
        // Timestamp format YYYY-MM-DD_HH-MM-SS comes from buildTraceFilePath()
        const tracePattern = new RegExp(
            `^${modelName}_trace_T(\\d{4}-\\d{2}-\\d{2}_\\d{2}-\\d{2}-\\d{2})` +
            '_F\\d+_W(?:\\d+|[aA][uU][tT][oO])_Mbfs\\.tlc$');
        const traceFiles = files
            .map(file => ({ file, match: file.match(tracePattern) }))
            .filter(({ match }) => match !== null)
            .sort((a, b) => {
                // Sort by timestamp (captured in group 1) - newest first
                const timestampA = a.match![1];
                const timestampB = b.match![1];
                return timestampB.localeCompare(timestampA);
            });
        
        if (traceFiles.length === 0) {
            return undefined;
        }
        
        return path.join(traceDir, traceFiles[0].file);
    } catch (err) {
        // Directory doesn't exist or other error - return undefined
        console.debug(`Could not find trace files: ${err}`);
        return undefined;
    }
}

/**
 * Extracts the fingerprint index from a trace file name.
 * Trace files follow the naming pattern: {specName}_trace_T{timestamp}_F{fp}_W{workers}_M{mode}.tlc
 *
 * @param traceFilePath Path to the trace file
 * @returns The fingerprint index, or undefined if it cannot be extracted
 */
export function extractFingerprintFromTrace(traceFilePath: string): number | undefined {
    const fileName = path.basename(traceFilePath);
    // Match the pattern _F{number}_
    const fpMatch = fileName.match(/_F(\d+)_/);
    if (fpMatch && fpMatch[1]) {
        return parseInt(fpMatch[1], 10);
    }
    return undefined;
}

/**
 * Builds an array of options to pass to the TLC tool.
 */
export async function buildTlcOptions(tlaFilePath: string, cfgFilePath: string, customOptions: string[]): Promise<string[]> {
    const custOpts = customOptions.map((opt) => {
        return opt
            .replace(VAR_TLC_SPEC_NAME, path.parse(tlaFilePath).name)
            .replace(VAR_TLC_MODEL_NAME, path.parse(cfgFilePath).name);
    });
    const opts = [path.basename(tlaFilePath), '-tool', '-modelcheck'];
    addValueOrDefault('-config', cfgFilePath, custOpts, opts);
    
    // For BFS mode (not -simulate), always set -fp to a random value between 0 and 130
    const isSimulateMode = custOpts.some(opt => opt.toLowerCase() === '-simulate');
    const isLoadTrace = custOpts.some(opt => opt.toLowerCase() === '-loadtrace');
    let fpValue: number | undefined;
    
    if (!isSimulateMode) {
        // Check if -fp is already present in custom options
        const fpIndex = custOpts.indexOf('-fp');
        if (fpIndex === -1) {
            // Generate random value between 0 and 130 (inclusive)
            fpValue = Math.floor(Math.random() * 131);
            opts.push('-fp', String(fpValue));
        } else if (fpIndex < custOpts.length - 1) {
            // Extract the fp value from custom options
            fpValue = parseInt(custOpts[fpIndex + 1], 10);
        }
    }
    
    // Add -dumptrace for BFS mode (not simulation) when not loading a trace
    if (!isSimulateMode && !isLoadTrace) {
        const traceFilePath = await buildTraceFilePath(cfgFilePath, custOpts, fpValue);
        opts.push('-dumptrace', 'tlc', traceFilePath);
    }
    
    return opts.concat(custOpts);
}

/**
 * Builds an array of options to pass to the PlusCal tool.
 */
export function buildPlusCalOptions(tlaFilePath: string, customOptions: string[]): string[] {
    const opts = customOptions.slice(0);
    opts.push(TLA_TOOLS_PLUSCAL_PARAM_SKIP_CFG_CREATION);
    opts.push(path.basename(tlaFilePath));
    return opts;
}

/**
 * Splits the given string into an array of command line arguments.
 */
export function splitArguments(str: string): string[] {
    const regEx = /(?:[^\s'"]+|"(?:\\.|[^"]|\s)*"|'(?:\\.|[^']|\s)*')/g;
    const matches = str.match(regEx);
    if (!matches) {
        return [];
    }
    return matches
        .map(opt => opt.trim())
        .filter(opt => opt !== '')
        .map(opt => removeQuotes(opt));         // This must not be put before throwing out empty strings
}

/**
 * Executes java -version and analyzes, if the version is 1.8 or higher.
 */
async function checkJavaVersion(javaPath: string) {
    const proc = spawn(javaPath, ['-version']);
    const parser = new JavaVersionParser(proc.stderr);
    const ver = await Promise.race([
        parser.readAll(),
        new Promise<JavaVersion>((_, reject) => {
            proc.once('error', (err) => {
                reject(new ToolingError(`Failed to start Java at "${javaPath}": ${err.message}`));
            });
        })
    ]);
    if (ver.version === JavaVersion.UNKNOWN_VERSION) {
        ver.fullOutput.forEach(line => console.debug(line));
        throw new ToolingError('Error while obtaining Java version. Check the Java Home setting.');
    }
    const majVersion = extractMajor(ver.version);
    if (majVersion >= LOWEST_JAVA_VERSION) {
        return;
    }
    vscode.window.showWarningMessage(
        `Unsupported Java version: ${ver.version}`,
        'Show Details'
    ).then(() => showJavaVersionOutput(javaPath, ver));
}

function addValueOrDefault(option: string, defaultValue: string, args: string[], realArgs: string[]) {
    realArgs.push(option);
    const idx = args.indexOf(option);
    if (idx < 0 || idx === args.length - 1) {
        realArgs.push(defaultValue);
    } else {
        realArgs.push(args[idx + 1]);
        args.splice(idx, 2);
    }
}

/**
 * Resolves when the given TLA+ tooling process closes, with an error if Java failed to run the tool
 * or something other than this extension killed it.
 */
function watchForFailure(proc: ChildProcess, toolName: string): Promise<ToolingError | undefined> {
    const stderr: Buffer[] = [];
    proc.stderr?.on('data', (chunk: Buffer) => {
        stderr.push(chunk);
    });
    return new Promise(resolve => {
        proc.once('close', (exitCode, signal) => {
            let reason: string | undefined;
            if (exitCode === null) {
                reason = proc.killed ? undefined : `killed by ${signal}`;
            } else if (exitCode !== NO_ERROR && exitCode < MIN_TLA_ERROR) {
                reason = `exit code ${exitCode}`;
            }
            resolve(reason === undefined ? undefined : new ToolingError(
                `Error running ${toolName} (${reason})\n${Buffer.concat(stderr).toString('utf8')}`));
        });
    });
}

function getConfigOptions(cfgName: string, defaultValue: string = ''): string[] {
    const allConfigs = vscode.workspace.getConfiguration().inspect<string>(cfgName);

    if (!supressConfigWarnings && allConfigs?.workspaceValue && allConfigs?.globalValue) {
        vscode.window
            .showWarningMessage(
                `Both workspace and global configurations found for ${cfgName}. Only the workspace configuration `
                + 'will be used.',
                'ok',
                'hide warnings',
                'open settings')
            .then(selection => {
                if (selection === 'hide warnings') {
                    supressConfigWarnings = true;
                } else if (selection === 'open settings') {
                    vscode.commands.executeCommand('workbench.action.openSettings', CFG_EXTENSION);
                }
            });
    }

    const optsString = allConfigs?.workspaceValue || allConfigs?.globalValue || defaultValue;

    return splitArguments(optsString);
}

/**
 * Gets the options for TLC. A prompt is shown to the user to confirm or modify the options iff both showPrompt and
 * the tlaplus.tlc.modelChecker.optionsPrompt settings are true. The options are pre-populated from the settings when
 * possible. User-enterred options are stored in the settings for future use.
 *
 * @param showPrompt Show a prompt to the user
 * @returns Array of string options for TLC, or undefined if the user cancelled the prompt
 */
export async function getTlcOptions(showPrompt: boolean): Promise<string[] | undefined> {
    // -config is not shown as an option by default so the same options can be used without modification across
    // multiple modules.
    const defaultOptions = '-workers 1 -coverage 1';
    const prevConfig = getConfigOptions(CFG_TLC_OPTIONS, defaultOptions);
    const prevConfigString = prevConfig.join(' ');

    const promptSetting = vscode.workspace.getConfiguration().get<boolean>(CFG_TLC_OPTIONS_PROMPT);

    const customOptions = showPrompt && promptSetting ?
        await vscode.window.showInputBox({
            value: prevConfigString,
            prompt: 'Additional options to pass to TLC.',
            // Ignoring focus changes allows users to click out to a different window to check potential TLC options
            // without getting rid of what they've typed so far.
            ignoreFocusOut: true,
        }) :
        prevConfigString;

    if (customOptions === undefined) {
        // Command cancelled by user
        return undefined;
    } else if (showPrompt) {
        // Save user-enterred options as new configuration to persist between sessions. If a workspace is open, the
        // configuration is saved at the workspace level. Otherwise it is saved at the global level.
        const workspaceOpen = vscode.workspace.name !== undefined;
        const configurationTarget = workspaceOpen ?
            vscode.ConfigurationTarget.Workspace :
            vscode.ConfigurationTarget.Global;
        if (customOptions) {
            vscode.workspace.getConfiguration().update(CFG_TLC_OPTIONS, customOptions, configurationTarget);
        } else {
            // Explicitly unset so global configurations are not always overwritten
            vscode.workspace.getConfiguration().update(CFG_TLC_OPTIONS, undefined, configurationTarget);
        }
    }
    return splitArguments(customOptions);
}

function buildCommandLine(programName: string, args: string[]): string {
    const line = [programName];
    args
        .map(arg => arg.indexOf(' ') >= 0 ? '"' + arg + '"' : arg)
        .forEach(arg => line.push(arg));
    return line.join(' ');
}

/**
 * Adds the default GC option if no custom one is provided.
 */
function mergeGCOption(options: string[], defaultGC: string) {
    const gcOption = options.find(opt => opt.startsWith('-XX:+Use') && opt.endsWith('GC'));
    if (!gcOption) {
        options.push(defaultGC);
    }
}

/**
 * Searches for -cp or -classpath option and merges its value with the default classpath.
 * Custom libraries must be given precedence over default ones.
 */
function mergeClassPathOption(options: string[], defaultClassPath: string) {
    let cpIdx = -1;
    for (let i = 0; i < options.length; i++) {
        const option = options[i];
        if (option === '-cp' || option === '-classpath') {
            cpIdx = i + 1;
            break;
        }
    }
    if (cpIdx < 0 || cpIdx >= options.length) {
        // No custom classpath provided, use the default one
        options.push('-cp', defaultClassPath);
        return;
    }
    let classPath = options[cpIdx];
    if (containsTlaToolsLib(classPath)) {
        return;
    }
    if (classPath.length > 0) {
        classPath += path.delimiter;
    }
    classPath += defaultClassPath;
    options[cpIdx] = classPath;
}

function containsTlaToolsLib(classPath: string): boolean {
    const paths = classPath.split(path.delimiter);
    for (const p of paths) {
        if (p === TLA_TOOLS_LIB_NAME
            || p.endsWith(TLA_TOOLS_LIB_NAME_END_UNIX)
            || p.endsWith(TLA_TOOLS_LIB_NAME_END_WIN)
        ) {
            return true;
        }
    }
    return false;
}

/**
 * Extracts the "major" Java version: 1.6.80 => 6, 1.8.202 => 8, 9.0.7 => 9, 11.0.6 => 11 etc.
 * @param version The full version as reported by `java -version`.
 */
function extractMajor(version: string): number {
    let majVer = version;
    if (majVer.startsWith('1.')) {
        majVer = majVer.substring(2);
    }
    const pIdx = majVer.indexOf('.');
    if (pIdx > 0) {
        majVer = majVer.substring(0, pIdx);
    }
    return parseInt(majVer, 10);
}

/**
 * Shows full Java version output in an Output channel.
 */
function showJavaVersionOutput(javaPath: string, ver: JavaVersion) {
    javaVersionChannel.clear();
    javaVersionChannel.appendLine(`${javaPath} -version`);
    ver.fullOutput.forEach(line => javaVersionChannel.appendLine(line));
    javaVersionChannel.revealWindow();
}

/**
 * Trims quotes from the given string.
 */
function removeQuotes(str: string): string {
    return str.length > 1 && (isQuoted(str, '"') || isQuoted(str, "'"))
        ? str.substring(1, str.length - 1)
        : str;
}

function isQuoted(str: string, q: string): boolean {
    return str.startsWith(q) && str.endsWith(q);
}
