import type { Diagnostic, DiagnosticSeverity, Position, Range } from 'vscode';
import type { Location } from 'vscode-languageclient';
import type { Moment } from 'moment';
import type { ModelCheckResult } from './check';
import type { CoverageData } from './coverage';
import type { TlapsConfigChanged, TlapsProofStepDetails } from './tlaps';

/**
 * The shape a value has after `Webview.postMessage` serializes it to JSON: methods are gone,
 * and classes with a `toJSON` take that shape: `vscode.Range` becomes `[start, end]`, a `vscode.Diagnostic`
 * names its severity, and `Moment`/`Date` become ISO strings.
 */
export type Wire<T> =
    T extends Range ? [Wire<Position>, Wire<Position>] :
    T extends Diagnostic ? {
        severity: keyof typeof DiagnosticSeverity;
        message: string;
        range: Wire<Range>;
        source?: string;
        code?: Wire<Diagnostic['code']>;
    } :
    T extends Moment | Date ? string :
    T extends readonly (infer U)[] ? Wire<U>[] :
    T extends object ? { [K in keyof T as T[K] extends (...args: never[]) => unknown ? never : K]: Wire<T[K]> } :
    T;

export type CheckResultViewRequest =
    | { command: 'openFile'; filePath: string; location: Wire<Position> }
    | { command: 'stop' }
    | { command: 'runAgain' }
    | { command: 'showTlcOutput' }
    | { command: 'debugCounterexample' }
    | { command: 'openAIChat' }
    | { command: 'showVariableValue'; valueId: number }
    | { command: 'showInfoMessage'; text: string }
    | { command: 'showErrorMessage'; text: string };

export interface CheckResultViewUpdate {
    checkResult: ModelCheckResult;
}

export type CoverageViewRequest =
    | { type: 'ready' }
    | { type: 'refresh' }
    | { type: 'visualize' };

export type CoverageViewUpdate =
    | { type: 'update'; data: CoverageData }
    | { type: 'fileDeleted' };

export type ProofStepViewRequest =
    | { command: 'initialized' }
    | { command: 'showLocation'; location: Location };

export type ProofStepViewUpdate =
    | { command: 'tlapsProofStepDetails'; details: TlapsProofStepDetails | null }
    | { command: 'tlapsConfigChanged'; details: TlapsConfigChanged };
