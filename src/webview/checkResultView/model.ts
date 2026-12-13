import type * as vscode from 'vscode';
import type * as check from '../../model/check';
import type { DCollection as ExtDCollection } from '../../diagnostic';
import type { Wire } from '../../model/webviewProtocol';

export type ModelCheckResult = Wire<check.ModelCheckResult>;
export type SpecFiles = Wire<check.SpecFiles>;
export type ErrorInfo = Wire<check.ErrorInfo>;
export type WarningInfo = Wire<check.WarningInfo>;
export type ErrorTraceItem = Wire<check.ErrorTraceItem>;
export type CollectionValue = Wire<check.CollectionValue>;
export type MessageLine = Wire<check.MessageLine>;
export type OutputLine = Wire<check.OutputLine>;
export type CoverageItem = Wire<check.CoverageItem>;
export type InitialStateStatItem = Wire<check.InitialStateStatItem>;
export type DCollection = Wire<ExtDCollection>;
export type Position = Wire<vscode.Position>;
export type Range = Wire<vscode.Range>;
