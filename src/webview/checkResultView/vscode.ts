import { vsCodeApi } from '../common/vscode_api';
import type { CheckResultViewRequest } from '../../model/webviewProtocol';
import type { Position } from './model';

const post = (message: CheckResultViewRequest) => vsCodeApi.postMessage(message);

class VSCodeWrapper {

    public openFile(filePath: string, location: Position) {
        post({
            command: 'openFile',
            filePath,
            location
        });
    }

    public stopProcess() {
        post({
            command: 'stop'
        });
    }

    public checkAgain() {
        post({
            command: 'runAgain'
        });
    }

    public showTlcOutput() {
        post({
            command: 'showTlcOutput'
        });
    }

    public debugCounterexample() {
        post({
            command: 'debugCounterexample'
        });
    }

    public openAIChat() {
        post({
            command: 'openAIChat'
        });
    }

    public showVariableValue(id: number) {
        post({
            command: 'showVariableValue',
            valueId: id
        });
    }

    public showInfoMessage(text: string) {
        post({
            command: 'showInfoMessage',
            text: text
        });
    }

    public showErrorMessage(text: string) {
        post({
            command: 'showErrorMessage',
            text: text
        });
    }

    public setState<T extends unknown | undefined>(newState: T) {
        return vsCodeApi.setState(newState);
    }

    public getState(): unknown {
        return vsCodeApi.getState();
    }
}

export const vscode = new VSCodeWrapper();
