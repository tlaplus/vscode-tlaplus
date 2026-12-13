import { Location } from 'vscode-languageclient';
import { vsCodeApi } from '../common/vscode_api';
import { ProofStateIcons } from '../../tlaps';
import type { ProofStepViewRequest } from '../../model/webviewProtocol';

const post = (message: ProofStepViewRequest) => vsCodeApi.postMessage(message);

// These are set on the initialization, inline in the HTML template.
declare const webviewProofStateNames: string[];
declare const webviewProofStateIcons: ProofStateIcons;

export const proofStateNames = webviewProofStateNames;
export const proofStateIcons = webviewProofStateIcons;

class VSCodeClient {

    public reportInitialized() {
        post({
            command: 'initialized'
        });
    }

    public showLocation(location: Location) {
        post({
            command: 'showLocation',
            location
        });
    }
}

export const vscodeClient = new VSCodeClient();
