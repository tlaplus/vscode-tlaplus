import * as assert from 'assert';
import { PassThrough } from 'stream';
import { ProcessOutputHandler } from '../../src/outputHandler';

class LineRecorder extends ProcessOutputHandler<(string | null)[]> {
    constructor(source: PassThrough | string[]) {
        super(source, []);
    }

    protected handleLine(line: string | null): void {
        this.result.push(line);
    }
}

suite('Process Output Handler Test Suite', () => {

    test('Signals the end of output after an unterminated last line', async () => {
        const stream = new PassThrough();
        const recorder = new LineRecorder(stream);
        stream.end('first\nlast');
        assert.deepStrictEqual(await recorder.readAll(), ['first', 'last', null]);
    });

    test('Decodes a multi-byte character split across chunks', async () => {
        const stream = new PassThrough();
        const recorder = new LineRecorder(stream);
        const bytes = Buffer.from('x ∈ S\n');
        stream.write(bytes.subarray(0, 3));
        stream.end(bytes.subarray(3));
        assert.deepStrictEqual(await recorder.readAll(), ['x ∈ S', null]);
    });

    test('Resolves when the stream ended before readAll was called', async () => {
        const stream = new PassThrough();
        const recorder = new LineRecorder(stream);
        stream.end('done\n');
        await new Promise(resolve => stream.once('end', resolve));
        assert.deepStrictEqual(await recorder.readAll(), ['done', null]);
    });

    test('Signals the end of output and rejects when the stream fails', async () => {
        const stream = new PassThrough();
        const recorder = new LineRecorder(stream);
        stream.write('partial');
        stream.destroy(new Error('boom'));
        await assert.rejects(recorder.readAll(), /boom/);
        assert.deepStrictEqual(recorder['result'], ['partial', null]);
    });

    test('Resolves readAll for a line array source', async () => {
        const recorder = new LineRecorder(['a', 'b']);
        assert.deepStrictEqual(await recorder.readAll(), ['a', 'b', null]);
    });
});
