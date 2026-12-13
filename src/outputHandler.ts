import { Readable } from 'stream';
import { StringDecoder } from 'string_decoder';
import { ParsingError } from './common';

const CHAR_RETURN = 13;

/**
 * Auxiliary class that reads chunks from the given stream or array, breaks data into lines
 * and sends them to the handling method line by line.
 * After the last line, `handleLine(null)` is always called exactly once, also when the source
 * ends without a trailing newline or fails.
 */
export abstract class ProcessOutputHandler<T> {
    protected result: T;
    private closed = false;
    private failure: { err: unknown } | undefined;
    private buf = '';
    private readonly decoder = new StringDecoder('utf8');
    private resolve?: (result: T) => void;
    private reject?: (err: unknown) => void;
    private readonly lines: string[] | undefined;

    constructor(source: Readable | string[] | null, initialResult: T) {
        if (source instanceof Readable) {
            source.on('data', chunk => this.handleData(chunk));
            source.on('end', () => this.finish());
            source.on('error', err => this.finish({ err }));
        } else {
            this.lines = source === null ? [] : source;
        }
        this.result = initialResult;
    }

    /**
     * Reads the source to the end, parsing all the lines.
     * Settles even if the source has already ended before this call.
     */
    async readAll(): Promise<T> {
        if (this.lines) {
            return this.readAllSync();
        }
        return new Promise((resolve, reject) => {
            this.resolve = resolve;
            this.reject = reject;
            if (this.closed) {
                this.settle();
            }
        });
    }

    /**
     * Handles the source synchronously.
     * For this method to work, the source of the lines must be an array of l.
     */
    readAllSync(): T {
        if (!this.lines) {
            throw new ParsingError('Cannot handle synchronously because the source is not a set of lines');
        }
        this.lines.forEach(l => {
            this.tryHandleLine(l);
        });
        this.tryHandleLine(null);
        return this.result;
    }

    protected abstract handleLine(line: string | null): void;

    protected handleError(err: unknown): void {
        // Do nothing by default
    }

    private handleData(chunk: Buffer | string) {
        if (this.closed) {
            return;
        }
        // StringDecoder keeps incomplete multi-byte sequences until the next chunk.
        const text = this.buf + (typeof chunk === 'string' ? chunk : this.decoder.write(chunk));
        const lines = text.split('\n');
        this.buf = lines.pop() ?? '';
        lines.forEach(line => this.tryHandleLine(line));
    }

    private finish(failure?: { err: unknown }) {
        if (this.closed) {
            return;
        }
        this.closed = true;
        const tail = this.buf + this.decoder.end();
        this.buf = '';
        if (tail !== '') {
            this.tryHandleLine(tail);
        }
        this.tryHandleLine(null);
        if (failure) {
            this.failure = failure;
            this.handleError(failure.err);
        }
        this.settle();
    }

    private settle() {
        if (this.failure) {
            this.reject?.(this.failure.err);
        } else {
            this.resolve?.(this.result);
        }
    }

    private tryHandleLine(line: string | null) {
        try {
            // On Windows, the last 0x0A character is still in the line, cut it off
            const eLine = line && line.charCodeAt(line.length - 1) === CHAR_RETURN
                ? line.substring(0, line.length - 1)
                : line;
            this.handleLine(eLine);
        } catch (err) {
            this.handleError(err);
            console.error(`Error handling output line: ${err}`);
        }
    }
}
