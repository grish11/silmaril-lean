// Pass the word *as exported by Wasm*. No JS function implements a Forth digit.
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const vm = new WebAssembly.Module(readFileSync(new URL('forth.wasm', import.meta.url)));

// The caller may instantiate the dictionary with any imports it needs.
export function link(provider) {
  return new WebAssembly.Instance(vm, { dict: provider.exports }).exports.eval;
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const [file, code, input] = process.argv.slice(2);
  if (process.argv.length !== 5) {
    throw new Error('Usage: node run.mjs dictionary.wasm code input');
  }
  const cell = value => {
    const n = BigInt(value);
    if (n < -2147483648n || n > 4294967295n) throw new RangeError('Expected a 32-bit cell');
    return Number(n);
  };
  const provider = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(file)));
  console.log(link(provider)(cell(code), cell(input)).toString());
}
