// Differential tests of actual Wasm-to-Wasm calls against a list-stack machine.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { link } from './run.mjs';

function compile(path) {
  const bytes = readFileSync(new URL(path, import.meta.url));
  assert(WebAssembly.validate(bytes));
  return new WebAssembly.Module(bytes);
}

const vm = compile('forth.wasm');
assert.deepEqual(WebAssembly.Module.imports(vm), [{ module: 'dict', name: 'word', kind: 'function' }]);
assert.deepEqual(WebAssembly.Module.exports(vm), [{ name: 'eval', kind: 'function' }]);
const closed = new WebAssembly.Instance(compile('../forth-vm/forth.wasm')).exports.eval;
assert.throws(() => new WebAssembly.Instance(vm, { dict: {} }), WebAssembly.LinkError);
assert.throws(() => new WebAssembly.Instance(vm, { dict: { word: closed } }), WebAssembly.LinkError);

function spec(word, code, input) {
  const cells = [BigInt(input >>> 0)];
  for (let i = 0; i < 8; ++i) {
    const op = (code >>> (4 * i)) & 15;
    if (!op) continue;
    if (op >= 8) cells.push(BigInt(op - 8));
    else {
      const a = cells.pop();
      if (a === undefined) return -2n;
      if (op === 1) cells.push(a, a);
      else if (op === 7) cells.push(BigInt.asUintN(32, word(a)));
      else if (op !== 2) {
        const b = cells.pop();
        if (b === undefined) return -2n;
        if (op === 3) cells.push(a, b);
        else cells.push(BigInt.asUintN(32, op === 4 ? b + a : op === 5 ? b - a : b * a));
      }
    }
    if (cells.length > 2) return -3n;
  }
  return cells.length === 1 ? cells[0] : -4n;
}

const inc = link(new WebAssembly.Instance(compile('inc.wasm')));
const double = link(new WebAssembly.Instance(compile('double.wasm')));
assert.equal(inc(0x77, 7), 9n);
assert.equal(double(0x77, 7), 28n);
assert.equal(inc(0x77777777, -1), 7n);
assert.equal(double(0x77777777, -1), 0xffffff00n);
assert.equal(inc(0x579, 7), 5n); // push 1, increment top, subtract from 7
assert.equal(double(0x70000000, 21), 42n);

let comparisons = 0;
function compare(code, input) {
  const base = closed(code, input);
  for (const [evaluate, word] of [[inc, x => x + 1n], [double, x => 2n * x]]) {
    const actual = evaluate(code, input);
    assert.equal(actual, spec(word, code, input), `code=0x${code.toString(16)}, input=${input}`);
    if (base !== -1n) assert.equal(actual, base);
    ++comparisons;
  }
}
for (let c = 0; c < 65536; ++c) compare(c, 0xfffffff9);
let seed = 716;
function random32() {
  seed ^= seed << 13;
  seed ^= seed >>> 17;
  seed ^= seed << 5;
  return seed >>> 0;
}
for (let i = 0; i < 10000; ++i) compare(random32(), random32());

// Independent VM instances can share a stateful provider. Traps do not roll it back.
const counter = compile('counter.wasm');
const shared = new WebAssembly.Instance(counter);
const first = link(shared);
const second = link(shared);
assert.equal(first(0x72, 0), -2n);  // drop, then word on empty
assert.equal(first(0x711, 0), -3n); // overflow before word
assert.equal(first(0x74, 0), -2n);  // underflow before word
assert.equal(shared.exports.calls.value, 0);
assert.equal(first(0x77, 6), 9n);  // add 1 then 2
assert.equal(second(0x7, 6), 9n);  // add 3
assert.equal(first(0x71, 6), -4n); // called, but final depth two
assert.equal(shared.exports.calls.value, 4);
assert.throws(() => second(0x77, 0), WebAssembly.RuntimeError);
assert.equal(shared.exports.calls.value, 5); // mutation before trap, no sixth call
assert.equal(first(0x7, 6), 12n);
assert.equal(link(new WebAssembly.Instance(counter))(0x7, 6), 7n);

console.log(`Passed ${comparisons} Wasm/list-stack comparisons, ABI, shared-state and trap checks.`);
