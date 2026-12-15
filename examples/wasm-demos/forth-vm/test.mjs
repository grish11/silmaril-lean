// node examples/wasm-demos/forth-vm/test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const bytes = readFileSync(new URL("./forth.wasm", import.meta.url));
assert(WebAssembly.validate(bytes));
const module = new WebAssembly.Module(bytes);
assert.deepEqual(WebAssembly.Module.imports(module), []);
assert.deepEqual(WebAssembly.Module.exports(module), [{ name: "eval", kind: "function" }]);
const run = new WebAssembly.Instance(module).exports.eval;

// Read all eight slots, including zero padding. The array top is at the end.
function model(code, input) {
  const stack = [BigInt(input >>> 0)];
  for (let shift = 0; shift < 32; shift += 4) {
    const op = (code >>> shift) & 15;
    if (op === 0) continue;
    if (op === 7) return -1n;
    if (op >= 8) {
      stack.push(BigInt(op - 8));
    } else if (op <= 2) {
      if (stack.length === 0) return -2n;
      if (op === 1) stack.push(stack[stack.length - 1]);
      else stack.pop();
    } else {
      if (stack.length < 2) return -2n;
      const y = stack.pop();
      const x = stack.pop();
      if (op === 3) stack.push(y, x);
      else stack.push(BigInt.asUintN(32, op === 4 ? x + y : op === 5 ? x - y : x * y));
    }
    if (stack.length > 2) return -3n;
  }
  return stack.length === 1 ? stack[0] : -4n;
}

const examples = [
  [0, -1, 0xffffffffn],       // unsigned result
  [0x5b, 9, 6n],             // 9 3 -
  [0x53b, 9, 0xfffffffan],   // 9 3 swap -
  [0x49, -1, 0n],            // wrapping addition
  [0x61, -1, 1n],            // wrapping square
  [0xf0000002, 99, 7n],      // drop, six skips, push 7
  [0x7, 0, -1n],             // unknown word
  [0x12, 0, -2n],            // dup after drop
  [0x11, 0, -3n],            // dup twice
  [0x2, 0, -4n],             // empty final stack
  [0x1, 0, -4n],             // two final cells
  [0x74, 0, -2n],            // underflow before unknown word
  [0x7a9, 0, -3n],           // overflow before unknown word
  [0x117, 0, -1n],           // unknown word before overflow
];
for (const [code, input, expected] of examples) {
  assert.equal(model(code, input), expected, `model(0x${code.toString(16)}, ${input})`);
  assert.equal(run(code, input), expected, `eval(0x${code.toString(16)}, ${input})`);
}

// Every four-digit program alone and after "dup * 3 -" (0x5b61).
// The prefix leaves one cell (input² − 3 modulo 2³²) for the suffix.
const inputs = [0, 1, 0x76543210, 0x7fffffff, 0x80000000, -1];
let count = 0;
for (let program = 0; program < 0x10000; program++) {
  for (const code of [program, program * 0x10000 + 0x5b61]) {
    for (const input of inputs) {
      assert.equal(run(code, input), model(code, input), `eval(0x${code.toString(16)}, ${input})`);
      count++;
    }
  }
}
console.log(`Passed ${examples.length} examples and ${count} differential checks.`);
