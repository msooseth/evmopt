// Runs the wasm build like the site does and prints the optimised JSON or hex; CI diffs it against evmopt.
// Usage: node web/test.mjs <fork> <asm.json> | node web/test.mjs retsize <fork> <code.hex> (<K> [<byte>] | <calldata>...)
import { readFileSync } from 'node:fs';
import createEvmopt from './dist/evmopt.js';

const m = await createEvmopt();
const call = (fn, ...args) => {
  const ptrs = args.map(a => m.stringToNewUTF8(a));
  const r = m['_' + fn](...ptrs.map(BigInt));
  ptrs.forEach(p => m._free(BigInt(p)));
  const s = m.UTF8ToString(Number(r));
  m._free(r);
  return s;
};
if (m._web_init() !== 0) throw new Error('Lean initialisation failed');
if (process.argv[2] === 'retsize') {
  const [fork, code, ...rest] = process.argv.slice(3);
  const k = /^\d+$/.test(rest[0]) ? rest[0] : '';
  const low = k ? rest[1] ?? '' : '';
  const calls = k ? '' : rest.map(f => readFileSync(f, 'utf8').trim()).join('\n');
  const r = JSON.parse(call('web_retsize', fork, readFileSync(code, 'utf8'), k, low, calls));
  if (r.error) { console.error(r.error); process.exit(1); }
  process.stdout.write(r.code);
  process.exit(0);
}
const [fork, path] = process.argv.slice(2);
const input = readFileSync(path, 'utf8');
const blocks = JSON.parse(call('web_blocks', input));
if (blocks.error) { console.error(blocks.error); process.exit(1); }
const results = blocks.blocks.map(b =>
  JSON.parse(call('web_optimize_block', fork, JSON.stringify(b.items))).items ?? null);
console.log(call('web_rebuild', input, JSON.stringify(results)));
