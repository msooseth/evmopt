import createEvmopt from './evmopt.js';

const ready = createEvmopt().then(m => {
  if (m._web_init() !== 0) throw new Error('Lean initialisation failed');
  return m;
});

// wasm64: pointers cross the boundary as BigInt
onmessage = async ({ data: { id, fn, args } }) => {
  const m = await ready;
  const ptrs = args.map(a => m.stringToNewUTF8(a));
  const r = m['_' + fn](...ptrs.map(BigInt));
  ptrs.forEach(p => m._free(BigInt(p)));
  postMessage({ id, result: m.UTF8ToString(Number(r)) });
  m._free(r);
};
