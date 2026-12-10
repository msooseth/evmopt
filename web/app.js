const $ = id => document.getElementById(id);
const esc = s => s.replace(/[&<>]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' })[c]);
const wasm64 = WebAssembly.validate(new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 5, 3, 1, 4, 0]));
let workers = [], seq = 0, output = '';

function makeWorker() {
  const w = new Worker('worker.js', { type: 'module' });
  w.pending = new Map();
  w.onmessage = ({ data }) => { w.pending.get(data.id).resolve(data.result); w.pending.delete(data.id); };
  w.onerror = e => {
    for (const p of w.pending.values()) p.reject(new Error(e.message || 'the optimiser crashed'));
    w.pending.clear();
  };
  return w;
}

const call = (w, fn, ...args) => new Promise((resolve, reject) => {
  const id = seq++;
  w.pending.set(id, { resolve, reject });
  w.postMessage({ id, fn, args });
});

async function optimize() {
  const input = $('input').value.trim();
  if (!input) return;
  if (!workers.length) workers = Array.from({ length: Math.min(navigator.hardwareConcurrency || 4, 8) }, makeWorker);
  $('run').disabled = true;
  $('result').hidden = true;
  const t0 = performance.now();
  try {
    const parsed = JSON.parse(await call(workers[0], 'web_blocks', input));
    if (parsed.error) throw new Error(parsed.error);
    const blocks = parsed.blocks;
    if (!blocks.length) throw new Error('no assembly found: is this the output of solc --combined-json asm?');
    const results = new Array(blocks.length);
    let next = 0, done = 0;
    await Promise.all(workers.map(async w => {
      while (next < blocks.length) {
        const i = next++;
        results[i] = JSON.parse(await call(w, 'web_optimize_block', $('fork').value, JSON.stringify(blocks[i].items)));
        $('status').textContent = `${++done} / ${blocks.length} blocks, ${((performance.now() - t0) / 1000).toFixed(1)} s`;
      }
    }));
    output = await call(workers[0], 'web_rebuild', input, JSON.stringify(results.map(r => r.items ?? null)));
    render(blocks, results);
  } catch (e) {
    $('status').textContent = 'Error: ' + e.message;
  }
  $('run').disabled = false;
}

function render(blocks, results) {
  const per = new Map();
  const changed = [];
  blocks.forEach((b, i) => {
    const r = results[i], t = per.get(b.contract) ?? { n: 0, g: [0, 0], s: [0, 0] };
    t.n++; t.g[0] += r.gas[0]; t.g[1] += r.gas[1]; t.s[0] += r.bytes[0]; t.s[1] += r.bytes[1];
    per.set(b.contract, t);
    if (r.items) changed.push([b.contract, r]);
  });
  const saved = ([a, b]) => `${a} → ${b} <b>−${a - b}</b>`;
  $('totals').innerHTML = '<tr><th>contract</th><th>blocks</th><th>gas</th><th>bytes</th></tr>' +
    [...per].map(([c, t]) => `<tr><td>${esc(c)}</td><td>${t.n}</td>` +
      `<td>${saved(t.g)}</td><td>${saved(t.s)}</td></tr>`).join('');
  const sum = k => [0, 1].map(j => [...per.values()].reduce((a, t) => a + t[k][j], 0));
  const pct = ([a, b]) => (a ? (a - b) / a * 100 : 0).toFixed(1);
  const [g, s] = [sum('g'), sum('s')];
  $('summary').innerHTML = `Saved <b>${g[0] - g[1]} gas (${pct(g)}%)</b> and ` +
    `<b>${s[0] - s[1]} bytes (${pct(s)}%)</b> in ${blocks.length} blocks.`;
  $('nchanged').textContent = `${changed.length} block${changed.length === 1 ? '' : 's'} improved`;
  $('blocks').innerHTML = '<tr><th>contract</th><th>gas</th><th>original</th><th>optimised</th></tr>' +
    changed.map(([c, r]) => `<tr><td>${esc(c)}</td><td>${r.gas[0]} → ${r.gas[1]}</td>` +
      `<td><code>${esc(r.before)}</code></td><td><code>${esc(r.after)}</code></td></tr>`).join('');
  $('download').href = URL.createObjectURL(new Blob([output], { type: 'application/json' }));
  $('result').hidden = false;
}

$('file').onchange = async () => { $('input').value = await $('file').files[0].text(); };
$('run').onclick = optimize;
$('copy').onclick = () => navigator.clipboard.writeText(output);
if (!wasm64) {
  $('status').textContent = 'This browser lacks 64-bit WebAssembly (Chrome/Edge 133+, Firefox 134+ have it).';
  $('run').disabled = true;
}
