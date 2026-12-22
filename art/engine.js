/* Mila songs - drawing engine. Everything on screen is drawn by code, frame by frame, as a pure function of song time. */
(() => {
'use strict';
const TAU = Math.PI * 2;
const clamp = (x, a = 0, b = 1) => x < a ? a : x > b ? b : x;
const lerp = (a, b, t) => a + (b - a) * t;
const inv = (a, b, x) => clamp((x - a) / (b - a));
const smooth = x => { x = clamp(x); return x * x * (3 - 2 * x); };
const ramp = (x, a, b) => smooth((x - a) / (b - a));
const ease = {
  in: x => { x = clamp(x); return x * x * x; },
  out: x => 1 - Math.pow(1 - clamp(x), 3),
  io: x => { x = clamp(x); return x < .5 ? 4 * x * x * x : 1 - Math.pow(-2 * x + 2, 3) / 2; },
  sine: x => .5 - .5 * Math.cos(Math.PI * clamp(x)),
  back: x => { x = clamp(x); const c = 1.5; return 1 + (c + 1) * Math.pow(x - 1, 3) + c * Math.pow(x - 1, 2); },
  expo: x => { x = clamp(x); return x === 1 ? 1 : 1 - Math.pow(2, -10 * x); },
};
/* damped spring from 0 to 1. t in seconds; f = bounces per second, z = damping (0.25 loose .. 0.9 tight) */
const spring = (t, f = 1.8, z = .42) => {
  if (t <= 0) return 0;
  const w = TAU * f, d = w * Math.sqrt(1 - z * z);
  return 1 - Math.exp(-z * w * t) * (Math.cos(d * t) + (z * w / d) * Math.sin(d * t));
};
const bump = (x, a, b) => { const m = (a + b) / 2; return x <= a || x >= b ? 0 : x < m ? smooth((x - a) / (m - a)) : smooth((b - x) / (b - m)); };
const rng = seed => { let a = (seed * 2654435761) >>> 0 || 1; return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; };
const hash = n => { const s = Math.sin(n * 127.1 + 311.7) * 43758.5453; return s - Math.floor(s); };
const noise = (x, seed = 0) => { const i = Math.floor(x), f = x - i, u = f * f * (3 - 2 * f); return lerp(hash(i + seed * 57.3), hash(i + 1 + seed * 57.3), u) * 2 - 1; };

/* ---------- color ---------- */
const cc = new Map();
const rgb = c => {
  if (Array.isArray(c)) return c;
  let v = cc.get(c); if (v) return v;
  let m;
  if (c[0] === '#') { let h = c.slice(1); if (h.length <= 4) h = [...h].map(x => x + x).join(''); v = [0, 2, 4].map(i => parseInt(h.slice(i, i + 2), 16)); v.push(h.length > 6 ? parseInt(h.slice(6, 8), 16) / 255 : 1); }
  else if ((m = c.match(/[\d.]+/g))) { v = m.slice(0, 4).map(Number); if (v.length < 4) v.push(1); }
  else throw new Error('color ' + c);
  cc.set(c, v); return v;
};
const css = v => `rgba(${v[0] | 0},${v[1] | 0},${v[2] | 0},${+v[3].toFixed(3)})`;
const mix = (a, b, t) => { a = rgb(a); b = rgb(b); t = clamp(t); return css([0, 1, 2, 3].map(i => lerp(a[i], b[i], t))); };
const alpha = (c, a) => { const v = rgb(c); return css([v[0], v[1], v[2], v[3] * a]); };
const dark = (c, k = .25) => mix(c, '#0b0a2a', k);
const light = (c, k = .25) => mix(c, '#fff6df', k);
const ramps = (stops, t) => { t = clamp(t) * (stops.length - 1); const i = Math.min(stops.length - 2, Math.floor(t)); return mix(stops[i], stops[i + 1], t - i); };

/* ---------- shapes: { d, p (Path2D), box [x,y,w,h] } ---------- */
const f1 = n => Math.round(n * 100) / 100;
class Sh {
  constructor(d, box) { this.d = d; this._b = box; }
  get p() { return this._p || (this._p = new Path2D(this.d)); }
  get box() { return this._b || (this._b = boxOf(this.d)); }
  get cx() { return this.box[0] + this.box[2] / 2; }
  get cy() { return this.box[1] + this.box[3] / 2; }
}
const lru = new Map();
const memo = (k, fn) => { let v = lru.get(k); if (v === undefined) { v = fn(); lru.set(k, v); if (lru.size > 900) lru.delete(lru.keys().next().value); } return v; };
const NS = 'http://www.w3.org/2000/svg';
const samplePath = (d, n) => memo('s' + n + d, () => {
  const e = document.createElementNS(NS, 'path'); e.setAttribute('d', d);
  const L = e.getTotalLength(), out = [];
  for (let i = 0; i < n; i++) { const q = e.getPointAtLength(L * i / n); out.push([q.x, q.y]); }
  return out;
});
const boxOf = d => memo('b' + d, () => { const q = samplePath(d, 60); let a = 1e9, b = 1e9, c = -1e9, e = -1e9; for (const [x, y] of q) { a = Math.min(a, x); b = Math.min(b, y); c = Math.max(c, x); e = Math.max(e, y); } return [a, b, c - a, e - b]; });
const P = d => memo('p' + d, () => new Sh(d));
const ell = (x, y, rx, ry = rx, rot = 0) => { const c = Math.cos(rot) * rx, s = Math.sin(rot) * rx, a = rot * 180 / Math.PI, m = Math.max(rx, ry); return new Sh(`M${f1(x - c)} ${f1(y - s)}A${f1(rx)} ${f1(ry)} ${f1(a)} 1 1 ${f1(x + c)} ${f1(y + s)}A${f1(rx)} ${f1(ry)} ${f1(a)} 1 1 ${f1(x - c)} ${f1(y - s)}Z`, rot ? [x - m, y - m, 2 * m, 2 * m] : [x - rx, y - ry, 2 * rx, 2 * ry]); };
const rr = (x, y, w, h, r = 0) => { r = Math.min(r, Math.abs(w) / 2, Math.abs(h) / 2); const q = f1; return new Sh(`M${q(x + r)} ${q(y)}H${q(x + w - r)}Q${q(x + w)} ${q(y)} ${q(x + w)} ${q(y + r)}V${q(y + h - r)}Q${q(x + w)} ${q(y + h)} ${q(x + w - r)} ${q(y + h)}H${q(x + r)}Q${q(x)} ${q(y + h)} ${q(x)} ${q(y + h - r)}V${q(y + r)}Q${q(x)} ${q(y)} ${q(x + r)} ${q(y)}Z`, [x, y, w, h]); };
const ptsBox = a => { let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9; for (const [x, y] of a) { if (x < x0) x0 = x; if (y < y0) y0 = y; if (x > x1) x1 = x; if (y > y1) y1 = y; } return [x0, y0, x1 - x0, y1 - y0]; };
const poly = (a, closed = true) => new Sh('M' + a.map(q => f1(q[0]) + ' ' + f1(q[1])).join('L') + (closed ? 'Z' : ''), ptsBox(a));
/* smooth curve through points (Catmull-Rom). k = tension 0..1 */
const curve = (a, closed = true, k = 1) => {
  const n = a.length, g = i => closed ? a[(i + n) % n] : a[clamp(i, 0, n - 1)];
  let d = `M${f1(a[0][0])} ${f1(a[0][1])}`;
  for (let i = 0; i < (closed ? n : n - 1); i++) { const p0 = g(i - 1), p1 = g(i), p2 = g(i + 1), p3 = g(i + 2), s = k / 6; d += `C${f1(p1[0] + (p2[0] - p0[0]) * s)} ${f1(p1[1] + (p2[1] - p0[1]) * s)} ${f1(p2[0] - (p3[0] - p1[0]) * s)} ${f1(p2[1] - (p3[1] - p1[1]) * s)} ${f1(p2[0])} ${f1(p2[1])}`; }
  return new Sh(d + (closed ? 'Z' : ''), ptsBox(a));
};
const blob = (x, y, r, o = {}) => { const n = o.n || 9, a = []; for (let i = 0; i < n; i++) { const th = i / n * TAU + (o.rot || 0), k = 1 + (o.amp ?? .12) * noise(i * 1.7 + (o.t || 0), o.seed || 1); a.push([x + Math.cos(th) * r * k * (o.sx || 1), y + Math.sin(th) * r * k * (o.sy || 1)]); } return curve(a); };
const star = (x, y, r, n = 5, k = .45, rot = -Math.PI / 2) => poly(Array.from({ length: n * 2 }, (_, i) => { const R = i % 2 ? r * k : r, a = rot + i * Math.PI / n; return [x + Math.cos(a) * R, y + Math.sin(a) * R]; }));
const heart = (x, y, r) => { const q = (a, b) => f1(x + a * r) + ' ' + f1(y + b * r); return new Sh(`M${q(0, .95)}C${q(-.35, .6)} ${q(-1.05, .2)} ${q(-1.05, -.32)}C${q(-1.05, -.8)} ${q(-.7, -.98)} ${q(-.48, -.98)}C${q(-.24, -.98)} ${q(-.08, -.82)} ${q(0, -.6)}C${q(.08, -.82)} ${q(.24, -.98)} ${q(.48, -.98)}C${q(.7, -.98)} ${q(1.05, -.8)} ${q(1.05, -.32)}C${q(1.05, .2)} ${q(.35, .6)} ${q(0, .95)}Z`, [x - r, y - r, 2 * r, 2 * r]); };
const drop = (x, y, r, rot = 0) => curve([[0, -1.55], [.5, -.55], [.86, .2], [.6, .85], [0, 1.05], [-.6, .85], [-.86, .2], [-.5, -.55]].map(([a, b]) => [x + (a * Math.cos(rot) - b * Math.sin(rot)) * r, y + (a * Math.sin(rot) + b * Math.cos(rot)) * r]), true, .95);
/* leaf from (x,y) towards angle a, length l, width w */
const leaf = (x, y, a, l, w, bend = 0) => { const c = Math.cos(a), s = Math.sin(a), q = (u, v) => f1(x + u * c - v * s) + ' ' + f1(y + u * s + v * c); return new Sh(`M${q(0, 0)}C${q(l * .25, -w)} ${q(l * .7, -w * .8 + bend)} ${q(l, bend)}C${q(l * .7, w * .8 + bend)} ${q(l * .25, w)} ${q(0, 0)}Z`, [Math.min(x, x + l * c) - w, Math.min(y, y + l * s) - w, Math.abs(l * c) + 2 * w, Math.abs(l * s) + 2 * w]); };
const arcSh = (x, y, r, a0, a1) => { const n = 24, a = []; for (let i = 0; i <= n; i++) { const t = lerp(a0, a1, i / n); a.push([x + Math.cos(t) * r, y + Math.sin(t) * r]); } return poly(a, false); };
/* taper: a limb / stem / tentacle through points with width per point */
const taper = (a, ws) => { const L = [], R = [], n = a.length; for (let i = 0; i < n; i++) { const p = a[Math.max(0, i - 1)], q = a[Math.min(n - 1, i + 1)], dx = q[0] - p[0], dy = q[1] - p[1], m = Math.hypot(dx, dy) || 1, w = (Array.isArray(ws) ? ws[Math.min(i, ws.length - 1)] : ws) / 2; L.push([a[i][0] - dy / m * w, a[i][1] + dx / m * w]); R.push([a[i][0] + dy / m * w, a[i][1] - dx / m * w]); } return curve(L.concat(R.reverse()), true, .9); };
/* map a shape's points through fn -> new shape */
const warp = (sh, fn, n = 90) => curve(samplePath(sh.d, n).map((q, i) => fn(q[0], q[1], i / n)), true, .8);
const move = (sh, x, y, s = 1, rot = 0, ox = sh.cx, oy = sh.cy, n = 90) => { const c = Math.cos(rot) * s, k = Math.sin(rot) * s; return poly(samplePath(sh.d, n).map(([a, b]) => { a -= ox; b -= oy; return [x + a * c - b * k, y + a * k + b * c]; })); };
/* morph one closed shape into another; starting points are aligned so the outline never crosses itself */
const N = 120;
const area = a => { let s = 0; for (let i = 0; i < a.length; i++) { const p = a[i], q = a[(i + 1) % a.length]; s += p[0] * q[1] - q[0] * p[1]; } return s; };
const align = (A, B) => { if (area(A) * area(B) < 0) B = B.slice().reverse(); const ca = ptsBox(A), cb = ptsBox(B), ax = ca[0] + ca[2] / 2, ay = ca[1] + ca[3] / 2, bx = cb[0] + cb[2] / 2, by = cb[1] + cb[3] / 2, sa = Math.max(ca[2], ca[3]) || 1, sb = Math.max(cb[2], cb[3]) || 1; let best = 1e18, k = 0; for (let o = 0; o < N; o += 3) { let s = 0; for (let i = 0; i < N; i += 6) { const p = A[i], q = B[(i + o) % N]; s += ((p[0] - ax) / sa - (q[0] - bx) / sb) ** 2 + ((p[1] - ay) / sa - (q[1] - by) / sb) ** 2; } if (s < best) { best = s; k = o; } } return B.slice(k).concat(B.slice(0, k)); };
const morph = (a, b, t, o = {}) => { const A = samplePath(a.d, N), B0 = samplePath(b.d, N), B = memo('al' + a.d + '|' + b.d, () => align(A, B0)); t = o.raw ? t : clamp(t); const swirl = (o.spin || 0) * Math.sin(Math.PI * clamp(t)), puff = 1 + (o.puff || 0) * Math.sin(Math.PI * clamp(t)); const q = A.map((p, i) => { const lag = o.lag ? clamp(t * (1 + o.lag) - o.lag * (i / N)) : t; return [lerp(p[0], B[i][0], lag), lerp(p[1], B[i][1], lag)]; }); if (!swirl && puff === 1) return poly(q); const bx = ptsBox(q), x = bx[0] + bx[2] / 2, y = bx[1] + bx[3] / 2, c = Math.cos(swirl) * puff, s = Math.sin(swirl) * puff; return poly(q.map(([u, v]) => { u -= x; v -= y; return [x + u * c - v * s, y + u * s + v * c]; })); };
const along = (sh, t) => { const e = memo('e' + sh.d, () => { const e = document.createElementNS(NS, 'path'); e.setAttribute('d', sh.d); return [e, e.getTotalLength()]; }), q = e[0].getPointAtLength(clamp(t) * e[1]), r = e[0].getPointAtLength(Math.min(e[1], clamp(t) * e[1] + 1)), b = e[0].getPointAtLength(Math.max(0, clamp(t) * e[1] - 1)); return { x: q.x, y: q.y, a: Math.atan2(r.y - b.y, r.x - b.x) }; };

/* ---------- texture ---------- */
const mk = (w, h) => { const c = document.createElement('canvas'); c.width = w; c.height = h; return c; };
const stip = new Map();
/* stippled gradient: clear at the top, dense at the bottom - the grainy gouache shading */
const grain = new Map(), GW = 192;
const grainMask = h => { let c = grain.get(h); if (c) return c; c = mk(GW, h); const x = c.getContext('2d'), im = x.createImageData(GW, h), r = rng(h + 7); for (let j = 0; j < h; j++) { const u = j / h, dens = Math.pow(u, 1.6); for (let i = 0; i < GW; i++) { const o = (j * GW + i) * 4; im.data[o] = im.data[o + 1] = im.data[o + 2] = 255; im.data[o + 3] = 255 * clamp(dens * .55 + (r() < dens ? .45 : 0)); } } x.putImageData(im, 0, 0); grain.set(h, c); return c; };
/* the grain is made once per height and then tinted; tints are rounded so a slowly changing color does not make a new one every frame */
const stipple = (h, color) => { const v = rgb(color), q = [0, 1, 2].map(i => Math.min(255, Math.round(v[i] / 10) * 10)), k = h + ',' + q + ',' + Math.round(v[3] * 20); let c = stip.get(k); if (c) return c; c = mk(GW, h); const x = c.getContext('2d'); x.drawImage(grainMask(h), 0, 0); x.globalCompositeOperation = 'source-in'; x.fillStyle = css([...q, v[3]]); x.fillRect(0, 0, GW, h); stip.set(k, c); if (stip.size > 160) stip.delete(stip.keys().next().value); return c; };
const TEX = {};
const texture = kind => TEX[kind] || (TEX[kind] = (() => { const s = 256, c = mk(s, s), x = c.getContext('2d'), im = x.createImageData(s, s), r = rng(11); const big = []; for (let i = 0; i < s * s; i++) big.push(r()); const sm = (a, rad) => { const b = new Array(s * s); for (let j = 0; j < s; j++) for (let i = 0; i < s; i++) { let t = 0, m = 0; for (let d = -rad; d <= rad; d++) { t += a[j * s + ((i + d + s) % s)]; m++; } b[j * s + i] = t / m; } return b; }; const smv = (a, rad) => { const b = new Array(s * s); for (let j = 0; j < s; j++) for (let i = 0; i < s; i++) { let t = 0; for (let d = -rad; d <= rad; d++) t += a[((j + d + s) % s) * s + i]; b[j * s + i] = t / (2 * rad + 1); } return b; };
  let f; if (kind === 'linen') { const h = sm(big, 9), v = smv(big.slice().reverse(), 9); f = i => .5 + (h[i] - .5) * 2.2 + (v[i] - .5) * 2.2; } else if (kind === 'brush') { const h = sm(big, 14), n = smv(h, 1); f = i => .5 + (n[i] - .5) * 4.5; } else if (kind === 'chalk') { f = i => big[i] > .62 ? .95 : .3 + big[i] * .3; } else { const a = smv(sm(big, 2), 2); f = i => .5 + (a[i] - .5) * 1.1 + (big[i] - .5) * .6; }
  for (let i = 0; i < s * s; i++) { const v = clamp(f(i)) * 255; im.data[i * 4] = im.data[i * 4 + 1] = im.data[i * 4 + 2] = v; im.data[i * 4 + 3] = 255; } x.putImageData(im, 0, 0); return c; })());

/* ---------- painting ---------- */
/* paint: a color, or {lin:[x0,y0,x1,y1],c:[...]}, {rad:[x,y,r],c:[...]}, or 'v:#top,#bottom' (vertical over the shape) */
const paintOf = (g, paint, box) => {
  if (typeof paint === 'string') { if (paint[1] !== ':') return paint; const c = paint.slice(2).split(','), [x, y, w, h] = box; const gr = paint[0] === 'v' ? g.createLinearGradient(0, y, 0, y + h) : paint[0] === 'h' ? g.createLinearGradient(x, 0, x + w, 0) : g.createLinearGradient(x, y, x + w, y + h); c.forEach((k, i) => gr.addColorStop(i / (c.length - 1), k)); return gr; }
  if (paint.lin || paint.rad) { const a = paint.lin || paint.rad, gr = paint.lin ? g.createLinearGradient(...a) : g.createRadialGradient(a[3] ?? a[0], a[4] ?? a[1], a[5] || 0, a[0], a[1], Math.max(.01, a[2])); paint.c.forEach((k, i) => Array.isArray(k) ? gr.addColorStop(k[0], k[1]) : gr.addColorStop(i / (paint.c.length - 1), k)); return gr; }
  return paint;
};
/* stippled shade over a shape. a = direction the shadow falls (radians), k = strength, from = where it starts (0..1) */
const shade = (g, sh, o = {}) => {
  const [x, y, w, h] = o.box || sh.box, a = o.a ?? 1.1, c = Math.cos(a), s = Math.sin(a), ext = (Math.abs(c) * w + Math.abs(s) * h) * (1 - (o.from || 0)) || 1;
  const th = ext < 50 ? 32 : ext < 110 ? 64 : ext < 240 ? 128 : ext < 520 ? 256 : 512, t = stipple(th, o.c || '#1a1446');
  const pat = t.pat || (t.pat = g.createPattern(t, 'repeat-x')), cx = x + w / 2 + c * (Math.abs(c) * w + Math.abs(s) * h) / 2, cy = y + h / 2 + s * (Math.abs(c) * w + Math.abs(s) * h) / 2, k = ext / th * 1.02;
  pat.setTransform(new DOMMatrix([k * s, -k * c, k * c, k * s, cx - c * ext, cy - s * ext]));
  g.save(); g.globalAlpha *= o.k ?? .5; if (o.op) g.globalCompositeOperation = o.op; g.fillStyle = pat; g.fill(sh.p, o.rule || 'nonzero'); g.restore();
};
/* fill a shape. o: { sh: shade opts | [opts...], line: color, lw, rim: {c,k,a}, rule } */
const fill = (g, sh, paint, o) => {
  g.fillStyle = typeof paint === 'string' && paint[1] !== ':' ? paint : paintOf(g, paint, sh.box); g.fill(sh.p, (o && o.rule) || 'nonzero');
  if (!o) return sh;
  if (o.sh) for (const q of Array.isArray(o.sh) ? o.sh : [o.sh]) shade(g, sh, q);
  if (o.rim) shade(g, sh, { a: (o.rim.a ?? -2), c: o.rim.c || '#fff3c9', k: o.rim.k ?? .5, from: o.rim.from ?? .55 });
  if (o.line) { g.strokeStyle = o.line; g.lineWidth = o.lw || 3; g.lineJoin = 'round'; g.stroke(sh.p); }
  return sh;
};
const stroke = (g, sh, c, w = 4, o = {}) => { g.save(); g.strokeStyle = c; g.lineWidth = w; g.lineCap = o.cap || 'round'; g.lineJoin = 'round'; if (o.dash) { g.setLineDash(o.dash); g.lineDashOffset = o.off || 0; } g.stroke(sh.p); g.restore(); };
/* draw a line on: t 0..1 */
const drawOn = (g, sh, t, c, w = 4) => { if (t <= 0) return; const L = memo('e' + sh.d, () => { const e = document.createElementNS(NS, 'path'); e.setAttribute('d', sh.d); return [e, e.getTotalLength()]; })[1]; stroke(g, sh, c, w, t >= 1 ? {} : { dash: [L * t, L * 2] }); };
const glow = (g, x, y, r, c, a = 1, op = 'lighter') => { if (r <= 0 || a <= 0) return; const q = g.createRadialGradient(x, y, 0, x, y, r); q.addColorStop(0, alpha(c, a)); q.addColorStop(.35, alpha(c, a * .42)); q.addColorStop(1, alpha(c, 0)); g.save(); g.globalCompositeOperation = op; g.fillStyle = q; g.fillRect(x - r, y - r, 2 * r, 2 * r); g.restore(); };
const at = (g, x, y, o, fn) => { if (typeof o === 'function') { fn = o; o = {}; } g.save(); g.translate(x, y); if (o.r) g.rotate(o.r); if (o.s !== undefined || o.sx !== undefined || o.sy !== undefined) g.scale((o.s ?? 1) * (o.sx ?? 1), (o.s ?? 1) * (o.sy ?? 1)); if (o.sk) g.transform(1, 0, o.sk, 1, 0, 0); if (o.al !== undefined) g.globalAlpha *= clamp(o.al); fn(g); g.restore(); };
const clip = (g, sh, fn) => { g.save(); g.clip(sh.p); fn(g); g.restore(); };
/* camera: look at (x,y), zoom z, roll r */
const cam = (g, o, fn) => { g.save(); g.translate(500 + (o.ox || 0), 500 + (o.oy || 0)); if (o.r) g.rotate(o.r); g.scale(o.z ?? 1, o.z ?? 1); g.translate(-(o.x ?? 500), -(o.y ?? 500)); fn(g); g.restore(); };

/* ---------- offscreen layers (group alpha, masks) ---------- */
const pool = []; let depth = 0;
const layer = (g, fn, use) => {
  const W = g.canvas.width, H = g.canvas.height, c = pool[depth] || (pool[depth] = mk(1, 1));
  if (c.width !== W || c.height !== H) { c.width = W; c.height = H; }
  const x = c.getContext('2d'); x.setTransform(1, 0, 0, 1, 0, 0); x.globalAlpha = 1; x.globalCompositeOperation = 'source-over'; x.clearRect(0, 0, W, H); x.save(); x.setTransform(g.getTransform()); x.__v = g.__v;
  depth++; try { fn(x); } finally { depth--; x.restore(); }
  g.save(); g.setTransform(1, 0, 0, 1, 0, 0); use ? use(g, c) : g.drawImage(c, 0, 0); g.restore();
};
const group = (g, a, fn) => { if (a >= .999) return fn(g); if (a <= .002) return; layer(g, fn, (q, c) => { q.globalAlpha *= a; q.drawImage(c, 0, 0); }); };

/* ---------- places and things (all take g and a loop time T) ---------- */
const sky = (g, v, stops) => { const q = g.createLinearGradient(0, v.y, 0, v.y + v.h); stops.forEach((c, i) => Array.isArray(c) ? q.addColorStop(c[0], c[1]) : q.addColorStop(i / (stops.length - 1), c)); g.fillStyle = q; g.fillRect(v.x - 2, v.y - 2, v.w + 4, v.h + 4); };
const stars = (g, v, T, o = {}) => { const r = rng(o.seed || 3), n = o.n || 70, y1 = o.to ?? .6; for (let i = 0; i < n; i++) { const x = v.x + r() * v.w, y = v.y + r() * v.h * y1, s = (o.r || 2.6) * (.4 + r() * r() * 1.6), a = (.35 + .65 * Math.abs(Math.sin(T * (.5 + r()) + r() * 9))) * (o.a ?? 1); g.fillStyle = alpha(o.c || '#fff4cf', a); if (s > (o.r || 2.6) * 1.4) g.fill(star(x, y, s * 2.6, 4, .22).p); else { g.beginPath(); g.arc(x, y, s, 0, TAU); g.fill(); } } };
const cloud = (g, x, y, s, c = '#fff', o = {}) => at(g, x, y, { s }, () => { const sh = P('M-150 40C-190 38-196-12-150-20C-150-66-96-84-66-58C-46-104 28-108 48-60C84-84 132-58 124-16C168-14 172 38 132 40Z'); fill(g, sh, c, { sh: { a: 1.5, c: o.sh || '#6c7fc4', k: o.k ?? .45, from: .25 } }); });
const moon = (g, x, y, r, o = {}) => { glow(g, x, y, r * 3, o.glow || '#ffe9a8', (o.a ?? .5)); const m = ell(x, y, r); fill(g, m, { rad: [x, y, r * 1.1, x - r * .3, y - r * .3], c: [o.c1 || '#fffbe6', o.c || '#ffe6a0'] }, { sh: { a: .9, c: o.shc || '#c98a4a', k: .35, from: .35 } }); if (o.craters !== false) [[-.35, -.25, .16], [.3, .35, .2], [.4, -.35, .1], [-.2, .45, .1]].forEach(([a, b, c]) => { g.fillStyle = alpha(o.shc || '#c98a4a', .18); g.beginPath(); g.arc(x + a * r, y + b * r, c * r, 0, TAU); g.fill(); }); return m; };
/* a kind face on anything round. o: open 0..1 (eyelids), look [x,y], smile 0..1, c (line color) */
const faceOn = (g, x, y, r, o = {}) => at(g, x, y, { s: r / 100, r: o.r || 0 }, () => { const op = o.open ?? 1, lk = o.look || [0, 0], c = o.c || '#8a4a3a'; [-1, 1].forEach(k => { const ex = k * 34 + lk[0] * 6, ey = -14 + lk[1] * 5; if (op < .15) stroke(g, new Sh(`M${ex - 13} ${ey}Q${ex} ${ey + 11} ${ex + 13} ${ey}`), c, 5); else { fill(g, ell(ex, ey, 14, 16 * op), '#fffdf2'); clip(g, ell(ex, ey, 14, 16 * op), () => { fill(g, ell(ex + lk[0] * 6, ey + lk[1] * 7, 8), '#3a2348'); fill(g, ell(ex + 3 + lk[0] * 6, ey - 3 + lk[1] * 7, 2.6), '#fff'); }); stroke(g, new Sh(`M${ex - 15} ${ey - 13 * op}Q${ex} ${ey - 21 * op - 3} ${ex + 15} ${ey - 13 * op}`), c, 4.5); } const q = g.createRadialGradient(k * 52 + lk[0] * 6, 18, 0, k * 52 + lk[0] * 6, 18, 24); q.addColorStop(0, alpha(o.blush || '#ff7a5c', .5)); q.addColorStop(1, alpha(o.blush || '#ff7a5c', 0)); g.fillStyle = q; g.fillRect(k * 52 + lk[0] * 6 - 24, -6, 48, 48); }); stroke(g, new Sh(`M${lk[0] * 7} ${lk[1] * 4}Q${9 + lk[0] * 9} ${12 + lk[1] * 4} ${-2 + lk[0] * 7} ${14 + lk[1] * 4}`), c, 4); const sm = o.smile ?? .7; stroke(g, new Sh(`M${-24 * sm + lk[0] * 6} ${32 + lk[1] * 4}Q${lk[0] * 6} ${32 + 26 * sm + lk[1] * 4} ${24 * sm + lk[0] * 6} ${32 + lk[1] * 4}`), c, 5); });
const sun = (g, x, y, r, T = 0, o = {}) => { glow(g, x, y, r * 4, o.glow || '#ffb347', o.a ?? .6); if (o.rays) for (let i = 0; i < 16; i++) { const a = i / 16 * TAU + T * .1, l = r * (1.35 + .12 * Math.sin(T * 2 + i * 2.1)); fill(g, leaf(x + Math.cos(a) * r * 1.12, y + Math.sin(a) * r * 1.12, a, l - r * .7, r * .09), o.rays); } return fill(g, ell(x, y, r), { rad: [x, y, r, x - r * .3, y - r * .35], c: [o.c1 || '#fff2b0', o.c || '#ff9d3c'] }, { sh: { a: 1.2, c: o.shc || '#d6433a', k: .4, from: .3 } }); };
const wave = (v, y, T, o = {}) => { const n = Math.ceil((v.w + 240) / 60), a = [], amp = o.amp ?? 14, L = o.len ?? 260, sp = o.sp ?? 1; for (let i = 0; i <= n; i++) { const x = v.x - 120 + i * 60; a.push([x, y + amp * Math.sin(x / L * TAU + T * sp + (o.ph || 0)) + amp * .4 * Math.sin(x / L * 4.7 - T * sp * 1.3 + (o.ph || 0) * 2)]); } const bot = o.to ?? v.y + v.h + 60; const c = curve(a, false); return new Sh(c.d + `L${f1(v.x + v.w + 180)} ${f1(bot)}L${f1(v.x - 180)} ${f1(bot)}Z`, [v.x - 120, y - amp, v.w + 240, bot - y + amp]); };
const waveY = (x, y, T, o = {}) => { const amp = o.amp ?? 14, L = o.len ?? 260, sp = o.sp ?? 1; return y + amp * Math.sin(x / L * TAU + T * sp + (o.ph || 0)) + amp * .4 * Math.sin(x / L * 4.7 - T * sp * 1.3 + (o.ph || 0) * 2); };
/* layered sea. cols back to front */
const sea = (g, v, y, T, cols, o = {}) => { const n = cols.length; for (let i = 0; i < n; i++) { const yy = y + (o.gap ?? 60) * i * (1 + i * .25), w = wave(v, yy, T, { amp: (o.amp ?? 9) * (1 + i * .45), len: 220 + i * 90, sp: (i % 2 ? -1 : 1) * (.7 + i * .12), ph: i * 1.9 + (o.ph || 0) }); fill(g, w, cols[i], { sh: { a: 1.57, c: o.sh || dark(cols[i], .5), k: .3, from: .1, box: [v.x, yy, v.w, 260] } }); if (o.foam) { g.save(); g.globalAlpha *= .5; g.translate(0, 9 + i * 3); stroke(g, wave(v, yy, T, { amp: (o.amp ?? 9) * (1 + i * .45), len: 220 + i * 90, sp: (i % 2 ? -1 : 1) * (.7 + i * .12), ph: i * 1.9 + (o.ph || 0), to: yy }), o.foam, 2.5, { dash: [60, 90, 24, 130], off: i * 70 }); g.restore(); } } };
const hill = (g, v, y, amp, seed, paint, o = {}) => { const n = 9, a = []; for (let i = 0; i <= n; i++) a.push([v.x - 60 + (v.w + 120) * i / n, y + noise((v.x - 60 + (v.w + 120) * i / n) / 190, seed) * amp]); const c = curve(a, false), b = v.y + v.h + 40, s = new Sh(c.d + `L${f1(v.x + v.w + 60)} ${f1(b)}L${f1(v.x - 60)} ${f1(b)}Z`, [v.x - 60, y - amp, v.w + 120, b - y + amp]); return fill(g, s, paint, o); };
const hillY = (x, y, amp, seed) => y + noise(x / 190, seed) * amp * .92;
const grass = (g, x0, x1, y, T, o = {}) => { const r = rng(o.seed || 5), n = o.n || 40, h = o.h || 46, cs = o.c || ['#3f7d4e', '#5c9e52', '#2d6148']; for (let i = 0; i < n; i++) { const x = lerp(x0, x1, (i + r()) / n), hh = h * (.5 + r() * .8), sw = Math.sin(T * 1.4 + x * .012 + r()) * hh * .16 + (o.wind || 0) * hh; const yy = typeof y === 'function' ? y(x) : y; fill(g, new Sh(`M${f1(x - 4)} ${f1(yy)}Q${f1(x - 2 + sw * .4)} ${f1(yy - hh * .6)} ${f1(x + sw)} ${f1(yy - hh)}Q${f1(x + 5 + sw * .4)} ${f1(yy - hh * .5)} ${f1(x + 5)} ${f1(yy)}Z`, [x - 5, yy - hh, 10, hh]), cs[(r() * cs.length) | 0]); } };
const cypress = (g, x, y, h, T = 0, o = {}) => at(g, x, y, { s: h / 300, sk: Math.sin(T * .9 + x) * .015 }, () => { fill(g, rr(-7, -30, 14, 34, 3), o.trunk || '#6b4430'); fill(g, P('M0-300C26-250 46-170 44-96C43-44 26-18 0-18C-26-18-43-44-44-96C-46-170-26-250 0-300Z'), o.c || '#2f6b52', { sh: { a: .5, c: o.sh || '#0d2b3d', k: .7, from: .2 }, rim: o.rim && { c: o.rim, a: 3.6, k: .5 } }); });
const tree = (g, x, y, h, T = 0, o = {}) => at(g, x, y, { s: h / 300 }, () => { const sw = Math.sin(T * .8 + x * .02) * 5; fill(g, P('M-14 4C-10-60-14-110-34-150L-22-156C-10-134-4-122 0-104C6-130 18-150 34-164L44-156C20-130 14-70 16 4Z'), o.trunk || '#6b4430', { sh: { a: 0, c: '#24143a', k: .5 } }); const c = o.c || '#4f8f4e', r = rng(o.seed || (x | 0) + 3); [[-52, -176, 62], [54, -182, 60], [0, -218, 78], [-20, -160, 54], [34, -158, 48]].forEach(([a, b, q], i) => fill(g, blob(a + sw * (1 + b / -200), b, q, { seed: i + (o.seed || 1), amp: .14, n: 10 }), i % 2 ? c : light(c, .08), { sh: { a: .95, c: o.sh || '#123a45', k: .55, from: .25 } })); if (o.fruit) for (let i = 0; i < (o.nf || 12); i++) { const a = r() * TAU, q = Math.sqrt(r()) * 78, fx = Math.cos(a) * q * 1.15 + sw, fy = -188 + Math.sin(a) * q * .8; fill(g, ell(fx, fy, o.fr || 11), o.fruit, { sh: { a: 1, c: o.fruitSh || '#a8341f', k: .5, from: .3 } }); } });
/* a house. o: w,h,wall,roof,door,win (lit 0..1),shade */
const house = (g, x, y, w, h, o = {}) => at(g, x, y, () => { const wall = o.wall || '#f1dfbf', roof = o.roof || '#c8553d', lit = o.lit ?? 0; fill(g, rr(-w / 2, -h, w, h, 2), wall, { sh: { a: 0, c: o.sh || '#5b4a86', k: .5, from: .35 } }); if (o.flat) { fill(g, rr(-w / 2 - 5, -h - 9, w + 10, 13, 2), light(wall, .3)); if (o.dome) fill(g, P(`M${-w * .28} ${-h - 8}A${w * .28} ${w * .3} 0 0 1 ${w * .28} ${-h - 8}Z`), light(wall, .12), { sh: { a: .3, c: '#5b4a86', k: .5 } }); } else { fill(g, poly([[-w / 2 - w * .09, -h + 3], [-w * .3, -h - h * .42], [w * .3, -h - h * .42], [w / 2 + w * .09, -h + 3]]), roof, { sh: { a: .4, c: '#5a1746', k: .5, from: .3 } }); g.save(); g.globalAlpha *= .22; for (let i = -3; i <= 3; i++) stroke(g, poly([[i * w * .085, -h - h * .4], [i * w * .16, -h]], false), '#3a0f33', 2); g.restore(); } const win = (a, b, q, z) => { fill(g, rr(a - 3, b - 3, q + 6, z + 6, 3), dark(wall, .28)); fill(g, rr(a, b, q, z, 2), mix('#4a5a8c', '#ffd873', lit)); stroke(g, poly([[a + q / 2, b], [a + q / 2, b + z]], false), alpha('#3a2b4d', .6), 2.5); if (lit > .05) glow(g, a + q / 2, b + z / 2, q * 1.9, '#ffb94a', .5 * lit); }; if (o.wins !== 0) { win(-w * .36, -h * .72, w * .2, h * .28); win(w * .16, -h * .72, w * .2, h * .28); } fill(g, rr(-w * .1, -h * .52, w * .2, h * .52, w * .08), o.door || '#3f6f86', { sh: { a: 0, c: '#14143a', k: .4 } }); g.fillStyle = '#ffd873'; g.beginPath(); g.arc(w * .055, -h * .25, w * .013 + 1, 0, TAU); g.fill(); });
/* bird in side view, flap = phase */
const bird = (g, x, y, s, fl, o = {}) => at(g, x, y, { s, sx: o.dir || 1, r: o.r || 0 }, () => { const c = o.c || '#fffaf0', sh = { a: 1.4, c: o.sh || '#7d8fd0', k: .55, from: .3 }, w = Math.sin(fl); const wing = (k, dx, col) => fill(g, curve([[-26 + dx, -8], [4 + dx, -14], [22 + dx, -30 * w * k - 6], [12 + dx, -92 * w * k - 8], [-26 + dx, -120 * w * k - 2], [-44 + dx, -62 * w * k]]), col, { sh }); wing(.86, 12, o.c2 || dark(c, .16)); fill(g, P('M-120 2C-96-8-70-6-46-14C-16-26 26-28 54-14C62-28 88-30 96-12L122-4L96 2C84 22 32 34-10 26C-42 22-74 14-92 20C-104 18-114 12-120 2Z'), c, { sh }); wing(1, 0, c); g.fillStyle = o.beak || '#f2a13b'; g.fill(P('M95-13L124-4L95 3Z').p); g.fillStyle = '#231b3f'; g.beginPath(); g.arc(82, -12, 4.2, 0, TAU); g.fill(); });
const butterfly = (g, x, y, s, fl, o = {}) => at(g, x, y, { s, r: o.r || 0 }, () => { const k = .35 + .65 * Math.abs(Math.cos(fl)); [-1, 1].forEach(d => at(g, 0, 0, { sx: d * k }, () => { fill(g, P('M2-4C20-70 84-78 84-34C84-4 36 6 2 4Z'), o.c || '#ff8a5c', { sh: { a: 2.6, c: o.sh || '#7a1f5c', k: .5, from: .4 } }); fill(g, P('M2 2C30 4 62 24 48 52C34 70 8 40 2 8Z'), o.c2 || '#ffc861', { sh: { a: 2.4, c: o.sh || '#7a1f5c', k: .5, from: .4 } }); fill(g, ell(58, -40, 9), o.dot || '#fff3d6'); })); fill(g, ell(0, 4, 4.5, 26), '#2a1f45'); stroke(g, P('M-1-20Q-8-40-20-44M1-20Q8-40 20-44'), '#2a1f45', 2.4); });
const fish = (g, x, y, s, T, o = {}) => at(g, x, y, { s, sx: o.dir || 1, r: o.r || 0 }, () => { const w = Math.sin(T * 5) * 12, c = o.c || '#4fb6d8', sh = { a: 1.4, c: o.sh || '#1b3f86', k: .6, from: .25 }; fill(g, curve([[-84, 0], [-128, -44 + w], [-150, -54 + w * 1.6], [-134, 0 + w], [-150, 52 + w * 1.6], [-128, 42 + w]]), o.fin || dark(c, .2), { sh }); fill(g, P('M-30-56C-10-92 34-92 50-50Z'), o.fin || dark(c, .2), { sh }); const b = P('M-96 0C-70-44-20-66 30-60C76-54 112-26 122 2C112 34 72 60 24 60C-24 62-70 42-96 0Z'); fill(g, b, o.belly ? { lin: [0, -60, 0, 60], c: [c, c, o.belly] } : c, { sh, rim: { c: o.rim || '#d9fbff', a: -1.6, k: .5 } }); clip(g, b, () => { g.globalAlpha *= .35; for (let i = 0; i < 5; i++) for (let j = -2; j <= 2; j++) stroke(g, arcSh(-54 + i * 24 + (j % 2 ? 12 : 0), j * 20, 13, -1.1, 1.1), o.scale || dark(c, .35), 2.6); }); fill(g, curve([[14, 14], [-18, 26 + w * .6], [-34, 44 + w], [2, 36]]), o.fin || dark(c, .2)); fill(g, ell(84, -14, 14), '#fffaf0'); fill(g, ell(87, -13, 7.5), '#1c1740'); fill(g, ell(90, -16, 2.6), '#fff'); stroke(g, P('M118 10Q104 18 92 14'), dark(c, .5), 4); });
const flower = (g, x, y, r, o = {}) => at(g, x, y, { r: o.rot || 0 }, () => { const n = o.n || 6, op = o.open ?? 1; for (let i = 0; i < n; i++) { const a = i / n * TAU; fill(g, leaf(0, 0, a, r * lerp(.35, 1, op), r * lerp(.16, .42, op)), i % 2 ? o.c || '#e8503f' : light(o.c || '#e8503f', .1), { sh: { a: a + Math.PI, c: o.sh || '#6d1240', k: .6, from: .5 } }); } fill(g, ell(0, 0, r * .24), o.mid || '#2b1838'); if (o.dots !== false) for (let i = 0; i < 9; i++) { const a = i / 9 * TAU; g.fillStyle = o.dot || '#ffe08a'; g.beginPath(); g.arc(Math.cos(a) * r * .3, Math.sin(a) * r * .3, r * .035 + .5, 0, TAU); g.fill(); } });
const flame = (g, x, y, s, T, o = {}) => { const k = noise(T * 5, 3) * .12, sw = noise(T * 3, 8) * 9; glow(g, x, y - 40 * s, 190 * s * (1 + k), o.glow || '#ff9d3c', o.a ?? .55); at(g, x, y, { s }, () => { fill(g, curve([[0, -118 * (1 + k)], [24 + sw * .4, -62], [32, -22], [0, 4], [-32, -22], [-20 + sw, -64]]), o.c || '#ff8a2b'); fill(g, curve([[sw * .3, -74 * (1 + k)], [15, -32], [15, -10], [0, 0], [-15, -10], [-13, -34]]), o.c1 || '#ffe27a'); }); };
/* open book. open 0..1, page content drawn by left/right callbacks in a 0..200 x 0..260 box */
const heartSh = heart;
const note = (g, x, y, s, c, o = {}) => at(g, x, y, { s, r: o.r || 0 }, () => { fill(g, ell(-14, 34, 19, 14, -.35), c, o.o); g.fillStyle = c; g.fillRect(1, -52, 5, 84); if (o.two) { fill(g, ell(44, 22, 19, 14, -.35), c); g.fillRect(59, -64, 5, 84); fill(g, poly([[1, -52], [64, -64], [64, -46], [1, -34]]), c); } else fill(g, P('M6-52C10-30 38-28 30 4C30-14 14-20 6-22Z'), c); });

/* ---------- people: a small storybook figure. Origin = ground between the feet. h = height in units ----------
   o: h, dir (1 right, -1 left), age ('adult'|'child'), skin, hair, style ('short','long','bob','bun','curly','bald','braids','pony'),
      beard, hat ('straw','cap','crown','tembel','scarf','nightcap'), top, bottom, wear ('pants','dress','skirt','robe','pajama'),
      shoe, lean, bob, look:[x,y] -1..1, eyes ('open','closed','happy','wide'), mouth ('smile','o','flat','sing','kiss','sad','grin'),
      handL:[x,y], handR:[x,y] (units of body, relative to the shoulder, y down), walk (phase) or footL/footR:[x,y], sit (0..1), back (true = seen from behind) */
const person = (g, x, y, o = {}) => {
  const kid = o.age === 'child', H = 400, s = (o.h || 400) / H, skin = o.skin || '#f0b98d', hair = o.hair || '#3b2234', top = o.top || '#e0643c', bot = o.bottom || '#31456f', shoe = o.shoe || '#4a2a35', sc = o.sh || '#2a1550';
  const R = kid ? 70 : 52, legL = kid ? 92 : 150, bodyH = kid ? 118 : 132, sw = kid ? 38 : 46, hw = kid ? 36 : 40, sit = o.sit || 0;
  at(g, x, y + (o.bob || 0), { s, sx: o.dir || 1, r: o.rot || 0 }, () => {
    const hipY = -legL * (1 - sit * .62) + 0, ln = o.lean || 0, shX = ln * 60, shY = hipY - bodyH + 22, nk = [shX + ln * 14, shY - 14], hd = [nk[0] + ln * 14 + (o.nod || 0) * 10, nk[1] - R * .92];
    const wk = o.walk; const foot = k => { if (o[k > 0 ? 'footR' : 'footL']) return o[k > 0 ? 'footR' : 'footL']; if (wk !== undefined) { const p = wk + (k > 0 ? Math.PI : 0); return [Math.sin(p) * (kid ? 40 : 58), Math.min(0, -Math.cos(p) * (kid ? 18 : 26))]; } return sit ? [lerp(k * 18, 74 + k * 12, sit), 0] : [k * 19, 0]; };
    const limb = (x0, y0, x1, y1, len, bend, w0, w1, col) => { const dx = x1 - x0, dy = y1 - y0, D = Math.min(Math.hypot(dx, dy), len * .999), a = Math.atan2(dy, dx), hgt = Math.sqrt(Math.max(0, (len / 2) ** 2 - (D / 2) ** 2)) * bend, mx = (x0 + x0 + Math.cos(a) * D) / 2 - Math.sin(a) * hgt, my = (y0 + y0 + Math.sin(a) * D) / 2 + Math.cos(a) * hgt, ex = x0 + Math.cos(a) * D, ey = y0 + Math.sin(a) * D; const q = u => { const v = 1 - u; return [v * v * x0 + 2 * u * v * (mx * 1.6 - (x0 + ex) * .3) + u * u * ex, v * v * y0 + 2 * u * v * (my * 1.6 - (y0 + ey) * .3) + u * u * ey]; }; const a2 = [0, .25, .5, .75, 1].map(q), t = taper(a2, [w0, lerp(w0, w1, .3), lerp(w0, w1, .55), lerp(w0, w1, .8), w1]); fill(g, ell(x0, y0, w0 / 2), col); fill(g, ell(ex, ey, w1 / 2), col); fill(g, t, col, { sh: { a: 1.2, c: sc, k: .35, from: .35 } }); return { ex, ey, a: Math.atan2(ey - a2[3][1], ex - a2[3][0]) }; };
    const longw = o.wear === 'dress' || o.wear === 'robe' || o.wear === 'skirt', legc = o.wear === 'pants' || !longw ? bot : skin;
    const leg = k => { const f = foot(k), e = limb(k * hw * .42, hipY - 4, f[0], f[1] - 12, legL * (wk !== undefined || sit ? 1.03 : .955), -.9, kid ? 32 : 36, kid ? 22 : 22, k < 0 ? dark(legc, .18) : legc); fill(g, new Sh(`M${f1(f[0] - 15)} ${f1(f[1])}C${f1(f[0] - 18)} ${f1(f[1] - 24)} ${f1(f[0] + 8)} ${f1(f[1] - 26)} ${f1(f[0] + 14)} ${f1(f[1] - 15)}C${f1(f[0] + 34)} ${f1(f[1] - 13)} ${f1(f[0] + 36)} ${f1(f[1])} ${f1(f[0] + 32)} ${f1(f[1])}Z`, [f[0] - 16, f[1] - 24, 52, 24]), k < 0 ? dark(shoe, .2) : shoe); };
    const A = kid ? 86 : 122, arm = k => { const t = o[k > 0 ? 'handR' : 'handL'] || (wk !== undefined ? [Math.sin(wk + (k > 0 ? 0 : Math.PI)) * 46 + 8, A * .84] : [k * 14 + 4, A * .95]), x0 = shX + k * (sw - 10), y0 = shY + 16, bend = o[k > 0 ? 'bendR' : 'bendL'] ?? (k > 0 ? 1 : -1); const col = k < 0 ? dark(o.sleeve || top, .16) : o.sleeve || top, e = limb(x0, y0, x0 + t[0], y0 + t[1], A, bend, kid ? 27 : 30, kid ? 18 : 20, col); const hx = e.ex + Math.cos(e.a) * 9, hy = e.ey + Math.sin(e.a) * 9; fill(g, ell(hx, hy, kid ? 11 : 13), k < 0 ? dark(skin, .12) : skin, { sh: { a: 1.2, c: '#a2413f', k: .4, from: .4 } }); const it = o[k > 0 ? 'itemR' : 'itemL']; if (it) at(g, hx, hy, () => it(g, e.a)); };
    const hairBack = () => { const h = hair, z = { sh: { a: 1.3, c: sc, k: .5, from: .3 } }; at(g, hd[0], hd[1], { s: R / 52 }, () => { if (o.style === 'long') fill(g, P('M-54-10C-62-70 62-70 56-8C60 40 66 78 52 108C24 122-26 122-52 108C-66 80-58 40-54-10Z'), h, z); if (o.style === 'bob') fill(g, P('M-57-8C-64-72 64-72 58-6C64 30 60 48 48 54L-48 54C-62 46-62 26-57-8Z'), h, z); if (o.style === 'bun') fill(g, ell(-10, -66, 25, 23), h, z); if (o.style === 'pony') fill(g, curve([[-44, -30], [-84, -26], [-98, 24], [-82, 62], [-70, 30], [-50, -2]]), h, z); if (o.style === 'braids') [-1, 1].forEach(k => { for (let i = 0; i < 4; i++) fill(g, ell(k * (56 + i * 2), 16 + i * 24, 14 - i * 1.4, 16), h, z); fill(g, ell(k * 63, 104, 8), o.ribbon || '#ffcf4a'); }); if (o.style === 'curly') for (let i = 0; i < 13; i++) { const a = Math.PI * (.92 + i / 12 * 1.16); fill(g, ell(Math.cos(a) * 52, Math.sin(a) * 50 - 6, 21), h, z); } }); };
    const face = () => at(g, hd[0], hd[1], { s: R / 52, r: (o.tilt || 0) + ln * .3 }, () => {
      const lk = o.look || [.25, 0], fx = lk[0] * 13, fy = lk[1] * 9; const hS = P('M0-52C34-52 52-28 51 2C50 34 28 53 0 53C-28 53-50 34-51 2C-52-28-34-52 0-52Z');
      if (!o.back) { fill(g, ell(-50 + fx * .2, 6, 10, 12), dark(skin, .1)); fill(g, ell(50 + fx * .2, 6, 10, 12), skin); }
      fill(g, hS, o.back ? hair : skin, { sh: { a: 1.2, c: '#a2413f', k: .32, from: .45 } });
      if (!o.back) {
        [-1, 1].forEach(k => { const q = g.createRadialGradient(k * 27 + fx, 17 + fy, 0, k * 27 + fx, 17 + fy, 15); q.addColorStop(0, alpha(o.blush || '#ef5d5d', .5)); q.addColorStop(1, alpha(o.blush || '#ef5d5d', 0)); g.fillStyle = q; g.fillRect(k * 27 + fx - 16, fy, 32, 34); });
        const ec = '#281b3d', ey = 0 + fy; [-1, 1].forEach(k => { const ex = k * 19 + fx; if (o.eyes === 'closed') stroke(g, new Sh(`M${ex - 8} ${ey}Q${ex} ${ey + 8} ${ex + 8} ${ey}`), ec, 3.6); else if (o.eyes === 'happy') stroke(g, new Sh(`M${ex - 8} ${ey + 3}Q${ex} ${ey - 8} ${ex + 8} ${ey + 3}`), ec, 3.8); else if (o.eyes === 'wide') { fill(g, ell(ex, ey, 11.5, 13), '#fffaf0'); fill(g, ell(ex + lk[0] * 3, ey + lk[1] * 5, 5.8), ec); fill(g, ell(ex + 2 + lk[0] * 3, ey - 2.4 + lk[1] * 5, 2), '#fff'); } else { const bl = o.blink ? .12 : 1; fill(g, ell(ex, ey, 5, 6.6 * bl), ec); if (bl === 1) fill(g, ell(ex + 1.7, ey - 2.4, 1.7), '#fff'); } stroke(g, new Sh(`M${ex - 8} ${ey - 17 - (o.brow || 0) * 6 + k * (o.frown || 0) * 4}Q${ex} ${ey - 21 - (o.brow || 0) * 8} ${ex + 8} ${ey - 17 - (o.brow || 0) * 6 - k * (o.frown || 0) * 4}`), alpha(o.beard && o.style === 'bald' ? '#6b4a3a' : dark(hair, .1), .85), 3.4); });
        stroke(g, new Sh(`M${fx + 1 + lk[0] * 3} ${fy + 7}Q${fx + 7 + lk[0] * 5} ${fy + 14} ${fx - 1 + lk[0] * 3} ${fy + 15}`), alpha('#a2413f', .75), 3);
        if (o.beard) { fill(g, P('M-51 2C-46 18-30 16-20 20C-8 24 8 24 20 20C30 16 46 18 51 2C54 44 30 70 0 72C-30 70-54 44-51 2Z'), typeof o.beard === 'string' ? o.beard : hair, { sh: { a: 1.4, c: sc, k: .4, from: .4 } }); }
        const mx = fx * .9, my = 27 + fy * .7, m = o.mouth || 'smile'; if (m === 'smile') stroke(g, new Sh(`M${mx - 10} ${my}Q${mx} ${my + 10} ${mx + 10} ${my}`), o.beard ? '#fff0dc' : '#8f2b3c', 3.8); else if (m === 'grin') { const q = new Sh(`M${mx - 14} ${my - 3}Q${mx} ${my + 1} ${mx + 14} ${my - 3}Q${mx + 9} ${my + 14} ${mx} ${my + 14}Q${mx - 9} ${my + 14} ${mx - 14} ${my - 3}Z`); fill(g, q, '#8f2b3c'); clip(g, q, () => fill(g, rr(mx - 14, my - 6, 28, 8, 2), '#fffaf0')); } else if (m === 'o' || m === 'sing') fill(g, ell(mx, my + 3, m === 'sing' ? 8 + 2 * (o.open || 0) : 5.5, m === 'sing' ? 5 + 8 * (o.open ?? .6) : 7), '#7b2034'); else if (m === 'flat') stroke(g, new Sh(`M${mx - 7} ${my + 3}L${mx + 7} ${my + 3}`), '#8f2b3c', 3.6); else if (m === 'sad') stroke(g, new Sh(`M${mx - 9} ${my + 7}Q${mx} ${my - 2} ${mx + 9} ${my + 7}`), '#8f2b3c', 3.8); else if (m === 'kiss') fill(g, heart(mx, my + 2, 6), '#c83f55');
      }
      const z = { sh: { a: 1.1, c: sc, k: .45, from: .4 } }, st = o.style || 'short';
      if (!o.back) { if (st === 'short') fill(g, P('M-54 2C-60-40-34-66 4-64C44-64 60-32 53 2C48-14 42-22 32-28C10-20-22-22-38-32C-46-22-50-12-54 2Z'), hair, z); else if (st === 'curly') [[-40, -34, 19], [-16, -48, 21], [12, -50, 21], [38, -36, 19]].forEach(q => fill(g, ell(...q), hair, z)); else if (st === 'bald') { if (!o.hat) [-1, 1].forEach(k => fill(g, ell(k * 50, -8, 9, 17), typeof o.beard === 'string' ? o.beard : hair)); } else fill(g, P('M-54 6C-60-42-34-64 2-64C40-64 60-40 54 6C50-8 46-20 34-32C22-14-20-12-46-26C-50-14-52-4-54 6Z'), hair, z); }
      const hat = o.hat, hc = o.hatC; if (hat === 'straw') { fill(g, ell(0, -34, 88, 17), hc || '#e8b84f', { sh: { a: 1.4, c: '#8a4a1c', k: .5 } }); fill(g, P('M-42-36C-42-88 42-88 42-36Z'), hc || '#e8b84f', { sh: { a: .6, c: '#8a4a1c', k: .5 } }); fill(g, P('M-43-46C-20-38 20-38 43-46L43-34C20-26-20-26-43-34Z'), o.band || '#c8453a'); } else if (hat === 'crown') { fill(g, P('M-40-34L-46-84L-22-62L0-94L22-62L46-84L40-34C20-28-20-28-40-34Z'), hc || '#ffc93c', { sh: { a: .8, c: '#b0451c', k: .6 } }); [[-46, -86], [0, -96], [46, -86]].forEach(q => fill(g, ell(q[0], q[1], 6.5), '#ff6b6b')); } else if (hat === 'tembel') { fill(g, P('M-50-26C-50-86 50-86 50-26C68-22 74-8 70-4C40-20-40-20-70-4C-74-8-68-22-50-26Z'), hc || '#4b78c2', { sh: { a: 1, c: sc, k: .5 } }); } else if (hat === 'cap') { fill(g, P('M-51-22C-52-74 48-76 51-22C74-22 92-14 90-8C60-14-30-16-51-22Z'), hc || '#c8453a', { sh: { a: 1, c: sc, k: .5 } }); } else if (hat === 'scarf') { fill(g, P('M-58 16C-68-48-38-70 0-70C38-70 68-48 58 16C52-22 40-34 0-34C-40-34-52-22-58 16Z'), hc || '#d8573f', { sh: { a: 1, c: sc, k: .5 } }); } else if (hat === 'nightcap') { const q = Math.sin((o.T || 0) * 1.6) * 5; fill(g, curve([[-50, -26], [-34, -66], [10, -84], [64, -62], [88 + q, -8], [70 + q, -6], [48, -34], [50, -24], [0, -32]]), hc || '#6f8fe0', { sh: { a: 1, c: sc, k: .5 } }); fill(g, ell(80 + q, 4, 13), '#fff6df'); fill(g, rr(-55, -36, 110, 18, 9), '#fff6df'); }
    });
    const drawBody = () => { const b = longw ? (() => { const hem = o.wear === 'robe' ? -14 : kid ? -50 : -62, fl = o.flare || (o.wear === 'skirt' ? 66 : 74), sq = Math.sin((o.T || 0) * 1.7) * 5; return new Sh(`M${f1(shX - sw + 6)} ${f1(shY + 4)}C${f1(shX - 14)} ${f1(shY - 10)} ${f1(shX + 14)} ${f1(shY - 10)} ${f1(shX + sw - 6)} ${f1(shY + 4)}C${f1(shX + sw + 6)} ${f1(shY + 40)} ${hw - 6} ${f1(hipY - 30)} ${hw + 4} ${f1(hipY - 6)}C${hw + 14} ${f1(hipY + 30)} ${f1(fl - 4 + sq)} ${f1(hem - 30)} ${f1(fl + sq)} ${hem}Q${f1(fl / 2 + sq)} ${hem + 14} 0 ${hem + 8}Q${f1(-fl / 2 + sq)} ${hem + 14} ${f1(-fl + sq)} ${hem}C${f1(-fl + 4 + sq)} ${f1(hem - 30)} ${-hw - 14} ${f1(hipY + 30)} ${-hw - 4} ${f1(hipY - 6)}C${-hw + 6} ${f1(hipY - 30)} ${f1(shX - sw - 6)} ${f1(shY + 40)} ${f1(shX - sw + 6)} ${f1(shY + 4)}Z`, [Math.min(-fl, shX - sw), shY - 6, 2 * fl, hem - shY + 14]); })() : new Sh(`M${f1(shX - sw + 6)} ${f1(shY + 4)}C${f1(shX - 14)} ${f1(shY - 10)} ${f1(shX + 14)} ${f1(shY - 10)} ${f1(shX + sw - 6)} ${f1(shY + 4)}C${f1(shX + sw + 8)} ${f1(shY + 40)} ${hw + 6} ${f1(hipY - 40)} ${hw + 2} ${f1(hipY + 12)}Q0 ${f1(hipY + 22)} ${-hw - 2} ${f1(hipY + 12)}C${-hw - 6} ${f1(hipY - 40)} ${f1(shX - sw - 8)} ${f1(shY + 40)} ${f1(shX - sw + 6)} ${f1(shY + 4)}Z`, [shX - sw - 6, shY - 6, 2 * sw + 12, hipY - shY + 24]);
      fill(g, b, top, { sh: { a: 1.1, c: sc, k: .42, from: .3 }, rim: o.rim && { c: o.rim, a: 3.9, k: .55, from: .6 } }); if (o.stripes) clip(g, b, () => { for (let i = 0; i < 9; i++) { g.fillStyle = o.stripes; g.fillRect(-110, shY + 16 + i * 26, 220, 9); } }); if (o.wear === 'skirt') { clip(g, b, () => { fill(g, rr(-120, hipY - 34, 240, 300, 0), bot, { sh: { a: 1.1, c: sc, k: .42, from: .2 } }); }); } if (o.deco) clip(g, b, () => o.deco(g, { shX, shY, hipY })); };
    arm(-1); leg(-1); leg(1); hairBack(); fill(g, taper([[shX, shY + 8], nk, [hd[0], hd[1] + R * .6]], [kid ? 26 : 28, kid ? 24 : 26, kid ? 26 : 26]), dark(skin, .14)); drawBody(); if (o.scarf) fill(g, curve([[shX - 30, shY - 2], [shX, shY + 14], [shX + 30, shY - 2], [shX + 24, shY - 18], [shX, shY - 8], [shX - 24, shY - 18]]), o.scarf); face(); arm(1); if (o.over) o.over(g, { hd, R, shX, shY, hipY });
  });
};

/* a close-up hand. Origin = middle of the wrist, fingers point up (-y), about 200 units high at s = 1; turn it with r, mirror it with flip.
   ext: [thumb, index, middle, ring, little] 0 (folded) .. 1 (straight); spread 0..1; back: true = seen from the back (nails); item(g): drawn between the palm and the fingers (something it holds)
   pose shortcuts: 'open', 'relaxed', 'point', 'fist', 'two', 'pinch'. pose 'cup' = an open palm seen from the side, holding what is above it */
const POSE = { open: [1, 1, 1, 1, 1], relaxed: [.8, .85, .8, .72, .66], point: [.2, 1, 0, 0, 0], fist: [.1, 0, 0, 0, 0], two: [.1, 1, 1, 0, 0], pinch: [.75, .55, .9, .92, .9] };
const hand = (g, x, y, s, o = {}) => at(g, x, y, { s, r: o.r || 0, sx: o.flip ? -1 : 1 }, () => {
  const c = o.skin || '#eab08a', z = (a = 1.2, k = .34, from = .4) => ({ sh: { a, c: o.sh || '#9a3f4a', k, from } }), crease = alpha(o.line || '#9a3f4a', .45);
  const cuff = () => { if (o.sleeve) { fill(g, curve([[-42, -14], [0, -20], [42, -14], [56, 90], [0, 104], [-56, 90]], true, .7), o.sleeve, { sh: { a: .6, c: '#1a1446', k: .45, from: .2 } }); fill(g, curve([[-46, -18], [0, -27], [46, -18], [47, 2], [0, -6], [-47, 2]], true, .8), light(o.sleeve, .22)); } };
  if (o.pose === 'cup') { const f = o.curl ?? .5; fill(g, curve([[-150, 34], [-108, 22], [-60, 30], [-40, 66], [-92, 82], [-150, 86]], true, .8), c, z()); for (let i = 3; i >= 0; i--) { const y0 = 30 - i * 9, e = 1 - i * .07; fill(g, taper([[-10, y0 + 26], [48 * e, y0 + 22], [92 * e, y0 - 2 - f * 14], [118 * e, y0 - 26 - f * 44]], [34, 30, 25, 18]), i ? dark(c, .05 * i) : c, z(1.4, .38, .35)); } fill(g, curve([[-84, 26], [-46, 10], [0, 22], [44, 30], [38, 58], [-10, 78], [-64, 76], [-96, 58]], true, .9), c, z(1.4, .4, .35)); fill(g, taper([[-66, 34], [-42, 4], [-14, -20], [2, -34]], [34, 30, 25, 18]), light(c, .06), z(1.6, .3, .4)); if (o.sleeve) fill(g, curve([[-250, 20], [-140, 16], [-132, 52], [-140, 94], [-250, 110]], true, .6), o.sleeve, { sh: { a: 1.4, c: '#1a1446', k: .5, from: .2 } }); return; }
  const ex = o.ext || POSE[o.pose || 'open'], sp = o.spread ?? .6, T = [[-29, -94, -9, 80, 25], [-6, -103, -1.5, 90, 26], [18, -99, 6.5, 82, 24], [38, -84, 16, 64, 20]];
  cuff(); fill(g, rr(-27, -44, 54, 58, 14), c, z(0, .25));
  const thumb = over => { const e = ex[0]; if ((e < .4) !== over) return; const a = lerp(-.25, -2.45 + (1 - sp) * .35, inv(.1, 1, e)), b = [-34, -40], l = 74; fill(g, e < .4 ? taper([[-36, -34], [-32, -58], [-8, -66], [16, -62]], [32, 28, 25, 20]) : taper([[-20, -22], b, [b[0] + Math.cos(a) * l * .55 - 5, b[1] + Math.sin(a) * l * .55], [b[0] + Math.cos(a + .28) * l, b[1] + Math.sin(a + .28) * l]], [36, 32, 27, 19]), c, z()); if (o.back && e >= .4) fill(g, ell(b[0] + Math.cos(a + .26) * l * .92, b[1] + Math.sin(a + .26) * l * .92, 8, 6, a), light(c, .5)); };
  thumb(false);
  const straight = i => { const [bx, by, d, l, w] = T[i], e = ex[i + 1], a = -Math.PI / 2 + d * Math.PI / 180 * (.4 + sp * 1.4), k = (1 - e) * 1.5, p1 = [bx + Math.cos(a) * l * .42, by + Math.sin(a) * l * .42], p2 = [p1[0] + Math.cos(a - k * .55) * l * .34 * (1 - .3 * k), p1[1] + Math.sin(a - k * .55) * l * .34 * (1 - .3 * k)], p3 = [p2[0] + Math.cos(a - k) * l * .26 * (1 - .35 * k), p2[1] + Math.sin(a - k) * l * .26 * (1 - .35 * k)]; fill(g, taper([[bx - Math.cos(a) * 26, by - Math.sin(a) * 26], [bx, by], p1, p2, p3], [w, w * 1.05, w, w * .92, w * .74]), c, z(.6, .32, .45)); if (o.back) fill(g, ell(p3[0] - Math.cos(a - k) * 3, p3[1] - Math.sin(a - k) * 3, w * .27, w * .36, a - k + Math.PI / 2), light(c, .5)); else stroke(g, new Sh(`M${f1(p1[0] - w * .3)} ${f1(p1[1])}L${f1(p1[0] + w * .3)} ${f1(p1[1] - 1)}`), crease, 2.4); };
  [3, 2, 1, 0].forEach(i => ex[i + 1] >= .4 && straight(i));
  fill(g, curve([[-27, -8], [-43, -44], [-43, -90], [-24, -108], [6, -112], [34, -102], [50, -82], [46, -42], [27, -6], [0, 0]], true, .9), c, z(1, .36, .35));
  if (!o.back) { stroke(g, P('M-36-74C-14-66 18-70 40-86'), crease, 2.8); stroke(g, P('M-40-62C-22-50-10-34-10-14'), crease, 2.8); }
  if (o.item) { g.save(); o.item(g); g.restore(); }
  [3, 2, 1, 0].forEach(i => { if (ex[i + 1] >= .4) return; const [bx, by, , l, w] = T[i]; fill(g, taper([[bx, by - 6], [bx + 1, by + 16], [bx - 1, by + 40], [bx - 3, by + 50]], [w * 1.04, w * 1.1, w, w * .8]), light(c, .05), { ...z(1.3, .5, .3), line: alpha(o.line || '#9a3f4a', .5), lw: 2.6 }); });
  thumb(true);
});
/* a close-up eye, r = half its width. open 0..1, look [x,y] -1..1, iris color, lash, brow -1..1 (null = none), wet 0..1. inside(g, r) paints inside the iris (a reflection) */
const eye = (g, x, y, r, o = {}) => at(g, x, y, { s: r / 100, r: o.r || 0, sx: o.flip ? -1 : 1 }, () => {
  const op = clamp(o.open ?? 1, 0, 1.25), lk = o.look || [0, 0], sk = o.skin || '#eab08a', up = -58 * op + 34 * (1 - op), lo = 36 * Math.min(1, op) + 12 * (1 - Math.min(1, op)), top = `C-62 ${f1(up * 1.12)} 44 ${f1(up * 1.3)} 104 8`, sh = new Sh(`M-100 14${top}C60 ${f1(lo * 1.25)}-44 ${f1(lo * 1.3)}-100 14Z`, [-100, up, 204, lo - up + 14]);
  if (o.socket !== false) glow(g, 0, -8, 170, dark(sk, .35), .35, 'multiply');
  if (op > .06) { fill(g, sh, '#fbf6ec', { sh: { a: -1.57, c: '#6f6a9a', k: .55, from: .35 } }); clip(g, sh, () => { const X = lk[0] * 38 + 2, Y = -6 + lk[1] * 24, c = o.iris || '#4f7f8f', R = 45; fill(g, ell(X, Y, R + 3), dark(c, .6)); fill(g, ell(X, Y, R), { rad: [X, Y, R], c: [light(c, .5), c, dark(c, .35)] }); g.save(); g.globalAlpha *= .4; for (let i = 0; i < 26; i++) { const a = i / 26 * TAU, k = .55 + hash(i) * .35; stroke(g, new Sh(`M${f1(X + Math.cos(a) * R * .48)} ${f1(Y + Math.sin(a) * R * .48)}L${f1(X + Math.cos(a) * R * k * 1.05)} ${f1(Y + Math.sin(a) * R * k * 1.05)}`), light(c, .7), 2.2); } g.restore(); const pr = 21 * (o.pupil ?? 1); fill(g, ell(X, Y, pr), '#140f26'); if (o.inside) at(g, X, Y, () => clip(g, ell(0, 0, R), () => o.inside(g, R))); fill(g, ell(X + 15, Y - 17, 9), '#fff'); fill(g, ell(X - 14, Y + 15, 4.5), alpha('#fff', .8)); if (o.wet) fill(g, new Sh(`M-90 14C-44 ${f1(lo * 1.3)} 60 ${f1(lo * 1.25)} 96 8C60 ${f1(lo * (1.2 - .7 * o.wet))}-44 ${f1(lo * (1.25 - .7 * o.wet))}-90 14Z`), alpha('#d9f1ff', .75)); }); }
  const lc = o.line || '#2a1a34'; stroke(g, new Sh(`M-102 15${top}`), lc, 9); if (o.lash !== false) for (let i = 0; i < 7; i++) { const u = .3 + i * .105, v = 1 - u, px = -100 * v * v * v - 186 * v * v * u + 132 * v * u * u + 104 * u * u * u, py = 14 * v * v * v + up * 3.36 * v * v * u + up * 3.9 * v * u * u + 8 * u * u * u, dy = op > .3 ? -1 : 1, l = 17 + i * 2.5; stroke(g, new Sh(`M${f1(px)} ${f1(py)}Q${f1(px + 5 + i)} ${f1(py + dy * l * .6)} ${f1(px + 9 + i * 2.6)} ${f1(py + dy * l)}`), lc, 5); }
  if (op > .3) stroke(g, new Sh(`M-84 ${f1(up * .62 - 22)}C-50 ${f1(up * 1.12 - 24)} 40 ${f1(up * 1.25 - 24)} 92 ${f1(up * .3 - 20)}`), alpha(dark(sk, .4), .7), 5);
  if (o.brow !== null) { const b = o.brow || 0; fill(g, taper([[-104, -92 + b * 14], [-50, -126 - b * 12], [20, -132 - b * 16], [104, -100 - b * 4]], [10, 24, 22, 7]), o.hair || '#3b2234', { sh: { a: 1.4, c: '#1a1030', k: .4 } }); }
});

/* ---------- links: how one picture becomes the next. fn(g, p, A, B): A/B have .draw(g,opts) .at(name) .s ---------- */
const halfDiag = v => Math.max(Math.hypot(v.x - 500, v.y - 500), Math.hypot(v.x + v.w - 500, v.y + v.h - 500), Math.hypot(v.x - 500, v.y + v.h - 500), Math.hypot(v.x + v.w - 500, v.y - 500));
const L = {
  /* the camera flies INTO a thing of the old picture, and the new picture lives inside it */
  dive: (name, o = {}) => (g, p, A, B) => { const q = A.at(name), v = A.s.view, bx = q.sh ? q.sh.box : [q.x - q.r, q.y - q.r, 2 * q.r, 2 * q.r], inr = q.in || (q.sh ? Math.min(bx[2], bx[3]) / 2 * .72 : q.r), k0 = q.rect ? Math.min(bx[2] / v.w, bx[3] / v.h) * .95 : inr / halfDiag(v), e = (o.ease || ease.io)(p), sB = Math.pow(k0, 1 - e), sA = sB / k0, u = (sB - k0) / (1 - k0), cx = lerp(q.x, 500, u), cy = lerp(q.y, 500, u), rot = (o.spin || 0) * (1 - e), roll = (o.roll || 0) * Math.sin(Math.PI * e);
    /* the part of the new world that can be seen: the shape, or the screen, whichever is smaller */
    const z = 1 + Math.abs(rot) * .8 + Math.abs(roll) * .8, X0 = Math.max((bx[0] - q.x) / k0 * z + 500, (v.x - cx) / sB * z + 500), Y0 = Math.max((bx[1] - q.y) / k0 * z + 500, (v.y - cy) / sB * z + 500), X1 = Math.min((bx[0] + bx[2] - q.x) / k0 * z + 500, (v.x + v.w - cx) / sB * z + 500), Y1 = Math.min((bx[1] + bx[3] - q.y) / k0 * z + 500, (v.y + v.h - cy) / sB * z + 500);
    const vB = { ...v, x: Math.min(X0, v.x), y: Math.min(Y0, v.y) }; vB.w = Math.max(X1, v.x + v.w) - vB.x; vB.h = Math.max(Y1, v.y + v.h) - vB.y;
    const wk = ramp(p, 0, .2), wide = roll ? { view: { ...v, x: v.x - v.w * .3 * wk, y: v.y - v.h * .3 * wk, w: v.w * (1 + .6 * wk), h: v.h * (1 + .6 * wk) } } : {};
    g.save(); g.translate(cx, cy); g.rotate(roll); g.scale(sA, sA); g.translate(-q.x, -q.y); A.draw(g, wide); g.restore();
    const show = o.show ? ramp(p, o.show[0], o.show[1]) : ramp(p, .02, .3);
    group(g, show, h => { h.save(); h.translate(cx, cy); h.rotate(roll); h.scale(sA, sA); h.translate(-q.x, -q.y); h.clip((q.sh || ell(q.x, q.y, q.r)).p); h.translate(q.x, q.y); h.rotate(rot - roll); h.scale(k0, k0); h.translate(-500, -500); B.draw(h, { view: vB }); h.restore(); }); },
  /* the old picture shrinks and turns out to live inside a thing of the new picture */
  emerge: (name, o = {}) => (g, p, A, B) => L.dive(name, { ...o, ease: x => 1 - (o.ease || ease.io)(1 - x) })(g, 1 - p, B, A),
  /* the hero of A changes shape into the hero of B. Scenes give hero(s) -> {sh, c} and skip drawing it when s.hide */
  morph: (a, b, o = {}) => (g, p, A, B) => { const e = (o.ease || ease.io)(inv(.1, .86, p)), ha = A.at(a), hb = B.at(b), v = A.s.view; const m = morph(ha.sh, hb.sh, e, { spin: o.spin, puff: o.puff, lag: o.lag }), arc = (o.arc || 0) * Math.sin(Math.PI * e), mx = m.cx, my = m.cy - arc;
    /* the new world spreads out from behind the changing shape, like a drop of paint in water */
    A.draw(g, { hide: a }); const q = inv(.18, .94, p); if (q > 0) { const R = (halfDiag(v) + Math.hypot(mx - 500, my - 500)) * 1.2 * lerp(q * q, q, .3), bl = k => blob(mx, my, Math.max(2, R * k), { n: 13, amp: .16 * (1 - q * .7), t: p * 2.4, seed: o.seed || 6 }); (o.rings || [alpha(ha.c, .35), alpha(light(hb.c, .55), .85)]).forEach((c, i, r) => fill(g, bl(1 + (r.length - i) * .055), c)); clip(g, bl(1), () => B.draw(g, { hide: b })); }
    if (o.under) o.under(g, p, A, B); at(g, 0, -arc, () => { glow(g, m.cx, m.cy, Math.max(m.box[2], m.box[3]) * 1.1, light(mix(ha.c, hb.c, e), .4), .5 * Math.sin(Math.PI * e)); fill(g, m, light(mix(ha.c, hb.c, e), .42 * Math.sin(Math.PI * e)), { sh: { a: 1.1, c: o.shc || '#2a1550', k: .45, from: .25 } }); if (o.on) o.on(g, e, m); }); if (p < .2) group(g, 1 - ramp(p, .02, .2), h => A.draw(h)); if (p > .8) group(g, ramp(p, .8, .99), h => B.draw(h)); },
  /* liquid / ink / light opens from a point and the new picture is inside it */
  bloom: (from, o = {}) => (g, p, A, B) => { const q = typeof from === 'string' ? A.at(from) : from, v = A.s.view, R = (halfDiag(v) + Math.hypot(q.x - 500, q.y - 500)) * 1.18, e = (o.ease || ease.in)(p * .55 + .45 * p * p) * 1, r = Math.max(1, R * (o.k ? Math.pow(p, o.k) : lerp(e, p, .35))); A.draw(g); const sh = (k, x) => o.shape ? o.shape(q.x, q.y, r * k, p) : blob(q.x, q.y, r * k, { n: 14, amp: (o.amp ?? .16) * (1 - p * .6), t: p * 3 + x, seed: 4 }); const cs = o.rings || []; cs.forEach((c, i) => fill(g, sh(1 + (cs.length - i) * (o.rw ?? .08), i * .4), c)); clip(g, sh(1, 0), () => B.draw(g)); },
  /* a level rises (water, sand, light) and the new picture is under it. dir: 1 rises, -1 falls from above */
  pour: (o = {}) => (g, p, A, B) => { const v = A.s.view, d = o.dir || 1, e = ease.sine(p), amp = (o.amp ?? 34) * Math.sin(Math.PI * clamp(p * 1.02)) + 1, y0 = d > 0 ? v.y + v.h + 60 : v.y - 60, y1 = d > 0 ? v.y - 90 : v.y + v.h + 90, y = lerp(y0, y1, e), T = A.s.T; A.draw(g, o.a); const w = (k, ph) => { const s = wave(v, y + k, T * 2.2 + p * 5, { amp, len: o.len || 420, ph }); return d > 0 ? s : new Sh(wave(v, y + k, T * 2.2 + p * 5, { amp, len: o.len || 420, ph, to: v.y - 80 }).d, [v.x, v.y, v.w, y - v.y]); }; (o.rings || ['#fff6df', '#8fd3e8']).forEach((c, i, a) => fill(g, w(-d * (a.length - i) * (o.rw ?? 20), i * .7), c)); clip(g, w(0, 1.4), () => B.draw(g)); },
  /* the paper turns over like a book page; the next picture is under it. dir 1: turns to the right (Hebrew book) */
  page: (o = {}) => (g, p, A, B) => { const v = A.s.view, d = o.dir ?? 1, e = ease.sine(p), pad = 40, W = v.w + 2 * pad, x = d > 0 ? v.x - pad + W * e * 1.18 : v.x + v.w + pad - W * e * 1.18, tilt = (o.tilt ?? 120) * Math.sin(Math.PI * p) * d; B.draw(g); const fold = poly(d > 0 ? [[x + tilt, v.y - 20], [v.x + v.w + 80, v.y - 20], [v.x + v.w + 80, v.y + v.h + 20], [x - tilt, v.y + v.h + 20]] : [[x + tilt, v.y - 20], [v.x - 80, v.y - 20], [v.x - 80, v.y + v.h + 20], [x - tilt, v.y + v.h + 20]]); const sh = g.createLinearGradient(x, 0, x - d * 170, 0); sh.addColorStop(0, 'rgba(12,8,40,.5)'); sh.addColorStop(1, 'rgba(12,8,40,0)'); g.fillStyle = sh; g.fill(poly([[x + tilt, v.y - 20], [x + tilt - d * 170, v.y - 20], [x - tilt - d * 170, v.y + v.h + 20], [x - tilt, v.y + v.h + 20]]).p); clip(g, fold, () => A.draw(g)); const bw = Math.min(W * .34, Math.abs(d > 0 ? x - v.x + pad : v.x + v.w + pad - x)) * (1 - .3 * p); const bk = curve([[x + tilt, v.y - 20], [x + tilt + d * bw * .9, v.y - 30], [x + d * bw, 500], [x - tilt + d * bw * .8, v.y + v.h + 30], [x - tilt, v.y + v.h + 20]], true, .35); fill(g, bk, { lin: [x, 0, x + d * bw, 0], c: [o.back2 || '#cdb68c', o.back || '#fbf0d5', o.back || '#fff8e6', '#d9c49a'] }, { sh: { a: d > 0 ? 0 : Math.PI, c: '#6a4a6a', k: .35, from: .5 } }); },
  /* the camera travels through one long world; fg(g,x,p) may draw something that passes close to the lens. dir [x,y] */
  travel: (dir = [1, 0], o = {}) => (g, p, A, B) => { const v = A.s.view, e = (o.ease || ease.io)(p), f = o.feather ?? 420, X = dir[0] !== 0, sg = X ? Math.sign(dir[0]) : Math.sign(dir[1]), D = (X ? v.w : v.h) + f * .5, off = D * (1 - e) * sg;
    const vA = { ...v }, vB = { ...v }; if (X) { vA.w += f; if (sg < 0) vA.x -= f; vB.w += f; if (sg > 0) vB.x -= f; } else { vA.h += f; if (sg < 0) vA.y -= f; vB.h += f; if (sg > 0) vB.y -= f; }
    /* both worlds move together and melt into each other along a soft seam; the view settles so nothing pops at the ends */
    const vAe = X ? { ...v, x: lerp(v.x, vA.x, ramp(p, 0, .2)), w: lerp(v.w, vA.w, ramp(p, 0, .2)) } : { ...v, y: lerp(v.y, vA.y, ramp(p, 0, .2)), h: lerp(v.h, vA.h, ramp(p, 0, .2)) }, vBe = X ? { ...v, x: lerp(vB.x, v.x, ramp(p, .8, 1)), w: lerp(vB.w, v.w, ramp(p, .8, 1)) } : { ...v, y: lerp(vB.y, v.y, ramp(p, .8, 1)), h: lerp(vB.h, v.h, ramp(p, .8, 1)) };
    g.save(); g.translate(X ? off - D * sg : 0, X ? 0 : off - D * sg); const xt = f * .6 * ramp(p, 0, .2); A.draw(g, { view: X ? { ...vAe, x: Math.min(vAe.x, v.x), w: vAe.w + xt } : { ...vAe, h: vAe.h + xt } }); g.restore();
    layer(g, h => { h.save(); h.translate(X ? off : 0, X ? 0 : off); B.draw(h, { view: vBe }); h.restore(); const edge = (X ? (sg > 0 ? v.x : v.x + v.w) : (sg > 0 ? v.y : v.y + v.h)) + off, q = X ? h.createLinearGradient(edge - sg * f, 0, edge + sg * f * .15, 0) : h.createLinearGradient(0, edge - sg * f, 0, edge + sg * f * .15); q.addColorStop(0, 'rgba(0,0,0,0)'); q.addColorStop(1, '#000'); h.globalCompositeOperation = 'destination-in'; h.fillStyle = q; h.fillRect(v.x - 5, v.y - 5, v.w + 10, v.h + 10); });
    if (o.fg) o.fg(g, lerp(v.x + v.w + (o.fw || 700), v.x - (o.fw || 700), dir[0] >= 0 ? e : 1 - e), p, v); },
  /* something sweeps across and leaves the new picture behind it. by(g,x,y,p,s): draw it; edge follows x */
  sweep: (by, o = {}) => (g, p, A, B) => { const v = A.s.view, d = o.dir || 1, w = o.w || 260, e = (o.ease || ease.sine)(p), x = d > 0 ? lerp(v.x - w, v.x + v.w + w, e) : lerp(v.x + v.w + w, v.x - w, e); A.draw(g); const k = o.edge || 90, a = []; for (let i = 0; i <= 8; i++) { const y = v.y - 20 + (v.h + 40) * i / 8; a.push([x + Math.sin(i * 1.3 + p * 6) * k * .5 + (o.slant || 0) * (y - 500), y]); } const c = curve(a, false), m = new Sh(c.d + (d > 0 ? `L${v.x - 400} ${v.y + v.h + 20}L${v.x - 400} ${v.y - 20}Z` : `L${v.x + v.w + 400} ${v.y + v.h + 20}L${v.x + v.w + 400} ${v.y - 20}Z`)); clip(g, m, () => B.draw(g)); by(g, x, 500, p, A.s); },
  /* the picture folds up in paper strips and the next one is on the other side. n strips */
  fold: (o = {}) => (g, p, A, B) => { const v = A.s.view, n = o.n || 6, vert = o.vert; fill(g, rr(v.x - 5, v.y - 5, v.w + 10, v.h + 10), o.bg || '#1a1446'); for (let i = 0; i < n; i++) { const q = clamp(p * 1.7 - (o.rev ? n - 1 - i : i) / n * .7), c = Math.cos(Math.PI * q), S = c > 0 ? A : B, k = Math.max(.004, Math.abs(c)), len = (vert ? v.h : v.w) / n, m = (vert ? v.y : v.x) + len * (i + .5); g.save(); vert ? (g.translate(0, m), g.scale(1, k), g.translate(0, -m)) : (g.translate(m, 0), g.scale(k, 1), g.translate(-m, 0)); g.beginPath(); vert ? g.rect(v.x, m - len / 2 - .6, v.w, len + 1.2) : g.rect(m - len / 2 - .6, v.y, len + 1.2, v.h); g.clip(); S.draw(g); g.fillStyle = `rgba(16,8,44,${(.6 * (1 - k)).toFixed(3)})`; g.fillRect(v.x, v.y, v.w, v.h); g.restore(); } },
  /* a shape-shaped iris: closes on a thing of A, opens on a thing of B. shape(x,y,r) */
  iris: (a, b, o = {}) => (g, p, A, B) => { const v = A.s.view, qa = A.at(a), qb = B.at(b), R = halfDiag(v) * 1.9, f = o.shape || ((x, y, r) => ell(x, y, r)); fill(g, rr(v.x - 5, v.y - 5, v.w + 10, v.h + 10), o.bg || '#140f36'); const r0 = o.min ?? 60; const [S, q, r] = p < .5 ? [A, qa, lerp(R, r0, ease.out(p * 2))] : [B, qb, lerp(r0, R, ease.in(p * 2 - 1))]; const m = p < .5 ? smooth(p * 2) : smooth(2 - p * 2), mx = lerp(q.x, lerp(qa.x, qb.x, .5), m * .9), my = lerp(q.y, lerp(qa.y, qb.y, .5), m * .9); clip(g, f(mx, my, r), () => { g.save(); g.translate(mx - q.x, my - q.y); S.draw(g); g.restore(); }); if (o.line) stroke(g, f(mx, my, r), o.line, o.lw || 10); },
};

/* ---------- the song runtime ---------- */
const songs = {}; let cur = null;
const key = ln => ln.words.length ? ln.words.map(w => w.w).join(' ') : (ln.card || []).join(' / ');
function setup(SONG, def) {
  const beats = [], Ls = SONG.lines, push = (k, start, end, lines) => beats.push({ k, start, end, lines: lines || [], n: 0 });
  push('intro', 0, Ls[0].s);
  const GAP = def.gapMin ?? 6;
  let stop = false;
  Ls.forEach((ln, i) => {
    const k = def.lines[key(ln)], prev = Ls[i - 1];
    if (window.ART_PARTIAL && (stop || !k)) { stop = true; return; }
    if (!k && !window.ART_PARTIAL) throw new Error('no scene for line ' + (i + 1) + ': ' + key(ln));
    if (prev && ln.s - prev.e > GAP) push('gap', prev.e + .7, ln.s);
    const last = beats[beats.length - 1];
    if (last.k === k) { last.lines.push(ln); last.end = ln.e; return; }
    push(k, ln.s, ln.e, [ln]);
  });
  if (!stop) push('outro', Math.min(Ls[Ls.length - 1].e + 1.1, SONG.duration - 1), SONG.duration);
  const seen = {};
  beats.forEach((b, j) => {
    b.n = seen[b.k] = (seen[b.k] ?? -1) + 1;
    const pb = beats[j - 1]; if (!pb) { b.D = 0; b.t0 = 0; return; }
    const sc = def.scenes[b.k] || {}, want = sc.linkD || def.linkD || 1.25;
    if (!b.lines.length) { b.D = Math.min(want, 1.6); b.t0 = b.start; return; }
    const len0 = b.start - pb.start, len1 = (beats[j + 1]?.start ?? SONG.duration) - b.start;
    const gap = b.start - pb.end; b.D = clamp(Math.min(gap < .4 ? Math.min(want, 1.15) : want, len0 * .55, len1 * .75), .42, 2.2);
    b.t0 = Math.max(pb.start + .1, b.start - clamp(gap + .25, b.D * .42, b.D * .74));
  });
  beats.forEach((b, j) => { b.t1 = beats[j + 1] ? beats[j + 1].t0 : SONG.duration + 5; });
  const S = { SONG, def, beats, title: SONG.title };
  return S;
}
const viewFor = (W, H, o = {}) => { const k = Math.min(W, H) / 1000 * (o.zoom || 1), cy = o.cy ?? .5; return { k, x: 500 - W / 2 / k, y: 500 - H * cy / k, w: W / k, h: H / k }; };
function stateOf(S, j, t, T, view, hide) {
  const b = S.beats[j], ln = b.lines[0];
  const s = { t: t - b.t0, u: clamp((t - b.start) / Math.max(.5, b.end - b.start)), T, abs: t, view, n: b.n, hide, dur: b.end - b.start, on: b.start - b.t0, len: b.t1 - b.t0, words: ln ? ln.words.length : 0, title: S.title };
  /* w(i,d): 0..1 starting when word i is sung, over d seconds. ws(i): seconds since word i started. again(m): seconds since the m-th repeat of the line */
  s.ws = i => { if (!ln || !ln.words.length) return t - b.start - i * .5; const w = ln.words[Math.min(i, ln.words.length - 1)]; return t - w.s; };
  s.w = (i, d = .6) => clamp(s.ws(i) / d);
  s.sp = (i, f, z) => spring(s.ws(i), f, z);
  s.again = m => b.lines[m] ? t - b.lines[m].s : -1;
  s.sing = (() => { for (const l of b.lines) for (const w of l.words) if (t >= w.s && t < w.e) return Math.abs(Math.sin((t - w.s) * 9)) * .6 + .4; return 0; })();
  return s;
}
const wrap = (S, j, t, T, view) => { const b = S.beats[j], sc = S.def.scenes[b.k], s = stateOf(S, j, t, T, view); const me = { k: b.k, scene: sc, s, with: (x, before, after) => ({ ...me, draw: (g, o = {}) => { before && before(g, o); me.draw(g, { ...o, ...x }); after && after(g, o); } }), draw: (g, o = {}) => { const k0 = sceneK; sceneK = scaleOf(g) || 1; g.save(); try { sc.draw(g, { ...s, ...o }); } finally { sceneK = k0; } g.restore(); }, at: name => { const f = sc.at && sc.at[name]; if (!f) throw new Error(`scene "${b.k}" has no at.${name}`); return f(s); } }; return me; };
function linkFor(S, a, b) { const l = S.def.links; return l[a + '>' + b] || l['*>' + b] || l[a + '>*'] || null; }
function frame(g, W, H, t, o = {}) {
  const S = cur, v = viewFor(W, H, o), T = t + (o.idle || 0); baseK = sceneK = v.k; let j = 0; for (let i = 0; i < S.beats.length; i++) if (S.beats[i].t0 <= t) j = i; else break;
  const b = S.beats[j]; g.save(); g.setTransform(1, 0, 0, 1, 0, 0); g.globalAlpha = 1; g.globalCompositeOperation = 'source-over'; g.scale(v.k, v.k); g.translate(-v.x, -v.y); depth = 0;
  const B = wrap(S, j, t, T, v); const p = b.D ? clamp((t - b.t0) / b.D) : 1;
  if (p < 1 && j > 0) { const A = wrap(S, j - 1, t, T, v), f = linkFor(S, A.k, B.k); if (!f) throw new Error('no link ' + A.k + '>' + B.k); f(g, p, A, B); } else B.draw(g);
  if (S.def.finish) { g.save(); S.def.finish(g, { ...B.s, p }); g.restore(); } else finish(g, v, {});
  g.restore();
}
/* paper texture + soft vignette over the whole picture */
function finish(g, v, o = {}) { const pat = g.createPattern(texture(o.tex || 'paper'), 'repeat'); const q = (o.scale || 1.5) * .7 / Math.max(.35, v.k); pat.setTransform(new DOMMatrix([q, 0, 0, q, 0, 0])); g.save(); g.globalCompositeOperation = o.op || 'soft-light'; g.globalAlpha = o.a ?? .3; g.fillStyle = pat; g.fillRect(v.x, v.y, v.w, v.h); g.restore(); if (o.vig !== 0) { const R = Math.hypot(v.w, v.h) / 2, c = g.createRadialGradient(v.x + v.w / 2, v.y + v.h / 2, R * .55, v.x + v.w / 2, v.y + v.h / 2, R * 1.05); c.addColorStop(0, alpha(o.vc || '#0b0630', 0)); c.addColorStop(1, alpha(o.vc || '#0b0630', o.vig ?? .38)); g.fillStyle = c; g.fillRect(v.x, v.y, v.w, v.h); } }
/* a finished scene as a small picture inside a shape: book pages, frames on a wall. Drawn once and reused */
const snaps = new Map();
function snap(g, k, sh, o = {}) { const S = cur, [x, y, w, h] = sh.box, px = clamp(Math.ceil(sharp(g) * Math.max(w, h) / 64) * 64, 64, 768), id = S.SONG.id + k + px + (w / h).toFixed(2) + (o.z ? '|' + [o.x, o.y, o.z] : ''); let c = snaps.get(id); if (!c) { const r = w / h; c = mk(Math.round(r >= 1 ? px : px * r), Math.round(r >= 1 ? px / r : px)); const d = depth; const sk = sceneK; thumb(c.getContext('2d'), c.width, c.height, k, 0, { ...o, keepK: 1 }); sceneK = sk; depth = d; snaps.set(id, c); if (snaps.size > 60) snaps.delete(snaps.keys().next().value); } g.save(); g.clip(sh.p); g.drawImage(c, x, y, w, h); g.restore(); }
/* a repeating pattern (wallpaper, tiles, fabric, bricks). fn(g) paints ONE w x h tile, once; then it costs nothing. id must be unique in the song */
const tiles = new Map();
function tile(g, sh, id, w, h, fn, o = {}) { let c = tiles.get(id); if (!c) { const k = o.res || 2; c = mk(Math.ceil(w * k), Math.ceil(h * k)); const x = c.getContext('2d'), d = depth; x.scale(c.width / w, c.height / h); [-1, 0, 1].forEach(i => [-1, 0, 1].forEach(j => { x.save(); x.translate(i * w, j * h); if (o.wrap !== false || (!i && !j)) fn(x); x.restore(); })); depth = d; c.pat = x.createPattern(c, 'repeat'); tiles.set(id, c); } g.save(); g.globalAlpha *= o.a ?? 1; if (o.op) g.globalCompositeOperation = o.op; c.pat.setTransform(new DOMMatrix([w / c.width * (o.s || 1), 0, 0, h / c.height * (o.s || 1), o.x || 0, o.y || 0])); g.fillStyle = c.pat; if (sh.p) g.fill(sh.p); else g.fillRect(sh.x - 2, sh.y - 2, sh.w + 4, sh.h + 4); g.restore(); }
/* a heavy part of a picture that never moves (a forest, a city, a crowd): painted once at screen sharpness and reused. box = [x,y,w,h] in scene units; fn must not use time */
/* how sharp a cached part has to be: the size it has in its own picture on this screen. The zoom of a link is left out on purpose: a dive would
   otherwise repaint the same forest at every zoom step. Steps of 1.6 so that a slow camera move inside a picture does not repaint either */
let baseK = 1, sceneK = 1;
const scaleOf = g => { const m = g.getTransform(); return Math.hypot(m.a, m.b); };
const sharp = g => { const e = Math.ceil(Math.log(Math.max(.02, scaleOf(g) / sceneK)) / Math.log(1.6) - .25); return +clamp(baseK * 1.15 * Math.pow(1.6, e), .1, 2.6).toFixed(3); };
const stills = new Map(); let stillPx = 0;
function still(g, id, box, fn) { const [x, y, w, h] = box, k = sharp(g), key = id + '|' + k + '|' + box.map(Math.round); let c = stills.get(key); if (!c) { c = mk(Math.max(1, Math.ceil(w * k)), Math.max(1, Math.ceil(h * k))); const q = c.getContext('2d'), d = depth; q.scale(k, k); q.translate(-x, -y); q.__v = g.__v; fn(q); depth = d; stills.set(key, c); stillPx += c.width * c.height; while (stillPx > 48e6 && stills.size > 4) { const [k0, c0] = stills.entries().next().value; stills.delete(k0); stillPx -= c0.width * c0.height; } } else { stills.delete(key); stills.set(key, c); } g.drawImage(c, x, y, w, h); }
/* one still scene (for the line strip) */
function thumb(g, W, H, k, n = 0, o = {}) { const S = cur, j = S.beats.findIndex(b => b.k === k); if (j < 0) return; const b = S.beats[j], sc = S.def.scenes[k], t = Math.min(b.start + (sc.poster ?? .82) * Math.max(.6, b.end - b.start), b.t1 - .05), z = o.z ? o : sc.thumb || {}; const v = viewFor(W, H, {}), b0 = baseK; if (!o.keepK && baseK < v.k) baseK = v.k; g.save(); g.setTransform(1, 0, 0, 1, 0, 0); g.scale(v.k, v.k); g.translate(-v.x, -v.y); cam(g, { x: z.x ?? 500, y: z.y ?? 500, z: z.z ?? 1 }, () => wrap(S, j, t, t, { ...v, x: v.x - 400, y: v.y - 400, w: v.w + 800, h: v.h + 800 }).draw(g)); g.restore(); baseK = b0; }

window.ART = {
  register: (slug, def) => { songs[slug] = def; }, songs,
  load: (slug, SONG) => { cur = songs[slug] ? setup(SONG, songs[slug]) : null; return cur; },
  get song() { return cur; }, frame,
  /* the moment whose picture is the cover: the opening picture when it is complete. Shown before anyone presses play */
  get coverT() { const [b, n] = cur.beats, p = (cur.def.scenes.intro || {}).poster ?? .82; return clamp(p * b.end, 0, Math.max(0, n.t0 - .02)); },
  thumb, viewFor, key, linkFor,
  kit: { TAU, clamp, lerp, inv, smooth, ramp, ease, spring, bump, rng, hash, noise, mix, alpha, dark, light, ramps, Sh, P, ell, rr, poly, curve, blob, star, heart, drop, leaf, arc: arcSh, taper, warp, move, morph, along, fill, shade, stroke, drawOn, glow, at, clip, cam, layer, group, texture, finish, sky, stars, cloud, moon, sun, faceOn, snap, tile, still, sharp, wave, waveY, sea, hill, hillY, grass, cypress, tree, house, bird, butterfly, fish, flower, flame, note, person, hand, eye, L, halfDiag },
};
})();
