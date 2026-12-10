'use strict';
/* BabiTime – samostatná appka.
   Data: Supabase (jen přes funkce s osobním kódem), obsah šifrovaný rodinným heslem v zařízení (AES-GCM, klíč z PBKDF2).
   Bez nastavení v config.js běží v ukázkovém režimu jen v tomto prohlížeči. */
(() => {
const CFG = window.CAS_CONFIG || {};
const REMOTE = !!(CFG.supabaseUrl && CFG.supabaseKey && !/VLOZTE|XXXX/i.test(CFG.supabaseUrl + CFG.supabaseKey));
const ITER = 600000;            // PBKDF2 iterace (doporučení OWASP pro SHA-256)
const POLL = 30000;             // jak často se dívat na změny, když je appka otevřená
const KEEP_MONTHS = 2;          // stáří, po kterém se záznamy mažou

const $ = s => document.querySelector(s), $$ = s => [...document.querySelectorAll(s)];
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const pad = n => String(n).padStart(2, '0');
const ymd = d => d.getFullYear() + '-' + pad(d.getMonth() + 1) + '-' + pad(d.getDate());
const parse = s => { const [a, b, c] = String(s).split('-').map(Number); return new Date(a, (b || 1) - 1, c || 1); };
const addD = (s, n) => { const d = parse(s); d.setDate(d.getDate() + n); return ymd(d); };
const addM = (s, n) => { const d = parse(s), day = d.getDate(); d.setDate(1); d.setMonth(d.getMonth() + n); d.setDate(Math.min(day, new Date(d.getFullYear(), d.getMonth() + 1, 0).getDate())); return ymd(d); };
const today = () => ymd(new Date());
const nid = () => crypto.randomUUID ? crypto.randomUUID() : ([1e7]+-1e3+-4e3+-8e3+-1e11).replace(/[018]/g, c => (c ^ crypto.getRandomValues(new Uint8Array(1))[0] & 15 >> c / 4).toString(16));
const DN = ['Ne','Po','Út','St','Čt','Pá','So'], DL = ['neděle','pondělí','úterý','středa','čtvrtek','pátek','sobota'];
const MN = ['Leden','Únor','Březen','Duben','Květen','Červen','Červenec','Srpen','Září','Říjen','Listopad','Prosinec'];
const MG = ['ledna','února','března','dubna','května','června','července','srpna','září','října','listopadu','prosince'];
const DEF = {kids:[{id:'k1',name:'Syn'},{id:'k2',name:'Synovec'}],people:[{id:'p1',name:'Babička',role:'grandma'},{id:'p2',name:'Dan',role:'parent'},{id:'p3',name:'Rodiče synovce',role:'parent'}]};
const LS = 'babitime-';
const lsGet = k => { try { return JSON.parse(localStorage.getItem(LS + k)); } catch (e) { return null; } };
const lsSet = (k, v) => { try { v == null ? localStorage.removeItem(LS + k) : localStorage.setItem(LS + k, JSON.stringify(v)); } catch (e) {} };

let fam = {kids: [], people: []}, events = [], me = null, canWrite = true, local = !REMOTE;
let seen = Date.now() - 3 * 864e5;
let month = today().slice(0, 7), sel = today(), span = 14, editing = null, lastDeleted = null;
// vzdálený režim
let token = null, myMid = null, isAdmin = false, key = null, kv = 0, salt = null, famUpd = null;
let encEv = {};                  // id -> {blob, kv} (pro mezipaměť a porovnání změn)
let encFam = null;               // {salt, kv, blob}
let pollT = null, started = false, famDone = null, nextMsg = '';
const pwChanged = () => { stopPoll(); key = null; famDone = null; nextMsg = 'Rodinné heslo se změnilo. Zadej prosím nové.'; keyDrop().then(boot); };

/* ================= šifrování ================= */
const te = s => new TextEncoder().encode(s), td = b => new TextDecoder().decode(b);
const b64 = u8 => { let s = ''; for (let i = 0; i < u8.length; i += 0x8000) s += String.fromCharCode.apply(null, u8.subarray(i, i + 0x8000)); return btoa(s); };
const unb64 = s => Uint8Array.from(atob(s), c => c.charCodeAt(0));
const rnd = n => crypto.getRandomValues(new Uint8Array(n));
const hex = u8 => [...u8].map(b => b.toString(16).padStart(2, '0')).join('');
const b64url = u8 => b64(u8).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
const normPw = pw => String(pw || '').normalize('NFC').trim();
async function deriveKey(pw, saltB64) {
  const base = await crypto.subtle.importKey('raw', te(normPw(pw)), 'PBKDF2', false, ['deriveKey']);
  return crypto.subtle.deriveKey({name: 'PBKDF2', hash: 'SHA-256', salt: unb64(saltB64), iterations: ITER}, base, {name: 'AES-GCM', length: 256}, false, ['encrypt', 'decrypt']);
}
async function enc(k, obj, aad) {
  const iv = rnd(12);
  const ct = new Uint8Array(await crypto.subtle.encrypt({name: 'AES-GCM', iv, additionalData: te(aad)}, k, te(JSON.stringify(obj))));
  const out = new Uint8Array(12 + ct.length); out.set(iv); out.set(ct, 12);
  return 'v1.' + b64(out);
}
async function dec(k, blob, aad) {
  if (!blob || !blob.startsWith('v1.')) throw new Error('bad_blob');
  const raw = unb64(blob.slice(3));
  const pt = await crypto.subtle.decrypt({name: 'AES-GCM', iv: raw.subarray(0, 12), additionalData: te(aad)}, k, raw.subarray(12));
  return JSON.parse(td(pt));
}
const sha256hex = async s => hex(new Uint8Array(await crypto.subtle.digest('SHA-256', te(s))));

/* Klíč se drží v IndexedDB jako „neexportovatelný“: appka s ním umí šifrovat, ale nejde z telefonu vytáhnout. */
const idb = (mode, fn) => new Promise((res, rej) => {
  const r = indexedDB.open('babitime', 1);
  r.onupgradeneeded = () => r.result.createObjectStore('kv');
  r.onerror = () => rej(r.error);
  r.onsuccess = () => { const tx = r.result.transaction('kv', mode), st = tx.objectStore('kv'), q = fn(st); tx.oncomplete = () => { res(q && q.result); r.result.close(); }; tx.onerror = () => rej(tx.error); };
});
const keyLoad = () => idb('readonly', st => st.get('key')).catch(() => null);
const keySave = v => idb('readwrite', st => st.put(v, 'key')).catch(() => {});
const keyDrop = () => idb('readwrite', st => st.delete('key')).catch(() => {});

/* ================= server ================= */
async function rpc(fn, args = {}) {
  let r;
  try {
    r = await fetch(CFG.supabaseUrl.replace(/\/+$/, '') + '/rest/v1/rpc/' + fn, {
      method: 'POST', cache: 'no-store', referrerPolicy: 'no-referrer',
      headers: {'apikey': CFG.supabaseKey, 'Content-Type': 'application/json'},
      body: JSON.stringify({p_token: token, ...args})
    });
  } catch (e) { const er = new Error('offline'); er.code = 'offline'; throw er; }
  const t = await r.text();
  if (!r.ok) { let m = ''; try { m = JSON.parse(t).message; } catch (e) {} const er = new Error(m || 'http_' + r.status); er.code = m || 'http_' + r.status; throw er; }
  return t ? JSON.parse(t) : null;
}
const saveCache = () => { if (REMOTE) lsSet('cache', {fam: encFam, events: Object.entries(encEv).map(([id, v]) => ({id, ...v})), me: myMid, admin: isAdmin}); };
const forget = async () => { lsSet('token', null); lsSet('cache', null); lsSet('seen', null); await keyDrop(); };

/* ================= pomocné pro rodinu ================= */
const pName = id => (fam.people.find(p => p.id === id) || {}).name || 'Někdo';
const AC = ['#0e7490','#2f9e6f','#c2410c','#7c6f9b','#d6534f','#b7791f','#3b82f6','#be5a8a','#4b5563','#1f2933'];
const pci = (p, i) => p && Number.isInteger(p.color) && p.color >= 0 && p.color < 10 ? p.color : i % 10;
const pColor = id => { const i = fam.people.findIndex(p => p.id === id); return i < 0 ? '#66737f' : AC[pci(fam.people[i], i)]; };
const av = (id, c = '') => `<span class="av ${c}" style="background:${pColor(id)}" aria-hidden="true">${esc((pName(id).trim()[0] || '?').toUpperCase())}</span>`;
const kName = id => (fam.kids.find(k => k.id === id) || {}).name || '?';
const isGrandma = () => (fam.people.find(p => p.id === me) || {}).role === 'grandma';
const dLong = s => { const d = parse(s); return DL[d.getDay()] + ' ' + d.getDate() + '. ' + MG[d.getMonth()]; };
const tm = e => e.allDay ? 'celý den' : (e.from || '?') + '–' + (e.to || '?');
const meFromMid = () => { const p = fam.people.find(p => p.mid && p.mid === myMid); me = p ? p.id : null; };

/* ================= svátky ================= */
/* ---- opakování: řada „každý týden“ se rozbalí na jednotlivé dny ---- */
let OCC = [];
const lastDay = e => (e.rep && e.rep.until) || e.end || e.date;
const DW = ['každou neděli','každé pondělí','každé úterý','každou středu','každý čtvrtek','každý pátek','každou sobotu'];
const dm = s => parse(s).getDate() + '. ' + MG[parse(s).getMonth()];
const repText = e => DW[parse(e.date).getDay()] + ' do ' + dm(e.rep.until);
function expand() {
  const out = [];
  for (const e of events) {
    if (!(e.type === 'need' && e.rep && e.rep.until)) { out.push(e); continue; }
    const skip = e.skip || [];
    for (let d = e.date, i = 0; d <= e.rep.until && i < 60; d = addD(d, 7), i++) {
      const sk = skip.includes(d);
      out.push({...e, id: e.id + '@' + d, _sid: e.id, date: d, status: sk ? 'no' : e.status, _skip: sk});
    }
  }
  OCC = out;
}
const sid = e => e._sid || e.id;
const nextOcc = e => OCC.filter(o => sid(o) === e.id && !o._skip && o.date >= today()).map(o => o.date).sort()[0];

const HC = {};
function hols(y) {
  if (HC[y]) return HC[y];
  const a=y%19,b=Math.floor(y/100),c=y%100,d=Math.floor(b/4),e=b%4,f=Math.floor((b+8)/25),g=Math.floor((b-f+1)/3),h=(19*a+b-d-g+15)%30,i=Math.floor(c/4),k=c%4,l=(32+2*e+2*i-h-k)%7,m=Math.floor((a+11*h+22*l)/451),mo=Math.floor((h+l-7*m+114)/31),da=((h+l-7*m+114)%31)+1;
  const ea = ymd(new Date(y, mo - 1, da)), r = {};
  [['01-01','Nový rok, Den obnovy českého státu'],['05-01','Svátek práce'],['05-08','Den vítězství'],['07-05','Cyril a Metoděj'],['07-06','Den upálení mistra Jana Husa'],['09-28','Den české státnosti'],['10-28','Vznik Československa'],['11-17','Den boje za svobodu a demokracii'],['12-24','Štědrý den'],['12-25','1. svátek vánoční'],['12-26','2. svátek vánoční']].forEach(([md, n]) => r[y + '-' + md] = n);
  r[addD(ea, -2)] = 'Velký pátek'; r[addD(ea, 1)] = 'Velikonoční pondělí';
  return HC[y] = r;
}
const hol = ds => hols(+ds.slice(0, 4))[ds] || '';
function overlap(a, b) { return a.allDay || b.allDay || ((a.from || '00:00') < (b.to || '24:00') && (b.from || '00:00') < (a.to || '24:00')); }
function info(ds) {
  const blocks = OCC.filter(e => e.type === 'block' && e.date <= ds && (e.end || e.date) >= ds).sort((a, b) => (a.from || '').localeCompare(b.from || ''));
  const needs = OCC.filter(e => e.type === 'need' && e.date === ds).sort((a, b) => (a.allDay ? '' : a.from || '').localeCompare(b.allDay ? '' : b.from || ''));
  const aways = OCC.filter(e => e.type === 'away' && e.date <= ds && (e.end || e.date) >= ds);
  const live = needs.filter(n => n.status !== 'no');
  const bad = new Set();
  live.forEach(n => { if (blocks.some(b => overlap(n, b)) || aways.some(a => overlap(n, a) && (a.kids || []).some(k => (n.kids || []).includes(k)))) bad.add(n.id); live.forEach(m => { if (m !== n && m.status === 'ok' && n.status === 'ok' && overlap(m, n) && String(m.who) !== String(n.who)) bad.add(n.id); }); });
  const awayKids = [...new Set(aways.flatMap(a => a.kids || []))];
  return {blocks, needs, aways, awayKids, full: blocks.some(b => b.allDay), ok: live.some(n => n.status === 'ok'), open: live.some(n => n.status === 'open'), bad};
}

/* ================= vykreslení ================= */
function renderGrid() {
  const [y, m] = month.split('-').map(Number), first = new Date(y, m - 1, 1), t = today();
  $('#mtitle').textContent = MN[m - 1] + ' ' + y;
  const start = addD(ymd(first), -((first.getDay() + 6) % 7));
  let h = ['Po','Út','St','Čt','Pá','So','Ne'].map((d, i) => `<div class="dn${i > 4 ? ' wk' : ''}">${d}</div>`).join('');
  for (let i = 0; i < 42; i++) {
    const ds = addD(start, i), d = parse(ds); if (i === 35 && d.getMonth() !== m - 1) break;
    const f = info(ds), c = ['d'];
    const hn = hol(ds); if (hn) c.push('hol'); else if (d.getDay() % 6 === 0) c.push('we');
    if (d.getMonth() !== m - 1) c.push('out'); if (ds < t) c.push('past'); if (ds === t) c.push('today'); if (ds === sel) c.push('sel');
    if (f.aways.length) c.push('aw'); if (f.full) c.push('b'); else if (f.blocks.length) c.push('pb'); if (f.ok) c.push('ok'); if (f.bad.size) c.push('bad');
    const dots = f.needs.filter(n => n.status !== 'no').slice(0, 3).map(n => `<i class="${n.status === 'ok' ? '' : 'o'}"></i>`).join('');
    const lab = dLong(ds) + (hn ? ', ' + hn : '') + (f.full ? ', babi má svůj program' : '') + (f.ok ? ', domluveno, jsou spolu' : '') + (f.open ? ', čeká na babi' : '') + (f.aways.length ? ', ' + f.awayKids.map(kName).join(' a ') + ' má program s rodinou' : '');
    h += `<button class="${c.join(' ')}" data-day="${ds}" aria-label="${esc(lab)}">${hn ? '<span class="hn" aria-hidden="true">★</span>' : ''}<span>${d.getDate()}</span><span class="dots">${dots}</span></button>`;
  }
  $('#grid').innerHTML = h;
}

const kj = ids => (ids || []).map(kName).join(' a ') || 'Rodina';
function card(e, f) {
  if (e.type === 'away') {
    const range = e.end && e.end !== e.date ? ` <span class="pill">do ${parse(e.end).getDate()}. ${MG[parse(e.end).getMonth()]}</span>` : '';
    return `<button class="card away" data-ev="${esc(e.id)}"><span class="t">${esc(kj(e.kids))} ${(e.kids || []).length > 1 ? 'jsou' : 'je'} s rodinou pryč · <span class="tm">${esc(tm(e))}</span>${range}</span>${e.note ? `<span class="n">${esc(e.note)}</span>` : ''}<span class="meta">zapsal(a) ${av(e.who)}${esc(pName(e.who))}</span></button>`;
  }
  if (e.type === 'block') {
    const range = e.end && e.end !== e.date ? ` <span class="pill">do ${parse(e.end).getDate()}. ${MG[parse(e.end).getMonth()]}</span>` : '';
    const tag = isGrandma() ? 'button' : 'div';
    return `<${tag} class="card block"${isGrandma() ? ` data-ev="${esc(e.id)}"` : ''}><span class="t">Babi má svůj program · <span class="tm">${esc(tm(e))}</span>${range}</span>${e.note ? `<span class="n">${esc(e.note)}</span>` : ''}<span class="meta">zadal(a) ${av(e.who)}${esc(pName(e.who))}</span></${tag}>`;
  }
  const st = e._skip ? 'Tento týden odpadá' : ({open: 'Čeká na babi', ok: 'Domluveno, jsou spolu', no: 'Tentokrát to nevyjde'}[e.status] || 'Čeká');
  const kids = (e.kids || []).map(k => `<span class="pill">${esc(kName(k))}</span>`).join(' ');
  const id = sid(e), rp = e._sid ? ` <span class="pill rp">↻ ${esc(repText(e))}</span>` : '';
  let acts = e.status === 'open' && canWrite ? `<span class="row"><span class="btn sun sm" role="button" tabindex="0" data-set="ok" data-id="${esc(id)}">${isGrandma() ? 'Ano, těším se' : 'Babi souhlasí'}</span><span class="btn ghost sm" role="button" tabindex="0" data-set="no" data-id="${esc(id)}">${isGrandma() ? 'Tentokrát ne' : 'Nevyjde to'}</span></span>` : '';
  if (e._sid && canWrite && e.date >= today() && e.status === 'ok') acts = `<span class="row"><span class="btn ghost sm" role="button" tabindex="0" data-skip="${esc(id)}" data-d="${e.date}">Tento týden ne</span></span>`;
  if (e._skip && canWrite && e.date >= today()) acts = `<span class="row"><span class="btn ghost sm" role="button" tabindex="0" data-unskip="${esc(id)}" data-d="${e.date}">Přece jen ano</span></span>`;
  return `<div class="card need ${esc(e.status || 'open')}" data-ev="${esc(id)}" role="button" tabindex="0"><span class="t"><span class="tm">${esc(tm(e))}</span> ${kids}${rp}</span><span class="meta">${esc(st)} · navrhuje ${av(e.who)}${esc(pName(e.who))}</span>${e.note ? `<span class="n">${esc(e.note)}</span>` : ''}${f.bad.has(e.id) ? '<span class="bad">Pozor: koliduje s jiným záznamem</span>' : ''}${acts}</div>`;
}

function renderDays() {
  const t = today(); let h = '';
  $('#ltitle').textContent = sel === t ? 'Nadcházející dny' : 'Dny od ' + parse(sel).getDate() + '. ' + MG[parse(sel).getMonth()];
  for (let i = 0; i < span; i++) {
    const ds = addD(sel, i), d = parse(ds), f = info(ds);
    let body = f.aways.map(a => card(a, f)).join('') + f.blocks.map(b => card(b, f)).join('') + f.needs.map(n => card(n, f)).join('');
    if (!f.full && !f.needs.some(n => n.status !== 'no')) {
      const oth = fam.kids.filter(k => !f.awayKids.includes(k.id)).map(k => k.id);
      if (!oth.length) body += `<div class="free"><span><b>Babi má volno</b>, vnoučata mají program s rodinou</span></div>`;
      else {
        const inv = canWrite && ds >= t ? `<button class="btn ghost sm" data-add="need" data-date="${ds}">Navrhnout čas</button>${f.awayKids.length ? `<button class="btn sun sm gi" data-invite="${esc(oth.join(','))}" data-date="${ds}">Pozvat k babi</button>` : ''}` : '';
        body += `<div class="free"><span>${f.awayKids.length ? `<b>${esc(kj(oth))}</b> ${oth.length > 1 ? 'mají' : 'má'} volno` : '<b>Volno</b>'}${f.blocks.length ? ' mimo babiččin program' : ''}</span>${inv}</div>`;
      }
    }
    const hn = hol(ds), wk = d.getDay() % 6 === 0;
    if (hn) body = `<span class="tag">${esc(hn)}</span>` + body;
    h += `<div class="day${ds === sel ? ' selday' : ''}${hn ? ' hol' : wk ? ' we' : ''}"><div class="num">${d.getDate()}.<small>${ds === t ? 'dnes' : DN[d.getDay()]}</small></div><div class="items">${body}</div></div>`;
  }
  $('#days').innerHTML = h;
}

function renderSum() {
  const t = today(); let free = 0, ok = 0, open = 0, bl = 0;
  for (let i = 0; i < 7; i++) { const f = info(addD(t, i)); if (f.full) bl++; else if (f.ok) ok++; else free++; if (f.open) open++; }
  const pend = pendingFor();
  $('#sum').textContent = isGrandma() ? (pend.length ? `Ahoj babi! ${pend.length === 1 ? 'Jeden návrh čeká' : pend.length + ' návrhy čekají'} na tvou odpověď.` : 'Ahoj babi! Na nic teď nemusíš odpovídat.') : `Příštích 7 dní: ${ok} spolu · ${free} volno · ${bl} babi má program` + (open ? ` · ${open} čeká na babi` : '');
  const wb = $('#whoBtn'); wb.textContent = me ? (pName(me).trim()[0] || '?').toUpperCase() : '?'; wb.style.background = me ? pColor(me) : ''; wb.setAttribute('aria-label', me ? 'Jsem ' + pName(me) + ', nastavení' : 'Nastavení'); wb.title = me ? pName(me) : 'Nastavení';
}
function pendingFor() { return isGrandma() ? events.filter(e => e.type === 'need' && e.status === 'open' && lastDay(e) >= today() && (!e.rep || nextOcc(e))).map(e => e.rep ? {...e, _first: nextOcc(e)} : e).sort((a, b) => ((a._first || a.date) + (a.from || '')).localeCompare((b._first || b.date) + (b.from || ''))) : []; }
function renderAsk() {
  const p = pendingFor(), a = $('#ask'); a.classList.toggle('hide', !p.length); if (!p.length) return;
  a.innerHTML = `<h2>Kdy se uvidíte?</h2>` + p.map(e => `<div class="acard"><span class="big">${esc(e.rep ? DW[parse(e.date).getDay()].replace(/^./, c => c.toUpperCase()) : dLong(e.date))}</span>${e.rep ? `<span class="kd">od ${esc(dm(e._first))} do ${esc(dm(e.rep.until))}</span>` : ''}<span class="kd">${esc(e.allDay ? 'Celý den' : 'Od ' + e.from + ' do ' + e.to)} · ${esc((e.kids || []).map(kName).join(' a ') || 'vnoučata')}</span><span class="meta">Navrhuje ${av(e.who)}${esc(pName(e.who))}</span>${e.note ? `<span class="n">${esc(e.note)}</span>` : ''}${canWrite ? `<span class="row"><button class="btn sun" data-set="ok" data-id="${esc(e.id)}">Ano, těším se</button><button class="btn ghost" data-set="no" data-id="${esc(e.id)}">Tentokrát ne</button></span>` : ''}</div>`).join('');
}
function render() {
  document.body.classList.toggle('babi', isGrandma());
  $$('.pl').forEach(x => x.textContent = isGrandma() ? 'Mám svůj program' : 'Babi má program');
  expand(); renderAsk(); renderGrid(); renderDays(); renderSum(); renderNews(); renderNext();
  // „Babi má program“ zadává a upravuje jen babička; ostatní ho jen vidí
  $$('[data-add]').forEach(b => b.classList.toggle('hide', !canWrite || (b.dataset.add === 'block' && !isGrandma())));
  $('#setBtn').classList.toggle('hide', !(local || isAdmin));   // Nastavení rodiny jen pro správce
  $$('#f .opt-block').forEach(x => x.classList.toggle('hide', !isGrandma()));
  document.body.classList.toggle('nob', !isGrandma());
}

const mine = e => REMOTE ? e.updBy === myMid : e.updWho === me;
const dShort = s => { const d = parse(s); return DN[d.getDay()].toLowerCase() + ' ' + d.getDate() + '. ' + (d.getMonth() + 1) + '.'; };
const ago = t => { const m = Math.round((Date.now() - t) / 6e4); return m < 1 ? 'teď' : m < 60 ? 'před ' + m + ' min' : m < 1440 ? 'před ' + Math.round(m / 60) + ' h' : 'před ' + Math.round(m / 1440) + ' d'; };
function newsText(e) {
  const w = e.updWho ? pName(e.updWho) : 'Někdo', fem = (fam.people.find(p => p.id === e.updWho) || {}).role === 'grandma', v = x => x + (fem ? 'a' : '(a)'), when = e.type !== 'need' ? (e.end && e.end !== e.date ? dShort(e.date) + ' až ' + dShort(e.end) : dShort(e.date)) + ', ' + tm(e) : dShort(e.date) + ', ' + tm(e) + ((e.kids || []).length ? ' (' + e.kids.map(kName).join(', ') + ')' : '');
  if (e.type === 'away') return w + ' ' + v(e.act === 'new' ? 'zapsal' : 'upravil') + ': ' + kj(e.kids) + ((e.kids || []).length > 1 ? ' budou' : ' bude') + ' s rodinou pryč ' + when;
  if (e.type === 'block') return (e.act === 'new' ? w + ' ' + v('zadal') + ': babi má program ' : w + ' ' + v('upravil') + ' babiččin program: ') + when;
  if (e.act === 'skip') return w + ': ' + dShort(e.actD) + ' tentokrát ne (' + kj(e.kids) + ', ' + repText(e) + ')';
  if (e.act === 'unskip') return w + ': ' + dShort(e.actD) + ' přece jen ano (' + kj(e.kids) + ')';
  if (e.rep) { const rw = repText(e) + ', ' + tm(e) + ' (' + kj(e.kids) + ')'; if (e.act === 'confirm') return w + ' ' + v('potvrdil') + ' čas spolu ' + rw; if (e.act === 'decline') return w + ': tentokrát to nevyjde, ' + rw; if (e.act === 'new') return w + (fem ? ' zve na čas s babi ' : ' navrhuje čas s babi ') + rw; return w + ' ' + v('upravil') + ' čas s babi ' + rw; }
  if (e.act === 'confirm') return w + ' ' + v('potvrdil') + ' čas spolu ' + when;
  if (e.act === 'decline') return w + ': tentokrát to nevyjde ' + when;
  if (e.act === 'new') return w + (fem ? ' zve na čas s babi ' : ' navrhuje čas s babi ') + when;
  return w + ' ' + v('upravil') + ' čas s babi ' + when;
}
function renderNews() {
  const n = events.filter(e => e.upd && e.upd > seen && !mine(e) && !(isGrandma() && e.type === 'need' && e.status === 'open')).sort((a, b) => b.upd - a.upd).slice(0, 8);
  $('#news').classList.toggle('hide', !n.length); if (!n.length) return;
  $('#ncnt').textContent = n.length;
  $('#nlist').innerHTML = n.map(e => `<li><button data-day="${esc(e.actD || (e.rep && nextOcc(e)) || e.date)}">${e.updWho ? av(e.updWho) : ''}${esc(newsText(e))}<small>${esc(ago(e.upd))}</small></button></li>`).join('');
}
/* Babička: nejbližší domluvené chvíle spolu */
function renderNext() {
  const t = today(), tmw = addD(t, 1);
  const n = isGrandma() ? OCC.filter(e => e.type === 'need' && e.status === 'ok' && !e._skip && e.date >= t).sort((a, b) => (a.date + (a.allDay ? '' : a.from || '')).localeCompare(b.date + (b.allDay ? '' : b.from || ''))).slice(0, 3) : [];
  $('#soon').classList.toggle('hide', !n.length); if (!n.length) return;
  $('#nxlist').innerHTML = n.map(e => `<li><button data-day="${esc(e.date)}"><b>${esc(e.date === t ? 'Dnes' : e.date === tmw ? 'Zítra' : dLong(e.date).replace(/^./, c => c.toUpperCase()))}</b>${e.date === t || e.date === tmw ? ' <small>' + esc(dLong(e.date)) + '</small>' : ''}<span class="nxd">${esc(e.allDay ? 'celý den' : 'od ' + e.from + ' do ' + e.to)} · ${esc(kj(e.kids))}</span>${e.note ? `<span class="nxn">${esc(e.note)}</span>` : ''}</button></li>`).join('');
}
$('#seenBtn').onclick = () => { seen = Date.now(); lsSet('seen', seen); renderNews(); };
function note(msg) { const n = $('#note'); n.textContent = msg || ''; n.classList.toggle('hide', !msg); }
let tt; function toast(msg, undo) { $('#tmsg').textContent = msg; $('#toast').classList.remove('hide'); $('#tundo').classList.toggle('hide', !undo); clearTimeout(tt); tt = setTimeout(() => $('#toast').classList.add('hide'), undo ? 7000 : 3500); }

/* ================= ukládání ================= */
const evData = e => { const {id, ...rest} = e; return rest; };
async function saveEv(e, act) {
  if (act) e = {...e, act, upd: Date.now(), updBy: myMid || '', updWho: me || ''};
  const prev = events.slice(), i = events.findIndex(x => x.id === e.id);
  if (i < 0) events.push(e); else events[i] = e;
  if (local) { lsSet('ev', events); render(); return true; }
  render();
  try {
    const blob = await enc(key, evData(e), 'ev:' + e.id);
    await rpc('app_save_event', {p_id: e.id, p_blob: blob, p_kv: kv, p_purge: addM(lastDay(e), KEEP_MONTHS)});
    encEv[e.id] = {blob, kv}; saveCache(); return true;
  } catch (err) { events = prev; render(); fail(err); return false; }
}
async function delEv(id) {
  const prev = events.slice();
  events = events.filter(x => x.id !== id);
  if (local) { lsSet('ev', events); render(); return true; }
  render();
  try { await rpc('app_delete_event', {p_id: id}); delete encEv[id]; saveCache(); return true; }
  catch (err) { events = prev; render(); fail(err); return false; }
}
function fail(err) {
  const c = err && err.code;
  if (c === 'access_denied') { revoked(); return; }
  if (c === 'key_changed') { pwChanged(); return; }
  if (c === 'offline') toast('Nejsi připojen(a) k internetu. Zkus to prosím znovu za chvíli.');
  else if (c === 'too_many') toast('Kalendář je plný, smažte prosím staré záznamy.');
  else toast('Nepodařilo se uložit, zkus to prosím znovu.');
}

/* ================= formulář ================= */
const F = $('#f');
function syncForm() {
  const type = F.type.value; $$('.onlyn').forEach(x => x.classList.toggle('hide', type !== 'need')); $$('.onlyk').forEach(x => x.classList.toggle('hide', type === 'block')); $$('.onlyb').forEach(x => x.classList.toggle('hide', type === 'need')); $$('.onlyr').forEach(x => x.classList.toggle('hide', type !== 'need' || !F.rep.checked)); $('#klg').textContent = type === 'away' ? 'Kdo bude pryč' : 'Kdo přijde';
  $('.times').classList.toggle('hide', F.allDay.checked); F.note.placeholder = type === 'block' ? 'Např. doktor, výlet s kamarádkami' : type === 'away' ? 'Nepovinné. Kam jedete, psát nemusíte.' : 'Např. vyzvednout ze školky v 15:30, jdou spolu péct'; checkWarn();
}
function formEv() {
  const kids = $$('#kidsBox input:checked').map(i => i.value);
  const e = {id: editing ? editing.id : nid(), type: F.type.value, date: F.date.value, allDay: F.allDay.checked, from: F.allDay.checked ? '' : F.from.value, to: F.allDay.checked ? '' : F.to.value, who: F.who.value, note: F.note.value.trim().slice(0, 300), at: editing?.at || Date.now()};
  if (e.type === 'need') { e.kids = kids; e.status = F.status.value || 'open'; if (F.rep.checked) { let u = F.until.value || schoolEnd(e.date); if (u <= e.date) u = addD(e.date, 7); if (u > addM(e.date, 12)) u = addM(e.date, 12); e.rep = {until: u}; e.skip = (editing?.skip || []).filter(d => d >= e.date && d <= u); } } else { if (e.type === 'away') e.kids = kids; e.end = F.end.value && F.end.value > e.date ? F.end.value : e.date; }
  return e;
}
const schoolEnd = d => { const y = +d.slice(0, 4), m = +d.slice(5, 7); return (m >= 7 ? y + 1 : y) + '-06-30'; };
function checkWarn() {
  if (!F.date.value) { $('#warn').textContent = ''; return; }
  const e = formEv(); let w = '';
  if (!e.allDay && e.from && e.to && e.from >= e.to) w = 'Konec musí být po začátku.';
  else if (e.type !== 'block' && !e.kids.length) w = 'Vyber aspoň jedno dítě.';
  else if (e.type === 'need') { const f = info(e.date); if (f.blocks.some(b => overlap(e, b))) w = 'Pozor: babi má v tu dobu svůj program.'; else if (f.aways.some(a => overlap(e, a) && (a.kids || []).some(k => e.kids.includes(k)))) w = 'Pozor: v tu dobu je zapsaný program s rodinou.'; }
  else if (e.type === 'away') { const hit = OCC.filter(n => n.type === 'need' && n.status !== 'no' && n.date >= e.date && n.date <= e.end && overlap(n, e) && (n.kids || []).some(k => e.kids.includes(k))); if (hit.length) w = `Pozor: v tu dobu už je domluvený čas s babi (${hit.map(n => parse(n.date).getDate() + '.' + (parse(n.date).getMonth() + 1) + '.').join(', ')}).`; }
  else { const hit = OCC.filter(n => n.type === 'need' && n.status === 'ok' && n.date >= e.date && n.date <= e.end && overlap(n, e)); if (hit.length) w = `Pozor: v tu dobu už je domluvený čas s vnoučaty (${hit.map(n => parse(n.date).getDate() + '.' + (parse(n.date).getMonth() + 1) + '.').join(', ')}).`; }
  $('#warn').textContent = w; return w;
}
function openForm(type, date, ev, kidsPre) {
  if (!canWrite || ((ev ? ev.type : type) === 'block' && !isGrandma())) return;
  editing = ev || null;
  $('#whoSel').innerHTML = fam.people.map(p => `<option value="${esc(p.id)}">${esc(p.name)}</option>`).join('');
  $('#kidsBox').innerHTML = fam.kids.map(k => `<label><input type="checkbox" value="${esc(k.id)}">${esc(k.name)}</label>`).join('');
  const e = ev || {type, date: date || sel, allDay: type !== 'need', from: '08:00', to: '16:00', who: me || (fam.people.find(p => p.role === 'grandma') || {}).id, status: isGrandma() ? 'ok' : 'open', kids: kidsPre || [], note: ''};
  F.type.value = e.type; F.date.value = e.date; F.end.value = e.end || ''; F.allDay.checked = !!e.allDay; F.from.value = e.from || '08:00'; F.to.value = e.to || '16:00';
  F.who.value = e.who || me || fam.people[0]?.id || ''; F.note.value = e.note || ''; F.status.value = e.status || 'open';
  F.rep.checked = !!e.rep; F.until.value = e.rep ? e.rep.until : schoolEnd(e.date);
  $$('#kidsBox input').forEach(i => i.checked = (e.kids || []).includes(i.value) || (!ev && fam.kids.length === 1));
  $('#fh').textContent = ev ? 'Upravit záznam' : (type === 'block' ? (isGrandma() ? 'Mám svůj program' : 'Babi má program') : type === 'away' ? 'Jsme pryč s rodinou' : isGrandma() ? 'Pozvat vnoučata' : 'Navrhnout čas s babi');
  $('#delBtn').classList.toggle('hide', !ev); $('.whorow').classList.toggle('hide', !ev && !!me); F.querySelector('.seg').classList.toggle('hide', !ev && isGrandma()); syncForm(); $('#dlg').showModal();
}
F.addEventListener('input', syncForm);
F.addEventListener('submit', async ev => {
  ev.preventDefault(); const w = checkWarn(); if (w === 'Konec musí být po začátku.' || w === 'Vyber aspoň jedno dítě.') return;
  const e = formEv(), was = editing; $('#dlg').close();
  if (e.date.slice(0, 7) !== month) month = e.date.slice(0, 7);
  if (!e.rep && (e.date < sel || e.date >= addD(sel, span))) sel = e.date;
  if (await saveEv(e, was ? 'edit' : 'new')) toast(was ? 'Uloženo' : 'Přidáno do kalendáře');
});
$('#cancelBtn').onclick = () => $('#dlg').close();
$('#delBtn').onclick = async () => { const e = editing; $('#dlg').close(); lastDeleted = e; if (await delEv(e.id)) toast('Záznam smazán', true); };
$('#tundo').onclick = async () => { if (lastDeleted) { const e = lastDeleted; lastDeleted = null; if (await saveEv(e, 'edit')) toast('Vráceno'); } };

/* ================= kliknutí ================= */
document.addEventListener('click', async ev => {
  const s = ev.target.closest('[data-set]'); if (s) { ev.stopPropagation(); const e = events.find(x => x.id === s.dataset.id); if (e && await saveEv({...e, status: s.dataset.set, actD: undefined}, s.dataset.set === 'ok' ? 'confirm' : 'decline')) toast(s.dataset.set === 'ok' ? 'Domluveno! Ostatní to hned uvidí.' : 'Dobře, tentokrát ne.'); return; }
  const sk = ev.target.closest('[data-skip],[data-unskip]'); if (sk) {
    ev.stopPropagation(); const un = !!sk.dataset.unskip, e = events.find(x => x.id === (sk.dataset.skip || sk.dataset.unskip)), d = sk.dataset.d; if (!e) return;
    const skip = un ? (e.skip || []).filter(x => x !== d) : [...new Set([...(e.skip || []), d])];
    if (await saveEv({...e, skip, actD: d}, un ? 'unskip' : 'skip')) toast(un ? 'Dobře, ten den zase platí.' : 'Dobře, ' + dShort(d) + ' tentokrát odpadá. Další týdny platí.');
    return;
  }
  const iv = ev.target.closest('[data-invite]'); if (iv) { openForm('need', iv.dataset.date, null, iv.dataset.invite.split(',')); return; }
  const a = ev.target.closest('[data-add]'); if (a) { openForm(a.dataset.add, a.dataset.date); return; }
  const d = ev.target.closest('[data-day]'); if (d) { sel = d.dataset.day; month = sel.slice(0, 7); span = 14; render(); if (innerWidth < 900) $('#ltitle').scrollIntoView({behavior: 'smooth'}); return; }
  const c = ev.target.closest('[data-ev]'); if (c) { const e = events.find(x => x.id === c.dataset.ev); if (e && canWrite && (e.type !== 'block' || isGrandma())) openForm(e.type, e.date, e); }
});
document.addEventListener('keydown', ev => { if ((ev.key === 'Enter' || ev.key === ' ') && ev.target.matches('[role=button]')) { ev.preventDefault(); ev.target.click(); } });
$('#prev').onclick = () => { const d = parse(month + '-01'); d.setMonth(d.getMonth() - 1); month = ymd(d).slice(0, 7); renderGrid(); };
$('#next').onclick = () => { const d = parse(month + '-01'); d.setMonth(d.getMonth() + 1); month = ymd(d).slice(0, 7); renderGrid(); };
$('#todayBtn').onclick = () => { sel = today(); month = sel.slice(0, 7); span = 14; render(); };
$('#moreBtn').onclick = () => { span += 14; renderDays(); };

/* ================= nastavení rodiny ================= */
let draft = null, mstat = {};
function renderSet() {
  const adm = local || isAdmin;
  $$('.adm').forEach(x => x.classList.toggle('hide', !adm));
  $('#logoutBtn').classList.toggle('hide', local);
  $('#stitle').textContent = adm ? 'Rodina' : 'Já';
  if (local) $('#meBox').innerHTML = '<p class="small">Ukázkový režim: vyber, kdo jsi. Ve skutečné appce to pozná podle osobního odkazu.</p>' + `<div class="whos">${fam.people.map(p => `<button type="button" data-me="${esc(p.id)}" class="${p.id === me ? 'on' : ''}">${av(p.id, 'lg')}${esc(p.name)}</button>`).join('')}</div>`;
  else $('#meBox').innerHTML = me ? `<div class="whos"><div class="mecard">${av(me, 'lg')}<span>Jsi <b>${esc(pName(me))}</b>${isAdmin ? ' · správce' : ''}</span></div></div>` : '<p class="small">Tento odkaz zatím nikomu v rodině nepatří.</p>';
  $('#kidRows').innerHTML = draft.kids.map((k, i) => `<div class="krow"><input aria-label="Jméno dítěte" data-k="${i}" value="${esc(k.name)}" maxlength="30"><button type="button" class="x" data-xk="${i}" aria-label="Odebrat">×</button></div>`).join('');
  $('#pRows').innerHTML = draft.people.map((p, i) => {
    const st = local ? '' : p.mid ? (mstat[p.mid] === false ? 'odkaz zrušen' : 'má odkaz' + (mstat[p.mid] && mstat[p.mid] !== true ? ' · naposledy ' + ago(Date.parse(mstat[p.mid])) : '')) : 'zatím bez odkazu';
    const self = p.mid && p.mid === myMid;
    const lb = local || self ? '' : `<button type="button" class="btn sm ${p.mid ? 'ghost' : 'sun'}" data-link="${i}">${p.mid ? 'Nový odkaz' : 'Vytvořit odkaz'}</button>`;
    return `<div class="prow"><input aria-label="Jméno" data-p="${i}" value="${esc(p.name)}" maxlength="30"><select data-r="${i}" aria-label="Role"><option value="grandma"${p.role === 'grandma' ? ' selected' : ''}>Babička</option><option value="parent"${p.role !== 'grandma' ? ' selected' : ''}>Rodič</option></select><button type="button" class="x" data-xp="${i}" aria-label="Odebrat"${self ? ' disabled' : ''}>×</button><div class="sws" role="group" aria-label="Barva">${AC.map((c, ci) => `<button type="button" data-col="${ci}" data-pi="${i}" class="${pci(p, i) === ci ? 'on' : ''}" style="background:${c}" aria-label="Barva ${ci + 1}"></button>`).join('')}</div>${local ? '' : `<div class="ln"><span>${self ? 'to jsi ty' : esc(st)}</span>${lb}</div>`}</div>`;
  }).join('');
}
async function openSet() {
  draft = JSON.parse(JSON.stringify(fam)); $('#swarn').textContent = ''; renderSet(); $('#sdlg').showModal();
  if (REMOTE && isAdmin) { try { const ms = await rpc('app_members'); mstat = {}; (ms || []).forEach(m => mstat[m.id] = m.active ? (m.last_seen || true) : false); renderSet(); } catch (e) {} }
}
$('#whoBtn').onclick = openSet; $('#setBtn').onclick = openSet; $('#sClose').onclick = () => $('#sdlg').close();
$('#sdlg').addEventListener('input', e => { const t = e.target; if (t.dataset.k) draft.kids[t.dataset.k].name = t.value; if (t.dataset.p) draft.people[t.dataset.p].name = t.value; if (t.dataset.r) draft.people[t.dataset.r].role = t.value; });
$('#sdlg').addEventListener('click', async e => {
  const t = e.target.closest('button'); if (!t) return;
  if (t.dataset.me) { me = t.dataset.me; lsSet('me', me); renderSet(); render(); toast('Vítej, ' + pName(me)); setTimeout(() => $('#sdlg').close(), 350); }
  if (t.dataset.xk) { draft.kids.splice(+t.dataset.xk, 1); renderSet(); }
  if (t.dataset.col) { draft.people[+t.dataset.pi].color = +t.dataset.col; renderSet(); return; }
  if (t.dataset.xp) { const p = draft.people[+t.dataset.xp]; if (p.mid && !confirm(`Odebrat ${p.name || 'tohoto člověka'}? Jeho odkaz po uložení přestane fungovat.`)) return; draft.people.splice(+t.dataset.xp, 1); renderSet(); }
  if (t.dataset.link) makeLink(+t.dataset.link, t);
});
$('#addKid').onclick = () => { draft.kids.push({id: 'k' + nid().slice(0, 8), name: ''}); renderSet(); };
$('#addP').onclick = () => { const used = draft.people.map(pci); draft.people.push({id: 'p' + nid().slice(0, 8), name: '', role: 'parent', color: [0,2,3,4,5,6,7,1,8,9].find(c => !used.includes(c)) ?? 0}); renderSet(); $$('#pRows input[data-p]').pop()?.focus(); };
function cleanDraft() {
  draft.kids = draft.kids.filter(k => k.name.trim()).map(k => ({...k, name: k.name.trim()}));
  draft.people = draft.people.filter(p => p.name.trim()).map(p => ({...p, name: p.name.trim()}));
  if (!draft.kids.length || !draft.people.length) { $('#swarn').textContent = 'Potřeba je aspoň jedno dítě a jeden člověk.'; return false; }
  return true;
}
async function storeFamily(nf) {
  if (local) { fam = nf; lsSet('fam', fam); render(); return true; }
  const blob = await enc(key, nf, 'fam');
  await rpc('app_save_family', {p_salt: salt, p_kv: kv, p_blob: blob});
  fam = nf; encFam = {salt, kv, blob}; famDone = blob; meFromMid(); saveCache(); render(); return true;
}
$('#sSave').onclick = async () => {
  if (!cleanDraft()) return;
  const gone = fam.people.filter(p => p.mid && p.mid !== myMid && !draft.people.some(q => q.mid === p.mid));
  const btn = $('#sSave'); btn.disabled = true;
  try {
    for (const p of gone) await rpc('app_revoke', {p_member: p.mid});
    await storeFamily(draft); draft = JSON.parse(JSON.stringify(fam)); renderSet();
    toast(local ? 'Rodina uložena' : 'Rodina uložena pro všechny' + (gone.length ? ', odebraným už odkaz nefunguje' : ''));
  } catch (err) { fail(err); }
  btn.disabled = false;
};
const linkFor = tok => location.origin + location.pathname.replace(/index\.html$/, '') + '#t=' + tok;
async function makeLink(i, btn) {
  if (!cleanDraft()) return;
  const p = draft.people[i]; if (!p) return;
  if (p.mid && !confirm(`Vytvořit pro ${p.name} nový odkaz? Ten starý okamžitě přestane fungovat (třeba na ztraceném telefonu).`)) return;
  btn.disabled = true;
  try {
    const tok = b64url(rnd(32)), h = await sha256hex(tok);
    if (p.mid) await rpc('app_new_link', {p_member: p.mid, p_token_hash: h});
    else p.mid = await rpc('app_add_member', {p_token_hash: h});
    await storeFamily(draft); draft = JSON.parse(JSON.stringify(fam)); mstat[p.mid] = true; renderSet();
    showLink(p.name, linkFor(tok));
  } catch (err) { fail(err); }
  btn.disabled = false;
}
function showLink(name, url) {
  $('#lname').textContent = name;
  $('#ltext').value = `Ahoj, tady je tvůj odkaz do kalendáře BabiTime:\n${url}\nHeslo ti řeknu zvlášť.`;
  $('#lshare').classList.toggle('hide', !navigator.share);
  $('#ldlg').showModal();
}
$('#lcopy').onclick = async () => { try { await navigator.clipboard.writeText($('#ltext').value); toast('Zkopírováno, vlož to do zprávy'); } catch (e) { $('#ltext').select(); toast('Označeno, zkopíruj to ručně'); } };
$('#lshare').onclick = async () => { try { await navigator.share({text: $('#ltext').value}); } catch (e) {} };
$('#lclose').onclick = () => { $('#ltext').value = ''; $('#ldlg').close(); };
$('#logoutBtn').onclick = async () => { if (!confirm('Odhlásit tento telefon? Pro další otevření bude potřeba odkaz i heslo.')) return; await forget(); location.replace(location.pathname); };

/* změna hesla (jen správce) */
const PF = $('#pf');
$('#pwBtn').onclick = () => { PF.reset(); $('#pwarn').textContent = ''; $('#pdlg').showModal(); };
$('#pcancel').onclick = () => $('#pdlg').close();
PF.addEventListener('submit', async ev => {
  ev.preventDefault();
  const pw = PF.pw.value, w = pwCheck(pw, PF.pw2.value, PF.ack.checked); if (w) { $('#pwarn').textContent = w; return; }
  if (local) { $('#pdlg').close(); toast('V ukázkovém režimu se nic nešifruje.'); return; }
  const btn = PF.querySelector('[type=submit]'); btn.disabled = true; $('#pwarn').textContent = 'Přešifrovávám, chvilku to potrvá…';
  try {
    const list = await rpc('app_events'), nsalt = b64(rnd(16)), nkey = await deriveKey(pw, nsalt), out = [];
    for (const r of list || []) { try { const d = await dec(key, r.blob, 'ev:' + r.id); out.push({id: r.id, blob: await enc(nkey, d, 'ev:' + r.id)}); } catch (e) {} }
    const fblob = await enc(nkey, fam, 'fam');
    const nkv = await rpc('app_rekey', {p_old_kv: kv, p_salt: nsalt, p_blob: fblob, p_events: out});
    key = nkey; kv = nkv; salt = nsalt; encFam = {salt, kv, blob: fblob}; famDone = fblob; encEv = {}; out.forEach(o => encEv[o.id] = {blob: o.blob, kv});
    await keySave({key, kv}); saveCache();
    $('#pdlg').close(); toast('Heslo změněno. Ostatním ho předej jinou cestou, appka si o něj řekne.');
  } catch (err) { $('#pwarn').textContent = ''; $('#pdlg').close(); fail(err); }
  btn.disabled = false;
});
function pwCheck(pw, pw2, ack) {
  if (normPw(pw).length < 10) return 'Heslo musí mít aspoň 10 znaků. Dobře funguje i věta, třeba „Babička peče buchty 7x“.';
  if (pw !== pw2) return 'Hesla se neshodují.';
  if (!ack) return 'Potvrď prosím, že máš heslo bezpečně uložené.';
  return '';
}

/* ================= vstupní obrazovky ================= */
const G = $('#gate');
function gate(html) { G.innerHTML = `<header class="band"><div class="top"><h1>BabiTime</h1></div></header><div class="gbox">${html}</div>`; G.classList.remove('hide'); document.body.classList.add('gated'); const f = G.querySelector('input'); if (f) setTimeout(() => f.focus(), 50); }
function ungate() { G.classList.add('hide'); G.innerHTML = ''; document.body.classList.remove('gated'); }
const isIOS = /iP(hone|ad|od)/.test(navigator.userAgent) || (navigator.platform === 'MacIntel' && navigator.maxTouchPoints > 1);
const standalone = matchMedia('(display-mode: standalone)').matches || navigator.standalone;
const lock = '<p class="lock">🔒 Kalendář je zašifrovaný rodinným heslem. Bez něj ho nepřečte nikdo, ani server.</p>';

function askLink(msg) {
  gate(`<h2>Vítej!</h2>${msg ? `<p class="tip">${esc(msg)}</p>` : ''}<p>Kalendář se otevírá osobním odkazem, který ti poslal Dan. Klepni na odkaz ve zprávě, nebo ho sem vlož.</p>
  <form id="gf" class="gform"><label>Odkaz nebo kód <input name="t" autocomplete="off" autocapitalize="off" spellcheck="false" placeholder="https://…#t=…"></label>
  <div class="row">${navigator.clipboard && navigator.clipboard.readText ? '<button type="button" class="btn" id="gpaste">Vložit ze schránky</button>' : ''}<button class="btn pri" type="submit">Pokračovat</button></div><p class="warn" id="gwarn"></p></form>${lock}`);
  const go = v => { const m = String(v || '').trim().match(/(?:#|[?&])t=([A-Za-z0-9_-]{32,128})/) || String(v || '').trim().match(/^([A-Za-z0-9_-]{32,128})$/); if (!m) { $('#gwarn').textContent = 'Tohle nevypadá jako odkaz do kalendáře.'; return; } token = m[1]; lsSet('token', token); boot(); };
  $('#gf').onsubmit = e => { e.preventDefault(); go(e.target.t.value); };
  const gp = $('#gpaste'); if (gp) gp.onclick = async () => { try { const v = await navigator.clipboard.readText(); $('#gf').t.value = v; go(v); } catch (e) { $('#gwarn').textContent = 'Vložení nejde, podrž prst v políčku a dej Vložit.'; } };
}
function revoked() {
  stopPoll(); forget().then(() => askLink('Tento odkaz už neplatí. Požádej Dana o nový.'));
}
function askPassword(msg) {
  stopPoll();
  const iosTip = isIOS && !standalone ? '<p class="tip"><b>Tip pro iPhone:</b> nejdřív klepni dole na <b>Sdílet</b> → <b>Přidat na plochu</b>. Pak otevři ikonu na ploše a odkaz s heslem zadej tam. Appka na ploše si to pamatuje zvlášť.</p>' : '';
  gate(`<h2>Rodinné heslo</h2>${msg ? `<p class="tip">${esc(msg)}</p>` : ''}<p>Zadej heslo, které ti Dan řekl. Stačí jednou, tento telefon si ho zapamatuje.</p>${iosTip}
  <form id="gf" class="gform"><label>Heslo <input name="pw" type="password" autocomplete="current-password" required></label>
  <button class="btn pri" type="submit">Odemknout</button><p class="warn" id="gwarn"></p></form>${lock}`);
  $('#gf').onsubmit = async e => {
    e.preventDefault(); const b = e.target.querySelector('button'); b.disabled = true; $('#gwarn').textContent = ''; $('#gwarn').insertAdjacentHTML('afterend', '<p class="small" id="gwait">Odemykám…</p>');
    try {
      const k = await deriveKey(e.target.pw.value, encFam.salt);
      await dec(k, encFam.blob, 'fam');
      key = k; kv = encFam.kv; await keySave({key, kv}); boot();
    } catch (er) { $('#gwarn').textContent = 'Heslo nesedí. Zkus to prosím znovu (záleží na velkých a malých písmenech).'; b.disabled = false; }
    $('#gwait')?.remove();
  };
}
function askSetup() {
  gate(`<h2>Založení rodiny</h2><p>Jsi správce. Teď zvolíš rodinné heslo, kterým se celý kalendář zašifruje, a zapíšeš vnoučata. Ostatní pak pozveš v Nastavení rodiny.</p>
  <form id="gf" class="gform"><label>Tvoje jméno <input name="name" maxlength="30" required autocomplete="given-name"></label>
  <label>Vnoučata (oddělená čárkou) <input name="kids" required placeholder="Např. Tomáš, Anička"></label>
  <label>Rodinné heslo (aspoň 10 znaků) <input name="pw" type="password" autocomplete="new-password" required></label>
  <label>Heslo znovu <input name="pw2" type="password" autocomplete="new-password" required></label>
  <label class="chk"><input type="checkbox" name="ack"> Heslo mám uložené. Vím, že když ho zapomeneme, zapsané záznamy nikdo neobnoví.</label>
  <button class="btn pri" type="submit">Založit rodinu</button><p class="warn" id="gwarn"></p></form>${lock}`);
  $('#gf').onsubmit = async e => {
    e.preventDefault(); const f = e.target, w = pwCheck(f.pw.value, f.pw2.value, f.ack.checked); if (w) { $('#gwarn').textContent = w; return; }
    const kids = f.kids.value.split(',').map(s => s.trim()).filter(Boolean).slice(0, 20).map(n => ({id: 'k' + nid().slice(0, 8), name: n.slice(0, 30)}));
    if (!kids.length) { $('#gwarn').textContent = 'Zapiš aspoň jedno vnouče.'; return; }
    const b = f.querySelector('[type=submit]'); b.disabled = true; $('#gwarn').textContent = 'Zakládám…';
    try {
      salt = b64(rnd(16)); kv = 1; key = await deriveKey(f.pw.value, salt);
      const nf = {kids, people: [{id: 'p' + nid().slice(0, 8), mid: myMid, name: f.name.value.trim().slice(0, 30), role: 'parent', color: 1}]};
      await storeFamily(nf); await keySave({key, kv}); boot();
    } catch (er) { b.disabled = false; $('#gwarn').textContent = er.code === 'offline' ? 'Nejsi připojen(a) k internetu.' : 'Založení se nepovedlo (' + (er.code || er.message) + ').'; }
  };
}

/* ================= spuštění ================= */
function stopPoll() { clearInterval(pollT); pollT = null; }
function startPoll() { stopPoll(); pollT = setInterval(() => { if (document.visibilityState === 'visible') sync(); }, POLL); }
document.addEventListener('visibilitychange', () => { if (document.visibilityState === 'visible' && started) sync(true); });

async function applyFamily(f) {
  if (!f) return false;
  encFam = {salt: f.salt, kv: f.kv, blob: f.blob};
  if (!key || f.kv !== kv) return false;
  if (famDone === f.blob) return true;
  try { fam = await dec(key, f.blob, 'fam'); salt = f.salt; famDone = f.blob; meFromMid(); return true; } catch (e) { return false; }
}
async function applyEvents(list) {
  const next = {}, out = []; let changed = false;
  for (const r of list || []) {
    next[r.id] = {blob: r.blob, kv: r.kv};
    const old = events.find(x => x.id === r.id);
    if (old && encEv[r.id] && encEv[r.id].blob === r.blob) { out.push(old); continue; }
    changed = true;
    try { out.push({...await dec(key, r.blob, 'ev:' + r.id), id: r.id}); } catch (e) {}
  }
  if (Object.keys(next).length !== Object.keys(encEv).length) changed = true;
  encEv = next; events = out; return changed;
}
async function purgeOld() {
  const limit = addM(today(), -KEEP_MONTHS);
  for (const e of events.filter(e => lastDay(e) < limit)) { try { await rpc('app_delete_event', {p_id: e.id}); delete encEv[e.id]; } catch (er) { return; } }
  events = events.filter(e => lastDay(e) >= limit);
}
let syncing = false;
async function sync(withMe) {
  if (syncing || !key) return; syncing = true;
  try {
    if (withMe) { const r = await rpc('app_me'); isAdmin = r.is_admin; if (!(await applyFamily(r.family))) { syncing = false; pwChanged(); return; } }
    const changed = await applyEvents(await rpc('app_events'));
    note(''); saveCache(); if (changed || withMe) render();
  } catch (err) {
    if (err.code === 'access_denied') revoked();
    else if (err.code === 'offline') note('Jsi offline. Ukazuji poslední uložený stav.');
  }
  syncing = false;
}

async function boot() {
  if (!REMOTE) {
    local = true; events = lsGet('ev') || []; fam = lsGet('fam') || DEF; me = lsGet('me'); seen = lsGet('seen') || seen;
    note('Ukázkový režim: záznamy se ukládají jen v tomto prohlížeči. Pro rodinu je potřeba propojit databázi (config.js).');
    render(); if (!me) openSet(); return;
  }
  stopPoll(); started = false;
  const m = location.hash.match(/[#&]t=([A-Za-z0-9_-]{32,128})/);
  if (m) { if (m[1] !== lsGet('token')) { lsSet('cache', null); } lsSet('token', m[1]); history.replaceState(null, '', location.pathname + location.search); }
  token = lsGet('token');
  if (!token) { askLink(); return; }
  seen = lsGet('seen') || seen;
  const kk = await keyLoad(); if (kk && kk.key) { key = kk.key; kv = kk.kv; }
  // rychlý start z (šifrované) mezipaměti
  const c = lsGet('cache');
  if (c && key && c.fam && c.fam.kv === kv) {
    myMid = c.me; isAdmin = !!c.admin;
    try { fam = await dec(key, c.fam.blob, 'fam'); salt = c.fam.salt; encFam = c.fam; famDone = c.fam.blob; meFromMid(); encEv = {}; await applyEvents(c.events); ungate(); render(); } catch (e) {}
  }
  let r;
  try { r = await rpc('app_me'); }
  catch (err) {
    if (err.code === 'access_denied') { revoked(); return; }
    if (encFam && key && fam.people.length) { note('Jsi offline. Ukazuji poslední uložený stav.'); started = true; startPoll(); return; }
    gate(`<h2>Nejde se připojit</h2><p>Zkontroluj prosím internet a zkus to znovu.</p><button class="btn pri" id="gretry">Zkusit znovu</button>`); $('#gretry').onclick = boot; return;
  }
  myMid = r.id; isAdmin = r.is_admin;
  if (!r.family) { if (isAdmin) askSetup(); else gate('<h2>Skoro hotovo</h2><p>Dan kalendář ještě nezaložil. Zkus to prosím později.</p>'); return; }
  if (!(await applyFamily(r.family))) { const msg = nextMsg || (kk && kk.kv && kk.kv !== r.family.kv ? 'Rodinné heslo se změnilo. Zadej prosím nové.' : ''); nextMsg = ''; if (key) { await keyDrop(); key = null; } askPassword(msg); return; }
  try { await applyEvents(await rpc('app_events')); } catch (err) { if (err.code === 'access_denied') { revoked(); return; } }
  await purgeOld(); saveCache();
  ungate(); note(''); render(); started = true; startPoll();
  if (!me) note(isAdmin ? 'Tvůj odkaz zatím nepatří nikomu v rodině. Otevři Nastavení rodiny.' : 'Tvůj odkaz zatím nepatří nikomu v rodině. Napiš prosím Danovi.');
}

render();
boot();
if ('serviceWorker' in navigator && location.protocol === 'https:') navigator.serviceWorker.register('sw.js').catch(() => {});
})();
