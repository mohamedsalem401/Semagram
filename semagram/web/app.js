// The page: walkthroughs step by step, the gallery, the answers. Served by semagram/serve.py and
// shown in the window (app/) or any browser. Plain modules, no build step.
import {
  STATUS_MARK,
  STATUS_WORD,
  describeAnswer,
  esc,
  inline,
  nextPending,
  openTarget,
  parseRoute,
  progress,
  statusOf,
} from "./lib.js";

const $view = document.getElementById("view");
const $save = document.getElementById("save");

const ui = {
  index: null, // /api/index.json
  wt: null, // { walkthrough, state } of the open walkthrough
  n: 1, // the step on screen
  sel: {}, // per step: what is picked or typed but not yet confirmed
  notes: {}, // per step: { note, private }, kept until the step is answered
  doc: null, // { path, text } beside the step
  published: null, // the result of the last publish, or its refusal
};

async function api(path, opts = {}) {
  const res = await fetch(path, {
    ...opts,
    headers: opts.body ? { "Content-Type": "application/json" } : undefined,
  });
  const data = await res.json().catch(() => ({}));
  if (!res.ok) throw Object.assign(new Error(data.error || res.statusText), { status: res.status, data });
  return data;
}

// --- saving: every change is saved as a draft, a moment after the last keystroke ----------------

let saveTimer = null;
function scheduleSave() {
  $save.className = "save";
  $save.textContent = "Saving…";
  clearTimeout(saveTimer);
  saveTimer = setTimeout(saveNow, 350);
}
async function saveNow({ keepalive = false } = {}) {
  clearTimeout(saveTimer);
  saveTimer = null;
  if (!ui.wt) return;
  const { walkthrough: w, state } = ui.wt;
  try {
    const res = await api(`/api/walkthroughs/${w.id}/state`, { method: "PUT", body: JSON.stringify(state), keepalive });
    state.updated = res.state.updated;
    $save.textContent = "Saved";
  } catch (e) {
    $save.className = "save err";
    $save.textContent = `Not saved: ${e.message}`;
  }
}
window.addEventListener("beforeunload", () => {
  if (saveTimer) saveNow({ keepalive: true });
});

// --- answers ---------------------------------------------------------------------------------------

const entry = (n) => ui.wt.state.steps[String(n)];
const stepOf = (n) => ui.wt.walkthrough.steps.find((s) => s.n === n);

function setAnswer(n, answer) {
  const notes = ui.notes[n] ?? {};
  const merged = { ...answer, at: new Date().toISOString().slice(0, 19) };
  for (const k of ["note", "private"]) if (notes[k]?.trim()) merged[k] = notes[k].trim();
  ui.wt.state.steps[String(n)] = merged;
  ui.wt.state.finished = null;
  scheduleSave();
}

function clearAnswer(n) {
  delete ui.wt.state.steps[String(n)];
  delete ui.sel[n];
  ui.wt.state.finished = null;
  scheduleSave();
  render();
}

function advance(from) {
  const next = nextPending(ui.wt.walkthrough, ui.wt.state, from);
  location.hash = next ? `#/walkthroughs/${ui.wt.walkthrough.id}/${next}` : `#/walkthroughs/${ui.wt.walkthrough.id}/finish`;
}

// What the primary button does on the step on screen; null when it cannot act yet.
function primary(step) {
  const sel = ui.sel[step.n] ?? {};
  if (step.type === "check") return () => (setAnswer(step.n, { status: "done" }), advance(step.n));
  if (step.type === "choose" || step.type === "approve") {
    if (!sel.choice || (sel.choice === "other" && !sel.other?.trim())) return null;
    return () => {
      setAnswer(step.n, { status: "answered", choice: sel.choice, ...(sel.choice === "other" ? { other: sel.other } : {}) });
      advance(step.n);
    };
  }
  if (step.type === "form") {
    return () => {
      const fields = Object.fromEntries(step.fields.map((f) => [f.key, sel.fields?.[f.key] ?? f.default]));
      setAnswer(step.n, { status: "answered", fields });
      advance(step.n);
    };
  }
  if (!sel.text?.trim()) return null;
  return () => (setAnswer(step.n, { status: "answered", text: sel.text }), advance(step.n));
}

function flag(step) {
  const note = (ui.notes[step.n]?.note ?? "").trim();
  if (!note) {
    const box = document.querySelector('textarea[data-note="note"]');
    box?.focus();
    showMessage("Say what is off in the note below, then press “Something is off” again.");
    return;
  }
  setAnswer(step.n, { status: "flagged" });
  advance(step.n);
}

function skip(step) {
  setAnswer(step.n, { status: "skipped" });
  advance(step.n);
}

function showMessage(text) {
  const el = document.getElementById("message");
  if (el) {
    el.textContent = text;
    el.hidden = false;
  }
}

// --- views -----------------------------------------------------------------------------------------

function setNav(name) {
  for (const a of document.querySelectorAll("#nav a")) a.classList.toggle("on", a.dataset.nav === name);
}

function viewWalkthroughs() {
  setNav("walkthroughs");
  const list = ui.index.walkthroughs;
  $view.innerHTML = `<main class="page wlist">
    <h2>Walkthroughs</h2>
    <p class="meta">Short reviews, one step at a time. Each step leads with a recommendation; you can mark it, pick, skip, or say something else. Answers are saved as you go and published to <code>answers/</code> when you finish.</p>
    ${list.length ? "" : `<div class="card meta">No walkthroughs yet.</div>`}
    ${list
      .slice()
      .reverse()
      .map((w) => {
        const pct = w.steps ? Math.round((100 * w.answered) / w.steps) : 0;
        const where = w.problems.length
          ? `<span class="problems">format problems</span>`
          : `${w.finished ? "Published · " : ""}${w.answered ? `${w.answered} of ${w.steps} steps answered` : `${w.steps} steps · ${esc(w.time)}`}`;
        return `<a class="card" href="#/walkthroughs/${esc(w.id)}">
          <div style="flex:1"><h2>${esc(w.id)} — ${esc(w.title)}</h2><div class="meta">${where}</div></div>
          <div class="bar"><span style="width:${pct}%"></span></div></a>`;
      })
      .join("")}
  </main>`;
}

function rail(w, st) {
  const p = progress(w, st);
  return `<aside class="rail">
    <h2>${esc(w.id)} — ${esc(w.title)}</h2>
    <div class="meta">${p.finishedSteps} of ${p.total} done${w.time ? ` · ${esc(w.time)}` : ""}${st.finished ? " · published" : ""}</div>
    <ol>${w.steps
      .map((s) => {
        const status = statusOf(st, s.n);
        return `<li><a href="#/walkthroughs/${esc(w.id)}/${s.n}" class="${s.n === ui.n ? "on" : ""}" title="${STATUS_WORD[status]}">
          <span class="mark ${status}">${STATUS_MARK[status]}</span><span>${s.n}. ${esc(s.title)}</span><span class="type">${esc(s.type)}</span></a></li>`;
      })
      .join("")}</ol>
    <a class="btn ${p.pending ? "" : "primary"} finish" href="#/walkthroughs/${esc(w.id)}/finish">${st.finished ? "Review and publish again" : "Finish"}</a>
  </aside>`;
}

function fieldBlock(label, html, cls = "") {
  return html ? `<div class="field ${cls}"><div class="label">${label}</div><div>${html}</div></div>` : "";
}

function openBlock(step) {
  const t = openTarget(step.open);
  if (!t) return "";
  if (t.kind === "doc") return fieldBlock("Open", `<button class="openlink" data-action="open-doc" data-path="${esc(t.path)}">▸ <code>${esc(t.path)}</code></button> <kbd>O</kbd>`);
  if (t.kind === "web") return fieldBlock("Open", `<a class="openlink" href="${esc(t.url)}" target="_blank" rel="noopener">↗ ${esc(t.url)}</a>`);
  return fieldBlock("Open", inline(t.text));
}

function choicesBlock(step) {
  const sel = ui.sel[step.n] ?? {};
  const cards = step.choices.map(
    (c, i) => `<button class="choice ${sel.choice === c.key ? "on" : ""}" data-action="pick" data-choice="${esc(c.key)}">
      <span class="key">${i + 1}</span>
      <span class="label">${inline(c.label)}${c.recommended ? `<span class="badge">Recommended</span>` : ""}</span>
      <span class="trade">${inline(c.tradeoff)}</span></button>`,
  );
  const other = `<div class="choice ${sel.choice === "other" ? "on" : ""}" data-action="pick" data-choice="other">
      <span class="key">${step.choices.length + 1}</span><span class="label">Other</span>
      <span class="trade">Something else, in your own words.</span>
      ${sel.choice === "other" ? `<textarea rows="2" data-sel="other" placeholder="Your answer">${esc(sel.other ?? "")}</textarea>` : ""}
    </div>`;
  return `<div class="choices">${cards.join("")}${other}</div>`;
}

function inputBlock(step) {
  const sel = ui.sel[step.n] ?? {};
  if (step.type === "form") {
    return step.fields
      .map((f) => fieldBlock(esc(f.label), `<input type="text" data-field="${esc(f.key)}" value="${esc(sel.fields?.[f.key] ?? f.default)}">`))
      .join("");
  }
  if (step.type === "feedback") {
    return `<textarea rows="4" data-sel="text" placeholder="Your answer">${esc(sel.text ?? "")}</textarea>`;
  }
  return "";
}

function actionsBlock(step) {
  const can = primary(step) !== null;
  const answered = statusOf(ui.wt.state, step.n) !== "pending";
  const main = {
    check: "Looks right",
    choose: "Confirm choice",
    approve: "Confirm",
    form: "Save values",
    feedback: "Save answer",
  }[step.type];
  return `<div class="actions">
      <button class="btn primary" data-action="primary" ${can ? "" : "disabled"}>${main} <kbd>Enter</kbd></button>
      ${step.type === "check" ? `<button class="btn warn" data-action="flag">Something is off</button>` : ""}
      <button class="btn" data-action="skip">Skip <kbd>S</kbd></button>
      <span class="spacer"></span>
      ${answered ? `<button class="btn link" data-action="clear">Clear answer</button>` : ""}
      <button class="btn link" data-action="prev" ${step.n > 1 ? "" : "disabled"}>← Back</button>
      <button class="btn link" data-action="next" ${step.n < ui.wt.walkthrough.steps.length ? "" : "disabled"}>Next →</button>
    </div>
    <div class="alert warn" id="message" hidden></div>`;
}

function stageBlock(step) {
  const w = ui.wt.walkthrough;
  const status = statusOf(ui.wt.state, step.n);
  const ans = entry(step.n);
  const notes = ui.notes[step.n] ?? {};
  const hasChoices = step.choices.length > 0;
  return `<section class="stage">
    <div class="crumbs"><span>Step ${step.n} of ${w.steps.length}</span><span>·</span><span>${esc(step.type)}</span>${step.time ? `<span>·</span><span>${esc(step.time)}</span>` : ""}</div>
    <h2 class="title">${inline(step.title)}</h2>
    ${openBlock(step)}
    ${fieldBlock("Do", inline(step.do))}
    ${fieldBlock("Expect", inline(step.expect))}
    ${step.ask ? `<div class="field ask">${inline(step.ask)}</div>` : ""}
    ${fieldBlock(hasChoices ? "My recommendation" : "Why", inline(step.why), "why")}
    ${hasChoices ? choicesBlock(step) : inputBlock(step)}
    ${step.concepts.length ? `<div class="field concepts"><div class="label">Concepts</div>${step.concepts.map((c) => `<span>${esc(c)}</span>`).join("")}</div>` : ""}
    ${actionsBlock(step)}
    <div class="status-line"><span class="mark ${status}">${STATUS_MARK[status]}</span>${esc(describeAnswer(step, ans))}</div>
    <div class="notes">
      <div><label>Note <span class="meta">(published with your answer)</span></label>
        <textarea rows="2" data-note="note" placeholder="Anything to add">${esc(notes.note ?? "")}</textarea></div>
      <div><label>Private note <span class="meta">(kept in private/, never published)</span></label>
        <textarea rows="2" data-note="private" placeholder="Only for you">${esc(notes.private ?? "")}</textarea></div>
    </div>
    <div class="hint"><kbd>←</kbd> <kbd>→</kbd> move · <kbd>1</kbd>–<kbd>9</kbd> pick · <kbd>Enter</kbd> confirm · <kbd>S</kbd> skip · <kbd>O</kbd> open · <kbd>Esc</kbd> close the document</div>
  </section>`;
}

function docBlock() {
  if (!ui.doc) return "";
  return `<aside class="doc"><div class="head"><code>${esc(ui.doc.path)}</code><span class="spacer"></span>
      <a class="btn link" href="#/doc/${esc(ui.doc.path)}">Full page</a>
      <button class="btn link" data-action="close-doc">Close <kbd>Esc</kbd></button></div>
    <div class="md">${ui.doc.html}</div></aside>`;
}

function viewWalkthrough() {
  setNav("walkthroughs");
  const { walkthrough: w, state } = ui.wt;
  const step = stepOf(ui.n) ?? w.steps[0];
  ui.n = step.n;
  document.title = `${w.id} · step ${step.n} — Semagram`;
  $view.innerHTML = `<div class="runner ${ui.doc ? "with-doc" : ""}">${rail(w, state)}${stageBlock(step)}${docBlock()}</div>`;
  renderDiagrams($view);
}

function viewFinish() {
  setNav("walkthroughs");
  const { walkthrough: w, state } = ui.wt;
  ui.n = 0;
  const p = progress(w, state);
  const result = ui.published;
  document.title = `${w.id} · finish — Semagram`;
  const resultHtml = !result
    ? ""
    : result.error
      ? `<div class="alert warn"><b>Not published.</b> ${esc(result.error)}${(result.hits ?? []).map((h) => `<div>line ${h.line}: ${esc(h.kind)} (${esc(h.text)})</div>`).join("")}<div>Move it to a private note, or reword it, then publish again.</div></div>`
      : `<div class="alert ok"><b>Published.</b> Written: ${result.written.map((f) => `<code>${esc(f)}</code>`).join(", ")}. A Claude Code session reads them from there; commit them when you are ready.</div>`;
  $view.innerHTML = `<div class="runner">${rail(w, state)}<section class="stage">
    <div class="crumbs"><span>${esc(w.id)}</span><span>·</span><span>finish</span></div>
    <h2 class="title">Your answers</h2>
    <p class="meta">${p.done + p.answered} answered, ${p.flagged} flagged, ${p.skipped} skipped${p.pending ? `, <b>${p.pending} not answered</b>` : ""}.</p>
    <ol class="summary">${w.steps
      .map((s) => {
        const st = statusOf(state, s.n);
        const ans = entry(s.n);
        return `<li><a href="#/walkthroughs/${esc(w.id)}/${s.n}">${esc(s.title)}</a> — <span class="mark ${st}">${STATUS_MARK[st]}</span> ${esc(describeAnswer(s, ans))}
          ${ans?.note ? `<div class="meta">Note: ${esc(ans.note)}</div>` : ""}${ans?.private ? `<div class="meta">Private note kept in private/</div>` : ""}</li>`;
      })
      .join("")}</ol>
    ${p.pending ? `<div class="alert warn">${p.pending} step(s) have no answer yet. They are published as “not answered”; you can come back to them and publish again.</div>` : ""}
    <div class="actions"><button class="btn primary" data-action="publish">Publish answers</button>
      <a class="btn link" href="#/walkthroughs/${esc(w.id)}/${nextPending(w, state) ?? 1}">← Back to the steps</a></div>
    ${resultHtml}
  </section></div>`;
}

function viewGallery() {
  setNav("gallery");
  document.title = "Gallery — Semagram";
  const { semagrams, problems } = ui.index;
  $view.innerHTML = `<main class="page">
    ${problems.length ? `<div class="card problems"><b>Format problems</b><pre>${esc(problems.join("\n"))}</pre></div>` : ""}
    ${semagrams
      .map(
        (s) => `<div class="card" id="${esc(s.id)}">
        <h2>${esc(s.title)}</h2>
        <div class="meta"><span class="pill s-${esc(s.status)}">${esc(s.status)}</span>${esc(s.level)} · ${esc(s.fields.join(", "))}${(s.tags ?? []).map((t) => ` <span class="tag">#${esc(t)}</span>`).join("")}</div>
        <p>${esc(s.claim)}</p>
        ${s.statement ? `<div class="statement"><div class="label">In Lean, as proved</div><code>${esc(s.statement)}</code></div>` : ""}
        ${s.checks.length ? `<div class="meta">Tied to the claim by: ${s.checks.map((n) => `<code>${esc(n)}</code>`).join(", ")}</div>` : ""}
        <pre class="mermaid">${esc(s.mermaid)}</pre>
        ${s.steps.length ? `<ol>${s.steps.map((t) => `<li>${esc(t)}</li>`).join("")}</ol>` : ""}
        ${s.lean.length ? `<div class="meta">Lean: ${s.lean.map((n) => `<code>${esc(n)}</code>`).join(", ")}</div>` : ""}
        <details><summary>The .sgm text (what an LLM reads)</summary><pre>${esc(s.text)}</pre></details>
      </div>`,
      )
      .join("")}
  </main>`;
  renderDiagrams($view);
}

function viewAnswers() {
  setNav("answers");
  document.title = "Answers — Semagram";
  const list = ui.index.answers;
  $view.innerHTML = `<main class="page">${
    list.length
      ? list
          .slice()
          .reverse()
          .map((d) => `<div class="card md">${markdown(d.text)}</div>`)
          .join("")
      : `<div class="card meta">No answers yet. Finish a walkthrough and they appear here.</div>`
  }</main>`;
}

async function viewDoc(path) {
  setNav("");
  document.title = `${path} — Semagram`;
  try {
    const d = await api(`/api/doc?path=${encodeURIComponent(path)}`);
    $view.innerHTML = `<main class="page"><div class="meta"><code>${esc(path)}</code></div><div class="card md">${docHtml(path, d.text)}</div></main>`;
    renderDiagrams($view);
  } catch (e) {
    $view.innerHTML = `<main class="page"><div class="card problems">${esc(path)}: ${esc(e.message)}</div></main>`;
  }
}

// --- documents and diagrams ------------------------------------------------------------------------

function markdown(text) {
  return window.marked ? window.marked.parse(text) : `<pre>${esc(text)}</pre>`;
}

function docHtml(path, text) {
  if (!path.endsWith(".md")) return `<pre>${esc(text)}</pre>`;
  const html = markdown(text);
  // ```mermaid blocks become diagrams
  return html.replace(/<pre><code class="language-mermaid">([\s\S]*?)<\/code><\/pre>/g, '<pre class="mermaid">$1</pre>');
}

async function openDoc(path) {
  try {
    const d = await api(`/api/doc?path=${encodeURIComponent(path)}`);
    ui.doc = { path, html: docHtml(path, d.text) };
  } catch (e) {
    ui.doc = { path, html: `<div class="problems">${esc(e.message)}</div>` };
  }
  render();
}

let mermaidLoad = null;
async function renderDiagrams(root) {
  const nodes = root.querySelectorAll("pre.mermaid");
  if (!nodes.length) return;
  try {
    mermaidLoad ??= import("https://cdn.jsdelivr.net/npm/mermaid@11/dist/mermaid.esm.min.mjs").then(({ default: m }) => {
      m.initialize({ startOnLoad: false, theme: matchMedia("(prefers-color-scheme: dark)").matches ? "dark" : "neutral", securityLevel: "strict" });
      return m;
    });
    const mermaid = await mermaidLoad;
    await mermaid.run({ nodes: [...nodes] });
  } catch {
    // Offline: the diagram's text stays as it is, which is still readable.
  }
}

// --- events ----------------------------------------------------------------------------------------

$view.addEventListener("click", (ev) => {
  const link = ev.target.closest(".md a[href]");
  if (link && ui.doc && link.closest(".doc")) {
    const href = link.getAttribute("href");
    if (/^[\w./-]+\.(md|sgm|lean)$/.test(href)) {
      ev.preventDefault();
      const base = ui.doc.path.split("/").slice(0, -1);
      for (const part of href.split("/")) part === ".." ? base.pop() : part !== "." && base.push(part);
      openDoc(base.join("/"));
      return;
    }
  }
  const el = ev.target.closest("[data-action]");
  if (!el || el.disabled) return;
  const step = ui.wt && stepOf(ui.n);
  const action = el.dataset.action;
  if (action === "pick") {
    if (ev.target.tagName === "TEXTAREA") return;
    ui.sel[step.n] = { ...(ui.sel[step.n] ?? {}), choice: el.dataset.choice };
    render().then(() => document.querySelector('textarea[data-sel="other"]')?.focus());
  } else if (action === "primary") primary(step)?.();
  else if (action === "flag") flag(step);
  else if (action === "skip") skip(step);
  else if (action === "clear") clearAnswer(step.n);
  else if (action === "prev") location.hash = `#/walkthroughs/${ui.wt.walkthrough.id}/${step.n - 1}`;
  else if (action === "next") location.hash = `#/walkthroughs/${ui.wt.walkthrough.id}/${step.n + 1}`;
  else if (action === "open-doc") openDoc(el.dataset.path);
  else if (action === "close-doc") {
    ui.doc = null;
    render();
  } else if (action === "publish") publish();
  else if (action === "park-note") parkNote();
});

$view.addEventListener("input", (ev) => {
  const t = ev.target;
  if (!ui.wt) return;
  const n = ui.n;
  if (t.dataset.note) {
    ui.notes[n] = { ...(ui.notes[n] ?? {}), [t.dataset.note]: t.value };
    const e = entry(n);
    if (e) {
      if (t.value.trim()) e[t.dataset.note] = t.value.trim();
      else delete e[t.dataset.note];
      scheduleSave();
    }
  } else if (t.dataset.sel) {
    ui.sel[n] = { ...(ui.sel[n] ?? {}), [t.dataset.sel]: t.value };
  } else if (t.dataset.field) {
    const sel = (ui.sel[n] ??= {});
    sel.fields = { ...(sel.fields ?? {}), [t.dataset.field]: t.value };
  }
  const btn = document.querySelector('[data-action="primary"]');
  if (btn) btn.disabled = primary(stepOf(n)) === null;
});

document.addEventListener("keydown", (ev) => {
  if (!ui.wt || !ui.n) return;
  const typing = ["TEXTAREA", "INPUT"].includes(document.activeElement?.tagName);
  const step = stepOf(ui.n);
  if (ev.key === "Escape") {
    if (typing) document.activeElement.blur();
    else if (ui.doc) {
      ui.doc = null;
      render();
    }
    return;
  }
  if (typing) {
    if (ev.key === "Enter" && (ev.ctrlKey || ev.metaKey)) primary(step)?.();
    return;
  }
  if (ev.key === "ArrowRight" && step.n < ui.wt.walkthrough.steps.length) location.hash = `#/walkthroughs/${ui.wt.walkthrough.id}/${step.n + 1}`;
  else if (ev.key === "ArrowLeft" && step.n > 1) location.hash = `#/walkthroughs/${ui.wt.walkthrough.id}/${step.n - 1}`;
  else if (ev.key === "Enter") primary(step)?.();
  else if (ev.key.toLowerCase() === "s") skip(step);
  else if (ev.key.toLowerCase() === "o") {
    const t = openTarget(step.open);
    if (t?.kind === "doc") openDoc(t.path);
  } else if (/^[1-9]$/.test(ev.key) && step.choices.length) {
    const i = Number(ev.key) - 1;
    const key = i < step.choices.length ? step.choices[i].key : i === step.choices.length ? "other" : null;
    if (key) {
      ui.sel[step.n] = { ...(ui.sel[step.n] ?? {}), choice: key };
      render().then(() => key === "other" && document.querySelector('textarea[data-sel="other"]')?.focus());
    }
  } else return;
  ev.preventDefault();
});

async function publish() {
  if (saveTimer) await saveNow();
  const { walkthrough: w, state } = ui.wt;
  try {
    const res = await api(`/api/walkthroughs/${w.id}/finish`, { method: "POST", body: JSON.stringify(state) });
    ui.wt.state = res.state;
    ui.published = { written: res.written };
    ui.index = await api("/api/index.json");
  } catch (e) {
    ui.published = { error: e.message, hits: e.data?.hits };
  }
  render();
}

// --- routing ---------------------------------------------------------------------------------------

async function loadWalkthrough(id) {
  if (ui.wt?.walkthrough.id === id) return true;
  if (saveTimer) await saveNow(); // the open walkthrough's last change, before another replaces it
  try {
    const data = await api(`/api/walkthroughs/${encodeURIComponent(id)}`);
    ui.wt = data;
    ui.sel = {};
    ui.notes = {};
    ui.published = null;
    for (const [n, a] of Object.entries(data.state.steps)) {
      ui.notes[n] = { note: a.note ?? "", private: a.private ?? "" };
      if (a.choice || a.text || a.fields) ui.sel[n] = { choice: a.choice, other: a.other, text: a.text, fields: a.fields };
    }
    return true;
  } catch (e) {
    $view.innerHTML = `<main class="page"><div class="card problems"><b>${esc(id)}</b>: ${esc(e.message)}${(e.data?.problems ?? []).map((p) => `<div><code>${esc(p)}</code></div>`).join("")}</div></main>`;
    return false;
  }
}

// Notes: park an idea at any time. The box is a draft, saved as you type; nobody acts on it until
// it is parked into notes/, published with the next commit, and read by the loop.
let noteTimer = null;
let notePending = null; // text typed but not yet sent
let noteSaving = Promise.resolve(); // the save in flight, if any; it never rejects
let parking = false;

const putNoteDraft = (text, opts = {}) =>
  api("/api/notes/draft", { method: "PUT", body: JSON.stringify({ text }), ...opts });

function saveNoteDraft(text) {
  clearTimeout(noteTimer);
  notePending = text;
  $save.className = "save";
  $save.textContent = "Saving…";
  noteTimer = setTimeout(() => {
    noteTimer = null;
    notePending = null;
    noteSaving = putNoteDraft(text).then(
      () => {
        $save.textContent = "Saved";
      },
      (e) => {
        $save.className = "save err";
        $save.textContent = `Not saved: ${e.message}`;
      },
    );
  }, 500);
}
window.addEventListener("beforeunload", () => {
  if (notePending !== null) putNoteDraft(notePending, { keepalive: true });
});

// A note's links are relative to notes/; on this page they open in the document view.
const noteLinks = (html) =>
  html.replace(
    /href="(\.\.\/)?(?:\.\/)?([\w./-]+\.(?:md|sgm|lean|json|toml))"/g,
    (_, up, p) => `href="#/doc/${up ? p : `notes/${p}`}"`,
  );

function noteCard(n) {
  return `<div class="card note">
    <div class="meta">${esc(n.date)} · <a href="#/doc/${esc(n.file)}">${esc(n.file)}</a></div>
    <h3>${esc(n.title)}</h3>
    ${n.excerpt ? `<p>${noteLinks(inline(n.excerpt))}</p>` : ""}
    ${
      n.outcome
        ? `<div class="statement"><div class="label">What came of it</div>${noteLinks(inline(n.outcome))}</div>`
        : `<div class="meta">Waiting for the loop to read it.</div>`
    }
  </div>`;
}

async function viewNotes(flash = "") {
  setNav("notes");
  document.title = "Notes — Semagram";
  const d = await api("/api/notes");
  $view.innerHTML = `<main class="page">
    <h1>Notes</h1>
    <p class="meta">Park a note whenever one comes: an idea, a direction, a problem worth a look. The box is saved as you type and nobody acts on it. <b>Park it</b> publishes it to <code>notes/</code> with the next commit, and the loop reads it, acts where it should, and writes what came of it under the note.</p>
    <textarea id="note-pad" class="notepad" rows="9" placeholder="A note for the loop…">${esc(d.draft)}</textarea>
    <div class="actions"><button class="btn primary" data-action="park-note">Park it <kbd>Ctrl+Enter</kbd></button></div>
    ${flash}
    <h2>Parked</h2>
    ${d.notes.length ? d.notes.map(noteCard).join("") : `<div class="card meta">No notes yet.</div>`}
  </main>`;
  const pad = document.getElementById("note-pad");
  pad.addEventListener("input", () => saveNoteDraft(pad.value));
  pad.addEventListener("keydown", (ev) => {
    if (ev.key === "Enter" && (ev.ctrlKey || ev.metaKey)) {
      ev.preventDefault();
      parkNote();
    }
  });
}

async function parkNote() {
  const pad = document.getElementById("note-pad");
  const btn = document.querySelector('[data-action="park-note"]');
  const text = pad?.value ?? "";
  if (!text.trim() || parking) return; // one park at a time: a double click or a held key sends one
  parking = true;
  clearTimeout(noteTimer);
  noteTimer = null;
  notePending = null;
  pad.readOnly = true;
  btn.disabled = true;
  await noteSaving; // a save already sent must land before the park clears the draft
  try {
    const res = await api("/api/notes", { method: "POST", body: JSON.stringify({ text }) });
    $save.className = "save";
    $save.textContent = "Parked";
    await viewNotes(`<div class="card meta">Parked as <code>${esc(res.file)}</code>. It is published with the next commit.</div>`);
  } catch (e) {
    pad.readOnly = false;
    btn.disabled = false;
    saveNoteDraft(text); // the text stays a draft, so nothing typed is lost
    const hits = e.data?.hits?.map((h) => `${h.kind}: ${h.text}`).join("; ");
    const msg = hits ? `Not parked: it looks private (${hits}). Move that part to a private note.` : `Not parked: ${e.message}`;
    document.querySelector(".park-error")?.remove();
    document.querySelector(".actions").insertAdjacentHTML("afterend", `<div class="card problems park-error">${esc(msg)}</div>`);
  } finally {
    parking = false;
  }
}

// Progress: what Semagram is and where it stands. Every section is read from the repository's own
// files by semagram/progress.py; nothing here is typed by hand.
const docLink = (file, text = file) => `<a href="#/doc/${esc(file)}">${esc(text)}</a>`;

// Each method once per tag it carries: the same argument can be logical and combinatorial at once.
function methodsByTag(methods) {
  if (!methods.length) return "";
  const tags = [...new Set(methods.flatMap((m) => m.tags))].sort();
  const line = (m) =>
    `<li><a href="#/gallery">${esc(m.title)}</a> <span class="meta">${esc(m.fields.join(", "))}</span> — ${esc(m.claim)}</li>`;
  return `<h3>Methods, ${methods.length}, by tag</h3>${tags
    .map((t) => `<h4 class="tag">#${esc(t)}</h4><ul>${methods.filter((m) => m.tags.includes(t)).map(line).join("")}</ul>`)
    .join("")}`;
}

function tile(value, label) {
  return `<div class="tile"><div class="num">${esc(String(value))}</div><div class="meta">${esc(label)}</div></div>`;
}

async function viewProgress() {
  setNav("progress");
  document.title = "Progress — Semagram";
  const p = await api("/api/progress");
  const c = p.counts;
  const dirs = p.directions.directions ?? [];
  const hyps = p.hypotheses.hypotheses ?? [];
  const byDir = Object.fromEntries(dirs.map((d) => [d.id, d.title]));
  $view.innerHTML = `<main class="page progress">
    <h1>Progress</h1>
    <p>${inline(p.about)}</p>
    ${p.plan_problems.length ? `<div class="card problems"><b>Problems in the plan files</b><pre>${esc(p.plan_problems.join("\n"))}</pre></div>` : ""}
    <div class="tiles">
      ${tile(`${c.proved} of ${c.semagrams}`, "semagrams proved in Lean")}
      ${tile(c.theorems, "theorems in the library")}
      ${tile(c.checks, "checks tying Lean to the words")}
      ${tile(c.cycles, "swarm cycles")}
      ${tile(`${c.answered} of ${c.walkthroughs}`, "walkthroughs answered")}
      ${tile(`${c.notes_acted_on} of ${c.notes}`, "notes acted on")}
    </div>

    <h2>News</h2>
    <p class="meta">Highest tier first, then newest. Platinum or above: an open problem solved here first. ${docLink("NEWS.md")}</p>
    ${p.news.items.length ? `<ul class="news">${p.news.items
      .map(
        (n) => `<li><span class="pill n-${esc(n.tier)}" title="${esc(p.news.tiers[n.tier] ?? "")}">${esc(n.tier)}</span>${docLink(n.link, n.title)} <span class="meta">${esc(n.date)}</span><div class="meta">${inline(n.why)}</div></li>`,
      )
      .join("")}</ul>` : `<p class="meta">No news yet.</p>`}

    <h2>Directions</h2>
    <p class="meta">${esc(p.directions.about ?? "")} ${esc(p.directions.decided ?? "")} ${docLink("loop/directions.json")}</p>
    <table class="grid">
      <thead><tr><th>Weight</th><th>Direction</th><th>Why</th><th>Milestones</th></tr></thead>
      <tbody>${dirs
        .map(
          (d) => `<tr><td class="w"><div class="wbar"><span style="width:${Number(d.weight) || 0}%"></span></div>${esc(String(d.weight))}%</td>
          <td><b>${esc(d.title)}</b></td><td>${inline(d.why)}</td><td>${esc((d.milestones ?? []).join(", "))}</td></tr>`,
        )
        .join("")}</tbody>
    </table>

    <h2>Hypotheses</h2>
    <p class="meta">${esc(p.hypotheses.about ?? "")} ${docLink("loop/hypotheses.json")}</p>
    ${hyps
      .map(
        (h) => `<div class="card hyp">
        <div class="meta"><b>${esc(h.id)}</b> <span class="pill h-${esc(h.status)}">${esc(h.status)}</span>${esc(byDir[h.direction] ?? h.direction)}${h.approved ? ` · approved ${esc(h.approved)}` : ""}</div>
        <p>${inline(h.claim)}</p>
        <div class="meta"><b>Test:</b> ${inline(h.test)}</div>
        ${h.evidence ? `<div class="statement"><div class="label">Evidence</div>${noteLinks(inline(h.evidence))}</div>` : ""}
      </div>`,
      )
      .join("")}

    <h2>Tools and methods</h2>
    ${methodsByTag(p.methods)}
    <p class="meta">Semagrams by tag: ${Object.entries(p.tags)
      .map(([t, n]) => `#${esc(t)} ${n}`)
      .join(" · ")}</p>
    <h3>The Lean library</h3>
    ${p.lean
      .map(
        (f) => `<details class="card"><summary><b>${esc(f.title)}</b> <span class="meta">${docLink(f.file)} · ${f.decls.length} declarations</span></summary>
        <ul class="decls">${f.decls.map((d) => `<li><code>${esc(d.name)}</code> <span class="meta">${esc(d.kind)}</span>${d.doc ? ` — ${inline(d.doc)}` : ""}</li>`).join("")}</ul>
      </details>`,
      )
      .join("")}
    <p class="meta">Fields, by semagrams: ${Object.entries(p.fields)
      .map(([f, n]) => `${esc(f)} ${n}`)
      .join(" · ")}</p>

    <h2>Research digested</h2>
    ${p.research.length ? `<ul>${p.research.map((r) => `<li>${docLink(r.file, r.title)} <span class="meta">${esc(r.kind)}</span><div class="meta">${inline(r.summary)}</div></li>`).join("")}</ul>` : `<p class="meta">Nothing yet.</p>`}

    <h2>Proof trees</h2>
    ${p.trees.length ? `<ul>${p.trees.map((t) => `<li><a href="#/tree/${esc(t.id)}">${esc(t.title)}</a> <span class="pill t-${esc(t.status)}">${esc(t.status)}</span>${t.met.length ? `<span class="meta">ready to combine: ${esc(t.met.join(", "))}</span>` : ""}<div class="meta">${esc(t.claim)}</div></li>`).join("")}</ul>` : `<p class="meta">No proof trees yet.</p>`}

    <h2>Problems</h2>
    ${p.problems.length ? `<ul>${p.problems.map((x) => `<li>${docLink(x.file, x.title)} <span class="pill s-${esc(x.status)}">${esc(x.status)}</span><div class="meta">${esc(x.claim)}</div></li>`).join("")}</ul>` : `<p class="meta">No open problems yet.</p>`}
  </main>`;
}

// A proof tree: subgoals grown back from the goal, facts grown forward from what we know.
async function viewTree(id) {
  setNav("progress");
  let t;
  try {
    t = await api(`/api/trees/${encodeURIComponent(id)}`);
  } catch (e) {
    $view.innerHTML = `<main class="page"><div class="card problems">${esc(id)}: ${esc(e.message)}</div></main>`;
    return;
  }
  document.title = `${t.title} — Semagram`;
  const side = { goal: "goal", back: "from the goal", fwd: "from what we know" };
  $view.innerHTML = `<main class="page">
    <div class="meta"><a href="#/progress">Progress</a> · ${docLink(t.file)}</div>
    <h1>${esc(t.title)} <span class="pill t-${esc(t.status)}">${esc(t.status)}</span></h1>
    <p>${esc(t.claim)}</p>
    ${t.goal ? `<div class="statement"><div class="label">The goal, in Lean${t.lean ? `, proved by <code>${esc(t.lean)}</code>` : ""}</div><code>${esc(t.goal)}</code></div>` : ""}
    ${t.met.length ? `<div class="card meta">Ready to combine (every premise known): ${esc(t.met.join(", "))}</div>` : ""}
    <pre class="mermaid">${esc(t.mermaid)}</pre>
    <table class="grid"><thead><tr><th>Node</th><th>Side</th><th>Says</th><th>Gives</th><th>Status</th></tr></thead><tbody>
    ${t.nodes
      .filter((n) => n.side !== "goal")
      .map(
        (n) => `<tr><td><code>${esc(n.id)}</code></td><td>${esc(side[n.side])}</td>
        <td>${esc(n.says)}${n.lean ? `<div class="meta">Lean: <code>${esc(n.lean)}</code></div>` : ""}${n.tactic ? `<div class="meta">Tactic: <code>${esc(n.tactic)}</code></div>` : ""}${n.tried ? `<div class="meta">Tried: ${esc(n.tried)}</div>` : ""}${n.evidence ? `<div class="meta">Evidence: ${esc(n.evidence)}</div>` : ""}${n.alt ? `<div class="meta">An alternative to <code>${esc(n.alt)}</code></div>` : ""}${n.doubt ? `<div class="meta">Doubt: ${esc(n.doubt)}</div>` : ""}${n.refuted ? `<div class="meta">Refuted: ${esc(n.refuted)}</div>` : ""}${n.from ? `<div class="meta">From: ${esc(n.from)}</div>` : ""}</td>
        <td>${esc(n.gives.join(", "))}</td><td><span class="pill s-${esc(n.status)}">${esc(n.status)}</span></td></tr>`,
      )
      .join("")}
    </tbody></table>
    ${t.source ? `<p class="meta">Source: ${esc(t.source)}</p>` : ""}
  </main>`;
  renderDiagrams($view);
}

async function render() {
  const route = parseRoute(location.hash);
  if (route.view === "home") {
    const open = ui.index.walkthroughs.find((w) => !w.finished && !w.problems.length);
    location.replace(open ? `#/walkthroughs/${open.id}` : "#/walkthroughs");
    return;
  }
  if (route.view === "walkthrough" || route.view === "finish") {
    if (!(await loadWalkthrough(route.id))) return;
    if (route.view === "finish") return viewFinish();
    if (route.n === null) {
      const n = nextPending(ui.wt.walkthrough, ui.wt.state) ?? 1;
      location.replace(`#/walkthroughs/${route.id}/${n}`);
      return;
    }
    ui.n = route.n;
    return viewWalkthrough();
  }
  ui.n = 0;
  if (route.view === "walkthroughs") return viewWalkthroughs();
  if (route.view === "gallery") return viewGallery();
  if (route.view === "answers") return viewAnswers();
  if (route.view === "doc") return viewDoc(route.path);
  if (route.view === "notes") return viewNotes();
  if (route.view === "progress") return viewProgress();
  if (route.view === "tree") return viewTree(route.id);
}

window.addEventListener("hashchange", render);
ui.index = await api("/api/index.json");
render();
