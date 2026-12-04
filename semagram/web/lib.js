// Pure helpers for the page: no DOM, no network, so `node --test` can check them (lib.test.mjs).

export const esc = (s) =>
  String(s ?? "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[c]);

// The small part of Markdown that walkthrough fields use: `code`, **bold**, *italic*, [text](url).
// Everything is escaped first; only http(s) and relative links survive.
export function inline(md) {
  const codes = [];
  let s = esc(md).replace(/`([^`]+)`/g, (_, c) => {
    codes.push(c);
    return `\u0000${codes.length - 1}\u0000`;
  });
  s = s
    .replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>")
    .replace(/(^|[^*])\*([^*\s][^*]*)\*/g, "$1<em>$2</em>")
    .replace(/\[([^\]]+)\]\(([^)\s]+)\)/g, (whole, text, url) =>
      /^(https?:\/\/|[\w./#-]+$)/.test(url) ? `<a href="${url}" data-link="${url}">${text}</a>` : whole,
    );
  return s.replace(/\u0000(\d+)\u0000/g, (_, i) => `<code>${codes[Number(i)]}</code>`);
}

export const STATUS_MARK = { pending: "○", done: "✓", answered: "✓", flagged: "⚑", skipped: "↷" };
export const STATUS_WORD = {
  pending: "Not answered",
  done: "Looks right",
  answered: "Answered",
  flagged: "Something is off",
  skipped: "Skipped",
};

export const statusOf = (state, n) => state?.steps?.[String(n)]?.status ?? "pending";

export function progress(walk, state) {
  const counts = { total: walk.steps.length, pending: 0, done: 0, answered: 0, flagged: 0, skipped: 0 };
  for (const s of walk.steps) counts[statusOf(state, s.n)] += 1;
  counts.finishedSteps = counts.total - counts.pending;
  return counts;
}

// The next step still pending after `from`, wrapping round; null when every step has an answer.
export function nextPending(walk, state, from = 0) {
  const ns = walk.steps.map((s) => s.n);
  const after = ns.filter((n) => n > from).concat(ns.filter((n) => n <= from));
  return after.find((n) => statusOf(state, n) === "pending") ?? null;
}

export function describeAnswer(step, ans) {
  if (!ans) return "Not answered";
  if (ans.status === "skipped") return "Skipped";
  if (step.type === "check") return ans.status === "done" ? "Looks right" : "Something is off";
  if (ans.choice === "other") return `Other: ${ans.other ?? ""}`;
  if (ans.choice) {
    const c = step.choices.find((x) => x.key === ans.choice);
    return c ? `${c.label}${c.recommended ? " (recommended)" : ""}` : ans.choice;
  }
  if (step.type === "form") return Object.entries(ans.fields ?? {}).map(([k, v]) => `${k}: ${v}`).join(", ");
  return ans.text ?? "";
}

// "#/walkthroughs/S1/3" -> { view: "walkthrough", id: "S1", n: 3 }
export function parseRoute(hash) {
  const parts = String(hash || "").replace(/^#\/?/, "").split("/").filter(Boolean).map(decodeURIComponent);
  if (parts[0] === "walkthroughs" && parts[1]) {
    if (parts[2] === "finish") return { view: "finish", id: parts[1] };
    return { view: "walkthrough", id: parts[1], n: parts[2] ? Number(parts[2]) : null };
  }
  if (parts[0] === "doc" && parts.length > 1) return { view: "doc", path: parts.slice(1).join("/") };
  if (parts[0] === "tree" && parts[1]) return { view: "tree", id: parts[1] };
  if (["gallery", "walkthroughs", "answers", "notes", "progress"].includes(parts[0])) return { view: parts[0] };
  return { view: "home" };
}

export const minutes = (t) => Number(String(t ?? "").match(/(\d+)\s*m/)?.[1] ?? 0);

// Is a step's `Open:` a project file the page can show, or a web address?
export function openTarget(open) {
  const v = String(open ?? "").trim();
  if (!v) return null;
  if (/^https?:\/\//.test(v)) return { kind: "web", url: v };
  if (/^[\w./-]+\.(md|sgm|lean|json|toml)$/.test(v) && !v.includes("..")) return { kind: "doc", path: v };
  return { kind: "text", text: v };
}
