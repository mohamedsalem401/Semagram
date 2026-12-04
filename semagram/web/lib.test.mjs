// node --test "semagram/web/*.test.mjs"   (no install needed)
import assert from "node:assert/strict";
import { test } from "node:test";
import { describeAnswer, inline, nextPending, openTarget, parseRoute, progress, statusOf } from "./lib.js";

const walk = {
  steps: [
    { n: 1, type: "check", choices: [] },
    { n: 2, type: "choose", choices: [{ key: "a", label: "Alpha", recommended: true }, { key: "b", label: "Beta", recommended: false }] },
    { n: 3, type: "feedback", choices: [] },
  ],
};

test("inline markdown escapes first, then formats", () => {
  assert.equal(inline("a **b** `<c>` *d*"), "a <strong>b</strong> <code>&lt;c&gt;</code> <em>d</em>");
  assert.equal(inline("<script>"), "&lt;script&gt;");
  assert.equal(inline("[x](javascript:alert(1))"), "[x](javascript:alert(1))");
  assert.match(inline("[docs](docs/lean.md)"), /<a href="docs\/lean.md"/);
});

test("code spans keep their asterisks", () => {
  assert.equal(inline("`a*b*c`"), "<code>a*b*c</code>");
});

test("progress and the next pending step", () => {
  const state = { steps: { 1: { status: "done" }, 3: { status: "skipped" } } };
  assert.equal(statusOf(state, 2), "pending");
  assert.deepEqual(
    { ...progress(walk, state) },
    { total: 3, pending: 1, done: 1, answered: 0, flagged: 0, skipped: 1, finishedSteps: 2 },
  );
  assert.equal(nextPending(walk, state, 2), 2);
  assert.equal(nextPending(walk, { steps: { 1: { status: "done" }, 2: { status: "answered" }, 3: { status: "skipped" } } }), null);
});

test("answers read back as words", () => {
  assert.equal(describeAnswer(walk.steps[1], { status: "answered", choice: "a" }), "Alpha (recommended)");
  assert.equal(describeAnswer(walk.steps[1], { status: "answered", choice: "other", other: "Gamma" }), "Other: Gamma");
  assert.equal(describeAnswer(walk.steps[0], { status: "flagged" }), "Something is off");
  assert.equal(describeAnswer(walk.steps[2], undefined), "Not answered");
});

test("routes", () => {
  assert.deepEqual(parseRoute("#/walkthroughs/S1/3"), { view: "walkthrough", id: "S1", n: 3 });
  assert.deepEqual(parseRoute("#/walkthroughs/S1/finish"), { view: "finish", id: "S1" });
  assert.deepEqual(parseRoute("#/doc/docs/vision.md"), { view: "doc", path: "docs/vision.md" });
  assert.deepEqual(parseRoute("#/notes"), { view: "notes" });
  assert.deepEqual(parseRoute("#/progress"), { view: "progress" });
  assert.deepEqual(parseRoute("#/tree/sum-of-fourth-powers"), { view: "tree", id: "sum-of-fourth-powers" });
  assert.deepEqual(parseRoute(""), { view: "home" });
});

test("open targets", () => {
  assert.deepEqual(openTarget("docs/vision.md"), { kind: "doc", path: "docs/vision.md" });
  assert.deepEqual(openTarget("https://oeis.org/"), { kind: "web", url: "https://oeis.org/" });
  assert.equal(openTarget("../secret.md").kind, "text");
});
