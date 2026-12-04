import assert from "node:assert/strict";
import { test } from "node:test";
import { choosePort, classify, parseArgs, pythonCommand, samePath } from "./server.mjs";

test("reuses only a server for its own folder", () => {
  const health = (root) => JSON.stringify({ app: "semagram", root });
  assert.equal(classify(health("C:\\Code\\Semagram"), "c:\\code\\semagram\\", "win32"), "semagram");
  assert.equal(classify(health("C:\\Temp\\scratch"), "C:\\Code\\Semagram", "win32"), "other");
  assert.equal(classify(health("/srv/Semagram"), "/srv/semagram", "linux"), "other");
  assert.equal(classify(JSON.stringify({ app: "semagram" }), "/srv/semagram", "linux"), "other");
  assert.equal(classify(JSON.stringify({ app: "else", root: "/a" }), "/a", "linux"), "other");
  assert.equal(classify("not json", "/a", "linux"), "other");
});

test("paths compare resolved", () => {
  assert.ok(samePath("/a/b/../c/", "/a/c", "linux"));
  assert.ok(!samePath("/a/c", "/a/d", "linux"));
});

test("reuses a running Semagram server before taking a free port", async () => {
  const ports = { 47940: "other", 47941: "free", 47942: "semagram" };
  assert.deepEqual(await choosePort(async (p) => ports[p] ?? "free"), { port: 47942, running: true });
});

test("takes the first free port when no Semagram server runs", async () => {
  const ports = { 47940: "other", 47941: "free" };
  assert.deepEqual(await choosePort(async (p) => ports[p] ?? "free"), { port: 47941, running: false });
});

test("gives up when every port is someone else's", async () => {
  await assert.rejects(choosePort(async () => "other"), /no free port/);
});

test("arguments", () => {
  assert.deepEqual(parseArgs(["--shot", "a.png", "--route", "#/gallery"]), { shot: "a.png", route: "gallery", port: null });
  assert.equal(parseArgs(["--route", "walkthroughs/S1/3"]).route, "walkthroughs/S1/3");
  assert.equal(parseArgs(["--shot"]).shot, "semagram-window.png");
  assert.equal(parseArgs(["--port", "47945"]).port, 47945);
});

test("python command", () => {
  assert.equal(pythonCommand({}, "win32"), "python");
  assert.equal(pythonCommand({}, "linux"), "python3");
  assert.equal(pythonCommand({ SEMAGRAM_PYTHON: "/opt/py" }, "linux"), "/opt/py");
});
