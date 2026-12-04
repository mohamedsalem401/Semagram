import assert from "node:assert/strict";
import { test } from "node:test";
import { choosePort, parseArgs, pythonCommand } from "./server.mjs";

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
