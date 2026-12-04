// Finding or starting Semagram's server for the window. No Electron here, so `node --test` checks it.
import { spawn } from "node:child_process";
import http from "node:http";

export const FIRST_PORT = 47940;
export const LAST_PORT = 47949;

// What is on a port: "semagram" (ours, reuse it), "free", or "other" (someone else's; skip it).
export function probe(port, host = "127.0.0.1", timeoutMs = 800) {
  return new Promise((resolve) => {
    const req = http.get({ host, port, path: "/api/health", timeout: timeoutMs }, (res) => {
      let body = "";
      res.setEncoding("utf8");
      res.on("data", (c) => (body += c));
      res.on("end", () => {
        try {
          resolve(JSON.parse(body).app === "semagram" ? "semagram" : "other");
        } catch {
          resolve("other");
        }
      });
    });
    req.on("timeout", () => req.destroy(new Error("timeout")));
    req.on("error", (e) => resolve(e.code === "ECONNREFUSED" ? "free" : "other"));
  });
}

// The first port that is already Semagram's, or else the first free one.
export async function choosePort(probeFn = probe, first = FIRST_PORT, last = LAST_PORT) {
  let free = null;
  for (let port = first; port <= last; port++) {
    const what = await probeFn(port);
    if (what === "semagram") return { port, running: true };
    if (what === "free" && free === null) free = port;
  }
  if (free === null) throw new Error(`no free port between ${first} and ${last}`);
  return { port: free, running: false };
}

export function pythonCommand(env = process.env, platform = process.platform) {
  return env.SEMAGRAM_PYTHON || (platform === "win32" ? "python" : "python3");
}

// Start `python -m semagram serve` and resolve once it prints its address.
export function startServer({ repo, port, env = process.env, timeoutMs = 20000 }) {
  return new Promise((resolve, reject) => {
    const child = spawn(pythonCommand(env), ["-m", "semagram", "serve", "--port", String(port)], {
      cwd: repo,
      env: { ...env, PYTHONUNBUFFERED: "1" },
      stdio: ["ignore", "pipe", "pipe"],
      windowsHide: true,
    });
    let out = "";
    const timer = setTimeout(() => {
      child.kill();
      reject(new Error(`the server did not start within ${timeoutMs / 1000} s:\n${out}`));
    }, timeoutMs);
    const onData = (chunk) => {
      out += chunk;
      if (out.includes("Semagram viewer on http://")) {
        clearTimeout(timer);
        resolve(child);
      }
    };
    child.stdout.on("data", onData);
    child.stderr.on("data", (c) => (out += c));
    child.on("error", (e) => {
      clearTimeout(timer);
      reject(new Error(`could not run ${pythonCommand(env)}: ${e.message}. Set SEMAGRAM_PYTHON to your Python.`));
    });
    child.on("exit", (code) => {
      clearTimeout(timer);
      reject(new Error(`the server exited (code ${code}):\n${out}`));
    });
  });
}

export function parseArgs(argv) {
  const out = { shot: null, route: "", port: null };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--shot") out.shot = argv[i + 1] && !argv[i + 1].startsWith("--") ? argv[++i] : "semagram-window.png";
    else if (a === "--route") out.route = String(argv[++i] ?? "").replace(/^#?\/*/, "");
    else if (a === "--port") out.port = Number(argv[++i]);
  }
  return out;
}
