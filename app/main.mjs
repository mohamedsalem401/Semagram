// Semagram's window. It finds the local server (or starts one), then shows the walkthroughs.
//
//   npm start --prefix app                     open the window
//   npm start --prefix app -- --shot out.png   open it, save a picture of it, quit (a check)
//   npm start --prefix app -- --route walkthroughs/S1/3
//   python -m semagram window [--shot out.png] [--route ...]   the same, from Python
//
// The page is the server's own (semagram/web/), so the window and a browser show the same thing.
import { BrowserWindow, app, shell } from "electron";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { choosePort, parseArgs, probe, startServer } from "./server.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.resolve(here, "..");
const args = parseArgs(process.argv.slice(1));
let server = null;

if (!args.shot && !app.requestSingleInstanceLock()) app.quit();
// A picture should not depend on the machine's GPU; CI machines have none.
if (args.shot) app.disableHardwareAcceleration();

const boundsFile = () => path.join(app.getPath("userData"), "window.json");
function loadBounds() {
  try {
    return JSON.parse(fs.readFileSync(boundsFile(), "utf8"));
  } catch {
    return { width: 1320, height: 880 };
  }
}

async function open() {
  const { port, running } = args.port ? { port: args.port, running: true } : await choosePort((p) => probe(p, repo));
  if (!running) server = await startServer({ repo, port });
  const origin = `http://127.0.0.1:${port}`;

  const win = new BrowserWindow({
    ...loadBounds(),
    title: "Semagram",
    backgroundColor: "#161614",
    autoHideMenuBar: true,
    // On Linux a hidden window has no frame to capture (capturePage fails with UnknownVizError),
    // so --shot shows it there; under xvfb in CI the screen is virtual anyway.
    show: !args.shot || process.platform === "linux",
    webPreferences: { contextIsolation: true, sandbox: true, nodeIntegration: false },
  });

  // Links to anything but the server open in the user's browser, never inside the window.
  win.webContents.setWindowOpenHandler(({ url }) => {
    if (/^https?:\/\//.test(url)) shell.openExternal(url);
    return { action: "deny" };
  });
  win.webContents.on("will-navigate", (ev, url) => {
    if (!url.startsWith(origin)) {
      ev.preventDefault();
      if (/^https?:\/\//.test(url)) shell.openExternal(url);
    }
  });

  win.on("close", () => {
    if (args.shot || win.isMaximized() || win.isMinimized()) return;
    fs.mkdirSync(path.dirname(boundsFile()), { recursive: true });
    fs.writeFileSync(boundsFile(), JSON.stringify(win.getBounds()));
  });

  await win.loadURL(`${origin}/${args.route ? `#/${args.route}` : ""}`);

  if (args.shot) {
    win.setSize(1320, 880);
    await new Promise((r) => setTimeout(r, 2500)); // let the page fetch and draw
    const image = await win.webContents.capturePage();
    fs.writeFileSync(path.resolve(args.shot), image.toPNG());
    console.log(`saved ${path.resolve(args.shot)}`);
    app.quit();
  }
}

app.whenReady().then(open).catch((e) => {
  console.error(e.message);
  app.exit(1);
});
app.on("second-instance", () => {
  const win = BrowserWindow.getAllWindows()[0];
  if (win) {
    if (win.isMinimized()) win.restore();
    win.focus();
  }
});
app.on("window-all-closed", () => app.quit());
app.on("quit", () => server?.kill());
