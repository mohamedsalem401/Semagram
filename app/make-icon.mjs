// Renders the site's mark (semagram/website_assets/favicon.svg) to app/icon.png, the window's icon.
// Electron takes PNG or ICO for a window icon, not SVG, so the mark is drawn once by Electron itself:
//
//   npx electron app/make-icon.mjs
//
// The dark-theme colour is used, as the window is dark.
import { BrowserWindow, app } from "electron";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const SIZE = 256;

app.whenReady().then(async () => {
  const svg = fs
    .readFileSync(path.join(here, "..", "semagram", "website_assets", "favicon.svg"), "utf8")
    .replace(/<style>[\s\S]*?<\/style>/, "<style>.ink { color: #8fb0ff; }</style>")
    .replace("<svg ", `<svg width="${SIZE}" height="${SIZE}" `);
  const win = new BrowserWindow({
    width: SIZE,
    height: SIZE,
    show: false,
    frame: false,
    transparent: true,
    useContentSize: true,
    webPreferences: { offscreen: true },
  });
  const html = `<html><body style="margin:0;background:transparent">${svg}</body></html>`;
  await win.loadURL(`data:text/html;charset=utf-8,${encodeURIComponent(html)}`);
  await new Promise((r) => setTimeout(r, 500));
  const image = await win.webContents.capturePage({ x: 0, y: 0, width: SIZE, height: SIZE });
  fs.writeFileSync(path.join(here, "icon.png"), image.resize({ width: SIZE, height: SIZE }).toPNG());
  console.log(`saved ${path.join(here, "icon.png")}`);
  app.quit();
});
