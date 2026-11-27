"use strict";

const fs = require("node:fs");
const path = require("node:path");

const lock = fs.readFileSync(path.join(__dirname, "..", "rust", "Cargo.lock"), "utf8");
const [, version] = lock.match(/name = "wasm-bindgen"\nversion = "([^"]+)"/);

module.exports = version;
