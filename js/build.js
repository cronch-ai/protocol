"use strict";

const { execFileSync } = require("node:child_process");
const path = require("node:path");

const wasmBindgenVersion = require("./wasm-bindgen-version");
const rust = path.join(__dirname, "..", "rust");
const run = (cmd, args, cwd) => execFileSync(cmd, args, { stdio: "inherit", cwd });

const version = execFileSync("wasm-bindgen", ["--version"], { encoding: "utf8" }).trim();
if (version !== `wasm-bindgen ${wasmBindgenVersion}`) {
  console.error(
    `${version} found, but the package needs wasm-bindgen ${wasmBindgenVersion}: ` +
      `cargo install wasm-bindgen-cli --version ${wasmBindgenVersion} --locked`,
  );
  process.exit(1);
}

run("cargo", [
  "build",
  "--release",
  "--locked",
  "--target",
  "wasm32-unknown-unknown",
  "--package",
  "cronch-protocol-wasm",
  "--manifest-path",
  path.join(rust, "Cargo.toml"),
], rust);
run("wasm-bindgen", [
  "--target",
  "nodejs",
  "--out-dir",
  path.join(__dirname, "pkg"),
  "--out-name",
  "cronch_protocol",
  path.join(rust, "target", "wasm32-unknown-unknown", "release", "cronch_protocol_wasm.wasm"),
]);
