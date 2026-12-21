import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { wasmBindgenVersion } from "./wasm-bindgen-version.ts";

const here = import.meta.dirname;
const rust = path.join(here, "..", "rust");
const run = (cmd: string, args: string[], cwd: string) => execFileSync(cmd, args, { stdio: "inherit", cwd });

const version = execFileSync("wasm-bindgen", ["--version"], { encoding: "utf8" }).trim();
if (version !== `wasm-bindgen ${wasmBindgenVersion}`) {
  console.error(
    `${version} found, but the package needs wasm-bindgen ${wasmBindgenVersion}: ` +
      `cargo install wasm-bindgen-cli --version ${wasmBindgenVersion} --locked`,
  );
  process.exit(1);
}

const { target_directory: target }: { target_directory: string } = JSON.parse(
  execFileSync("cargo", ["metadata", "--format-version", "1", "--no-deps"], {
    cwd: rust,
    encoding: "utf8",
  }),
);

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
  "web",
  "--out-dir",
  path.join(here, "pkg"),
  "--out-name",
  "cronch_protocol",
  path.join(target, "wasm32-unknown-unknown", "release", "cronch_protocol_wasm.wasm"),
], here);

// The Lean releases' languages and built-in summaries (lean4.ts), from the exports of their built-ins
// that vectors/lean4.json's `languages` lists: translated once here, so the package ships the
// result and not the exports.
const cronch = await import(path.join(here, "pkg", "cronch_protocol.js"));
cronch.initSync({ module: fs.readFileSync(path.join(here, "pkg", "cronch_protocol_bg.wasm")) });
const lean4 = path.join(here, "..", "vectors", "lean4");
const exports = fs
  .readdirSync(lean4)
  .filter((f) => /^builtins.*\.ndjson$/.test(f))
  .map((f) => fs.readFileSync(path.join(lean4, f), "utf8"));
const languages: Record<string, string> = JSON.parse(
  fs.readFileSync(path.join(here, "..", "vectors", "lean4.json"), "utf8"),
).languages;
const releases = Object.keys(languages).map((release) => {
  const text = exports.find((e) => JSON.parse(e.slice(0, e.indexOf("\n"))).meta.lean.version === release);
  if (text === undefined) throw new Error(`no export of Lean ${release}'s built-ins in vectors/lean4`);
  const { meta } = JSON.parse(text.slice(0, text.indexOf("\n")));
  const t = cronch.lean4Translate(text, {});
  const language = t.objects.find((o: unknown) => cronch.contentHash(o) === t.language);
  return {
    release,
    commit: meta.lean.githash,
    language: Buffer.from(cronch.encodeObject(language)).toString("hex"),
    summary: t.refs,
  };
});
fs.writeFileSync(path.join(here, "lean4-releases.json"), JSON.stringify(releases));
run(process.execPath, [path.join(here, "node_modules", "typescript", "bin", "tsc"), "-p", "tsconfig.lean4.json"], here);

// The reference node and the conformance suite (../node), compiled to JavaScript so the package
// can ship them as `cronch-protocol/node`, `cronch-protocol/conformance` and the bin
// `cronch-conformance`: Node.js won't strip TypeScript's types from a file in node_modules.
run(process.execPath, [path.join(here, "node_modules", "typescript", "bin", "tsc"), "-p", "tsconfig.node.json"], here);

// The suite sends messages.json's invalid envelopes, so the package carries that one vector file.
fs.mkdirSync(path.join(here, "pkg", "vectors"), { recursive: true });
fs.copyFileSync(
  path.join(here, "..", "vectors", "messages.json"),
  path.join(here, "pkg", "vectors", "messages.json"),
);
