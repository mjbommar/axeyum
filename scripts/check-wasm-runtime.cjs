/* Execute against wasm-bindgen --target nodejs output, never a host mock. */
const path = require('node:path');
if (!process.argv[2]) throw new Error('usage: node scripts/check-wasm-runtime.cjs <node-module.js>');
const wasm = require(path.resolve(process.argv[2]));
import('./wasm-runtime-cases.mjs').then(({checkRuntime}) => {
  console.log(`WASM runtime: ${checkRuntime(wasm)} checks passed`);
}).catch(error => { console.error(error); process.exitCode = 1; });
