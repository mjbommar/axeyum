// Each worker owns its WASM instance. Terminating it cancels the current call.
const engine = import('./pkg/axeyum_wasm.js').then(async wasm => {
  await wasm.default();
  return wasm;
});
engine.then(wasm => self.postMessage({type: 'ready', version: wasm.version()}))
  .catch(error => self.postMessage({type: 'init-error', detail: String(error)}));
self.onmessage = async ({data}) => {
  const started = performance.now();
  let payload;
  try {
    const wasm = await engine;
    let text;
    switch (data.mode) {
      case 'verdict': text = wasm.solve_smtlib_json(data.input, data.timeout); break;
      case 'session': text = wasm.solve_smtlib_session_json(data.input, data.timeout); break;
      case 'box': text = wasm.optimize_smtlib_json(data.input, data.timeout, false); break;
      case 'lex': text = wasm.optimize_smtlib_json(data.input, data.timeout, true); break;
      case 'geometry': text = wasm.check_geometry_certificate_json(data.input, 16 * 1024 * 1024); break;
      case 'configured': text = wasm.solver_json(data.input); break;
      case 'cnf-session': text = wasm.cnf_session_json(data.input); break;
      case 'cnf': text = wasm.solve_cnf_json(data.input); break;
      case 'evidence': text = wasm.check_cnf_evidence_json(data.input); break;
      case 'ir': text = wasm.ir_json(data.input); break;
      case 'query': text = wasm.query_json(data.input); break;
      case 'cas': text = wasm.cas_json(data.input); break;
      case 'cas-limits': text = wasm.cas_json_with_limits(data.input, data.limits); break;
      case 'lean': text = wasm.check_lean_export_json(data.input, 16 * 1024 * 1024, 2000000); break;
      default: throw new Error('Unknown solve mode');
    }
    payload = JSON.parse(text);
  } catch (error) {
    payload = {status: 'error', detail: String(error)};
  }
  self.postMessage({type: 'result', id: data.id, payload, elapsed: performance.now() - started});
};
