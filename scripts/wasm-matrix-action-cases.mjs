// Pending actual-WASM cases: ordinary sources and unchanged genuine receipts.
export function checkMatrixActions(wasm, equal) {
  const call = (operation, limits = {}, matrix_limits = {}) => JSON.parse(wasm.cas_json(JSON.stringify({op: 'matrix_group', request: {operation, limits, matrix_limits}})));
  const source = action => ({modulus: '3', dimension: 1, action, generators: [[['2']]]});
  equal(call({op: 'capabilities'}).operations, ['action', 'order', 'check'], 'matrix action catalog');
  for (const action of ['vector', 'projective']) {
    for (const op of ['action', 'order']) {
      const expected = source(action);
      const result = call({op, source: expected});
      equal(result.status, 'certified', 'matrix producer replays before publication');
      equal(result.degree, action === 'vector' ? 2 : 1, 'canonical action degree');
      equal(result.kernel_admitted, false, 'native replay assurance scope');
      equal(result.certificate.claim.action.source, expected, 'exact matrix source retained');
      const conclusion = op === 'action' ? 'matrix_action_encoding' : action === 'vector' ? 'generated_matrix_group_order' : 'projective_image_order';
      equal(result.conclusion, conclusion, 'action and order conclusions remain separate');
      equal(result.order, op === 'order' ? action === 'vector' ? '2' : '1' : undefined, 'projective image order does not become source group order');
      const checked = call({op: 'check', certificate: result.certificate, expected});
      equal([checked.status, checked.conclusion], ['verified', conclusion], 'unchanged genuine receipt imports and replays');
      equal(BigInt(checked.native_usage.work) > 0n, true, 'import spends native replay allowance');
      const refused = call({op: 'check', certificate: result.certificate, expected}, {max_work: '0'});
      equal(refused.status, 'unknown', 'zero-work genuine import declines');
      equal(['certificate', 'order', 'conclusion'].some(key => Object.hasOwn(refused, key)), false, 'refused import has no partial verified claim');
    }
  }
  const expected = {modulus: '2', dimension: 2, action: 'vector', generators: [[['1','1'],['0','1']],[['0','1'],['1','0']]]};
  const result = call({op: 'order', source: expected});
  equal(result.status, 'certified', 'ordinary two-dimensional matrix generators');
  const images = result.certificate.claim.action.generator_images;
  const identity = Array.from({length: result.degree}, (_, i) => i);
  const queue = [identity], seen = new Set([JSON.stringify(identity)]);
  for (let index = 0; index < queue.length; index++) {
    for (const generator of images) {
      const next = queue[index].map(i => generator[i]), key = JSON.stringify(next);
      if (!seen.has(key)) { seen.add(key); queue.push(next); }
      if (queue.length > 60) throw new Error('ordinary matrix reference closure exceeded fixed bound');
    }
  }
  equal(result.order, String(seen.size), 'independent finite closure agrees with generated permutation image order');
  equal(result.degree, 3, 'three nonzero vectors over F2');
  const genuine = call({op: 'action', source: source('vector')});
  const other = {...source('vector'), generators: [[['1']]]};
  equal(call({op: 'check', certificate: genuine.certificate, expected: other}).status, 'rejected', 'genuine receipt binds explicitly expected source');
  for (const limits of [{max_work:'0'}, {max_wire_bytes:0}, {max_wire_items:0}, {max_degree:0}]) {
    const refused = call({op:'order', source:source('vector')}, limits);
    equal(refused.status, 'unknown', 'matrix request resource refusal');
    equal(['certificate','order','conclusion'].some(key => Object.hasOwn(refused,key)), false, 'resource refusal carries no partial order or encoding');
  }
  for (const matrix_limits of [{max_dimension:0}, {max_bytes:'0'}]) {
    const refused = call({op:'action', source:source('vector')}, {}, matrix_limits);
    equal(refused.status, 'unknown', 'matrix-specific admission refusal');
    equal(Object.hasOwn(refused,'certificate'), false, 'matrix refusal carries no certificate');
  }
  const positive = call({op:'action',source:source('projective')},{max_wire_bytes:12000});
  equal(positive.status, 'certified', 'fixed output profile has a positive control');
  const refused = call({op:'action',source:source('vector')},{max_wire_bytes:12000});
  equal([refused.status,refused.reason], ['unknown','group_wire_byte_budget'], 'fixed profile admits output before projection');
  equal(Object.hasOwn(refused,'certificate'), false, 'output refusal does not publish receipt');
}
