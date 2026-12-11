// Genuine native receipts only. Shared Node/browser callers provide assertions.
// Called by the shared actual-WASM runtime gate.
export function checkGroupInvariants({groupCall, groupGenerators, equal}) {
  const replay = produced => {
    const checked = groupCall({op:'check', certificate:produced.certificate});
    equal(checked.status, 'verified', 'invariant receipt replay');
    equal(checked.source_sha256, produced.source_sha256, 'invariant source digest replay');
    equal(checked.certificate_sha256, produced.certificate_sha256, 'invariant certificate digest replay');
  };
  for (const [degree, generators, order, abelian, center, derived] of [
    [0, [], '1', true, '1', '1'],
    [1, [], '1', true, '1', '1'],
    [3, groupGenerators(3), '6', false, '1', '3'],
    [4, [[1,2,3,0]], '4', true, '4', '1'],
  ]) {
    const produced = groupCall({op:'invariants', degree, generators});
    equal(produced.status, 'certified', 'complete invariant publication');
    equal(produced.claim, 'invariants', 'invariant result scope');
    equal([produced.invariants.order, produced.invariants.abelian,
      produced.invariants.center_order, produced.invariants.derived_order],
    [order, abelian, center, derived], 'finite reference group invariant tuple');
    equal(produced.certificate.claim.data.group_order.degree, degree, 'invariant action degree');
    equal(produced.certificate.claim.data.group_order.original_generators, generators, 'invariant ordered source');
    if (degree === 3) {
      equal(produced.invariants.element_order_counts,
        [{order:'1',count:1},{order:'2',count:3},{order:'3',count:2}], 'S3 exact element-order histogram');
      equal(produced.invariants.conjugacy_class_sizes, ['1','2','3'], 'S3 exact sorted class sizes');
    }
    replay(produced);
  }
  const originalGenerators = groupGenerators(3);
  const original = groupCall({op:'invariants',degree:3,generators:originalGenerators});
  for (const generators of [originalGenerators.slice().reverse(), [...originalGenerators, originalGenerators[0]]]) {
    const produced = groupCall({op:'invariants',degree:3,generators});
    equal(produced.status, 'certified', 'independently produced reordered source');
    equal(produced.invariants, original.invariants, 'same finite tuple after source change');
    equal(produced.source_sha256 === original.source_sha256, false, 'source order and multiplicity affect digest');
    replay(produced);
  }
  const cyclicSix = [[1,2,3,4,5,0]];
  const distinction = {op:'distinguish',degree:6,generators:cyclicSix,
    other_degree:3,other_generators:originalGenerators};
  const produced = groupCall(distinction);
  equal(produced.status, 'certified', 'two-source distinction publication');
  equal([produced.comparison, produced.difference], ['distinguished','abelian'], 'C6 and S3 have different abelianness');
  equal(produced.certificate.claim.data.left.group_order.degree, 6, 'left action preserved');
  equal(produced.certificate.claim.data.right.group_order.degree, 3, 'independent right action preserved');
  replay(produced);
  const swapped = groupCall({op:'distinguish',degree:3,generators:originalGenerators,
    other_degree:6,other_generators:cyclicSix});
  equal(swapped.status, 'certified', 'swapped genuine sources');
  equal(swapped.source_sha256 === produced.source_sha256, false, 'both source positions bound');
  replay(swapped);
  const agreement = groupCall({op:'distinguish',degree:3,generators:originalGenerators,
    other_degree:3,other_generators:[[2,1,0],[0,2,1]]});
  equal(agreement.status, 'certified', 'tuple agreement publication');
  equal([agreement.comparison,agreement.difference], ['invariant_agreement',null], 'agreement is limited to invariant tuple');
  equal(agreement.isomorphic, undefined, 'tuple agreement carries no isomorphism claim');
  replay(agreement);
  for (const operation of [{op:'invariants',degree:3,generators:originalGenerators}, distinction]) {
    const genuine = groupCall(operation);
    equal(genuine.status, 'certified', 'quota test genuine positive control');
    for (const limits of [{max_work:'0'},{max_images:'0'},{max_word_codes:'0'},
      {max_nodes:'0'},{max_elements:0},{max_wire_items:0},{max_wire_bytes:0}]) {
      for (const reply of [groupCall(operation,limits),
        groupCall({op:'check',certificate:genuine.certificate},limits)]) {
        equal(reply.status, 'unknown', 'shared invariant admission refusal');
        equal(reply.claim, undefined, 'quota refusal has no mathematical claim');
        equal(reply.certificate, undefined, 'quota refusal has no certificate');
      }
    }
    replay(genuine);
  }
}
