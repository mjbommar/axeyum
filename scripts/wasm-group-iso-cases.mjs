// Genuine receipts from ordinary finite groups; shared Node/Chromium assertions.
export function checkGroupIsomorphism({groupCall, groupGenerators, equal}) {
  const replay = produced => {
    const checked = groupCall({op:'check',certificate:produced.certificate});
    equal(checked.status,'verified','new group receipt imported replay');
    equal(checked.source_sha256,produced.source_sha256,'new group source replay');
    equal(checked.certificate_sha256,produced.certificate_sha256,'new group complete receipt replay');
  };
  const absent = result => {
    equal(result.claim,undefined,'unknown has no mathematical claim');
    equal(result.certificate,undefined,'unknown has no certificate');
  };
  const iso = {op:'isomorphism',degree:3,generators:groupGenerators(3),other_degree:4,
    other_generators:groupGenerators(3).map(images=>[...images,3])};
  for (const operation of [iso,
    {op:'isomorphism',degree:0,generators:[],other_degree:1,other_generators:[]}]) {
    const produced=groupCall(operation);
    equal(produced.status,'certified','positive isomorphism published');
    equal(produced.result,'isomorphic','positive map result');
    const data=produced.certificate.claim.data;
    equal([data.left.degree,data.right.degree],[operation.degree,operation.other_degree],'independent source action degrees');
    equal(data.generator_images.length,data.left.strong_generators.length,'complete ordered generator images');
    equal(data.image_order.claimed_order,data.right.claimed_order,'full image order');
    replay(produced);
  }
  const first=groupCall(iso);
  const swapped=groupCall({op:'isomorphism',degree:iso.other_degree,generators:iso.other_generators,
    other_degree:iso.degree,other_generators:iso.generators});
  equal(swapped.status,'certified','swapped ordinary source maps');
  equal(swapped.source_sha256===first.source_sha256,false,'both ordered sources bound');
  replay(swapped);
  const invariant=groupCall({op:'isomorphism',degree:6,generators:[[1,2,3,4,5,0]],
    other_degree:3,other_generators:groupGenerators(3)});
  equal(invariant.status,'certified','invariant negative published');
  equal([invariant.result,invariant.reason],['not_isomorphic','invariant_difference'],'negative reason retains scope');
  equal(invariant.certificate.claim.data.difference,'abelian','complete distinction field');
  replay(invariant);
  // Same ordinary source family independently checked in native tests.
  const extension = parameters => {
    const action=[[parameters[0],parameters[1]],[parameters[2],parameters[3]]];
    const translation=[parameters[4],parameters[5]];
    return [
      Array.from({length:32},(_,encoded)=>((encoded%4+1)%4)+4*Math.floor((encoded%16)/4)+16*Math.floor(encoded/16)),
      Array.from({length:32},(_,encoded)=>encoded%4+4*((Math.floor((encoded%16)/4)+1)%4)+16*Math.floor(encoded/16)),
      Array.from({length:32},(_,encoded)=>{
        const first=encoded%4,second=Math.floor((encoded%16)/4),parity=Math.floor(encoded/16);
        return (action[0][0]*first+action[0][1]*second+(parity===1?translation[0]:0))%4+
          4*((action[1][0]*first+action[1][1]*second+(parity===1?translation[1]:0))%4)+16*(1-parity);
      }),
    ];
  };
  const exhausted=groupCall({op:'isomorphism',degree:32,generators:extension([1,0,0,3,1,0]),
    other_degree:32,other_generators:extension([1,0,2,1,0,1])});
  equal(exhausted.status,'certified','genuine completed search publishes');
  equal([exhausted.result,exhausted.reason],['not_isomorphic','exhausted_search'],'agreement requires complete search evidence');
  equal(exhausted.certificate.claim.kind,'non_isomorphism_search','complete negative receipt kind');
  replay(exhausted);
  const refused=groupCall({op:'check',certificate:exhausted.certificate},{max_elements:0});
  equal(refused.status,'unknown','negative search replay needs admitted enumeration');absent(refused);
  const unknown=groupCall({op:'isomorphism',degree:8,generators:groupGenerators(8),
    other_degree:8,other_generators:groupGenerators(8)});
  equal([unknown.status,unknown.reason,unknown.left_order],['unknown','native_isomorphism_ceiling','40320'],'native ceiling is unknown');
  absent(unknown);
  const presentation=max_cosets=>({op:'presentation',degree:3,generators:groupGenerators(3),max_cosets});
  const completed=groupCall(presentation(64)),declined=groupCall(presentation(1));
  equal(completed.status,'certified','completed presentation published');
  equal([completed.enumeration,completed.presented_order],['completed','6'],'completed presentation order scope');
  equal(declined.status,'certified','checked-relations decline published');
  equal([declined.enumeration,declined.bound],['declined',1],'algorithmic bound decline retained');
  equal(declined.presented_order,undefined,'decline supplies no presented order');
  replay(completed);replay(declined);
  const differentBound=groupCall(presentation(65));
  equal(differentBound.status,'certified','independent larger requested bound');
  equal(differentBound.source_sha256===completed.source_sha256,false,'requested coset bound affects statement');
  replay(differentBound);
  for (const operation of [iso,presentation(64),presentation(1)]) {
    const genuine=groupCall(operation);equal(genuine.status,'certified','quota positive control');
    for (const limits of [{max_work:'0'},{max_images:'0'},{max_word_codes:'0'},
      {max_nodes:'0'},{max_wire_items:0},{max_wire_bytes:0}]) {
      for (const result of [groupCall(operation,limits),groupCall({op:'check',certificate:genuine.certificate},limits)]) {
        equal(result.status,'unknown','shared operation/import refusal');absent(result);
      }
    }
    replay(genuine);
  }
  // Captured from validated actual release WASM76ac62f9; not source-derived guesses.
  for (const reference of [{"operation":{"op":"order","degree":3,"generators":[[1,2,0],[1,0,2]]},"source_sha256":"e46897b9f596f4947c6d89548cb2cda34fe9cab8ef3cadda9895e59a2bf5daa3","certificate_sha256":"a11d9de90329ba24f6ef0f05a5a12ceacc5649351243cbcb85dd9bb1463073e9"},{"operation":{"op":"invariants","degree":3,"generators":[[1,2,0],[1,0,2]]},"source_sha256":"816df882386ead443d3dc06194c03f73eed9625086a4efbdc09462e31badc11f","certificate_sha256":"aefa2d7106eec8991c79ca3c706eb9cdacd087f215ae1e0442b37132ea13da23"},{"operation":{"op":"distinguish","degree":3,"generators":[[1,2,0],[1,0,2]],"other_degree":4,"other_generators":[[1,2,0,3],[1,0,2,3]]},"source_sha256":"569339cfa63d1b9a02fbbd9a5eae000130917266d371e3ce6d7a726dee0c7fc5","certificate_sha256":"4279fc34b2d110abdec479a0334944b774b513987e188a5d8c35ab2538806c7d"}]) {
    const produced=groupCall(reference.operation);
    equal(produced.status,'certified','prior route compatibility positive control');
    equal(produced.source_sha256,reference.source_sha256,'prior statement encoding unchanged');
    equal(produced.certificate_sha256,reference.certificate_sha256,'prior receipt encoding unchanged');
    replay(produced);
  }
}
