// Pending actual-WASM validation. Sources and genuine receipts remain unchanged.
export function checkIntegerNormalForms(wasm, equal) {
  const call = (operation, limits = {}) => JSON.parse(wasm.cas_json(JSON.stringify({op: 'integer_normal_forms', request: {operation, limits}})));
  const multiply = (a, b) => {
    if (a.cols !== b.rows) throw new Error('reference matrix shape mismatch');
    return {rows:a.rows, cols:b.cols, data:Array.from({length:a.rows*b.cols}, (_, index) => {
      const row=Math.floor(index/b.cols), col=index%b.cols;
      let sum=0n;
      for (let k=0;k<a.cols;k++) sum += BigInt(a.data[row*a.cols+k])*BigInt(b.data[k*b.cols+col]);
      return String(sum);
    })};
  };
  const determinant2 = matrix => BigInt(matrix.data[0])*BigInt(matrix.data[3])-BigInt(matrix.data[1])*BigInt(matrix.data[2]);
  const determinant = matrix => {
    if (matrix.rows !== matrix.cols) throw new Error('reference determinant requires square input');
    if (matrix.rows === 2) return determinant2(matrix);
    if (matrix.rows !== 3) throw new Error('reference determinant is limited to these ordinary fixtures');
    const a = matrix.data.map(value => BigInt(value));
    return a[0]*(a[4]*a[8]-a[5]*a[7])-a[1]*(a[3]*a[8]-a[5]*a[6])+a[2]*(a[3]*a[7]-a[4]*a[6]);
  };
  equal(JSON.parse(wasm.cas_json('{"op":"capabilities"}')).operations.includes('integer_normal_forms'), true, 'outer catalog advertises integer normal forms');
  const source = {rows: 2, cols: 2, data: ['4', '6', '2', '8']};
  const catalog = call({op: 'capabilities'}, {work: '18446744073709551615'});
  equal(catalog.operations, ['capabilities', 'smith_normal_form', 'hermite_normal_form', 'check'], 'integer normal-form catalog');
  equal(catalog.effective_limits.work, '18446744073709551615', 'u64 allowance remains an exact decimal string');
  for (const op of ['smith_normal_form', 'hermite_normal_form']) {
    const result = call({op, source});
    equal(result.status, 'certified', 'ordinary integer normal form publishes after replay');
    equal(result.kernel_admitted, false, 'native receipt checking is separate from kernel admission');
    equal(result.certificate.schema, 'axeyum.integer_normal_forms.v1', 'versioned integer receipt');
    equal(result.certificate.claim.source, source, 'complete original source is retained');
    const smith = op === 'smith_normal_form';
    equal(result.certificate.claim[smith ? 'diagonal' : 'hermite'], {rows: 2, cols: 2, data: smith ? ['2','0','0','10'] : ['2','8','0','10']}, 'independently specified ordinary normal form');
    const claim=result.certificate.claim;
    const product=multiply(claim.left, source);
    equal(smith ? multiply(product, claim.right) : product, claim[smith ? 'diagonal' : 'hermite'], 'independent BigInt matrix product agrees with genuine receipt');
    const leftDet=determinant2(claim.left);
    equal(leftDet === 1n || leftDet === -1n, true, 'independent exact left transform determinant is a unit');
    if (smith) {
      const rightDet=determinant2(claim.right);
      equal(rightDet === 1n || rightDet === -1n, true, 'independent exact right transform determinant is a unit');
    }
    const checked = call({op: 'check', certificate: result.certificate, expected: source});
    equal(checked.status, 'verified', 'unchanged genuine receipt imports with independent expected source');
    equal(checked.kernel_admitted, false, 'import assurance remains native');
    equal(Object.hasOwn(checked, 'certificate'), false, 'check response avoids duplicating the receipt');
    equal(BigInt(checked.usage.work) > 0n, true, 'import spends shared checking allowance');
    const other = {rows: 2, cols: 2, data: ['1','0','0','1']};
    equal(call({op: 'check', certificate: result.certificate, expected: other}).status, 'error', 'genuine receipt is bound to independent source');
    for (const limits of [{work:'0'}, {coefficients:'0'}, {storage_bytes:'0'}, {output_bytes:0}]) {
      for (const operation of [{op, source}, {op:'check', certificate:result.certificate, expected:source}]) {
        const refused = call(operation, limits);
        equal(refused.status, 'unknown', 'resource admission declines without a mathematical result');
        equal(Object.hasOwn(refused, 'certificate'), false, 'resource refusal publishes no receipt');
      }
    }
    for (const empty of [{rows:0, cols:0, data:[]}, {rows:0, cols:3, data:[]}, {rows:3, cols:0, data:[]}]) {
      const zero = call({op, source:empty});
      equal(zero.status, 'certified', 'zero-axis matrix normal form');
      equal(zero.certificate.claim.source, empty, 'zero-axis dimensions survive conversion');
      equal(call({op:'check', certificate:zero.certificate, expected:empty}).status, 'verified', 'zero-axis genuine receipt replays');
    }
  }
  const fixtures = [
    {source:{rows:3,cols:2,data:['2','4','0','6','0','0']}, diagonal:['2','0','0','6','0','0'], hermite:['2','4','0','6','0','0']},
    {source:{rows:2,cols:3,data:['2','4','6','4','8','12']}, diagonal:['2','0','0','0','0','0'], hermite:['2','4','6','0','0','0']},
    {source:{rows:2,cols:2,data:['-2','0','0','-6']}, diagonal:['2','0','0','6'], hermite:['2','0','0','6']},
  ];
  for (const fixture of fixtures) {
    for (const op of ['smith_normal_form','hermite_normal_form']) {
      const result = call({op,source:fixture.source});
      equal(result.status, 'certified', 'rectangular, rank-deficient or signed ordinary matrix produces a checked form');
      equal(result.kernel_admitted, false, 'additional fixture retains native assurance');
      const claim=result.certificate.claim, smith=op==='smith_normal_form', field=smith?'diagonal':'hermite';
      equal(claim.source, fixture.source, 'additional fixture retains complete source dimensions');
      equal(claim[field], {rows:fixture.source.rows,cols:fixture.source.cols,data:fixture[field]}, 'additional fixture has independently known canonical form');
      const product=multiply(claim.left,fixture.source);
      equal(smith?multiply(product,claim.right):product,claim[field],'independent rectangular BigInt product agrees');
      for (const transform of smith?[claim.left,claim.right]:[claim.left]) {
        const det=determinant(transform);
        equal(det===1n||det===-1n,true,'independent small determinant confirms unit transform');
      }
      const checked=call({op:'check',certificate:result.certificate,expected:fixture.source});
      equal([checked.status,checked.kernel_admitted],['verified',false],'additional unchanged genuine receipt replays');
    }
  }
  for (const limits of [{work:1}, {work:'18446744073709551616'}, {typo:1}]) {
    equal(call({op:'capabilities'}, limits).status, 'error', 'limits require strict exact fields and u64 strings');
  }
}
