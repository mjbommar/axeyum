// Pending actual WASM execution; only ordinary spaces and unchanged genuine receipts.
export function referenceBoundaries(maximal) {
  const dimensions = [];
  for (const raw of maximal) {
    const vertices = [...new Set(raw)].sort((a,b)=>a-b);
    if (vertices.length > 6) throw new Error('reference fixtures are limited to six vertices per simplex');
    for (let mask=1;mask<2**vertices.length;mask++) {
      const face=vertices.filter((_,i)=>mask & 2**i), degree=face.length-1;
      (dimensions[degree] ??= new Map()).set(JSON.stringify(face),face);
    }
  }
  const faces=Array.from({length:Math.max(dimensions.length,1)},(_,i)=>[...(dimensions[i]?.values() ?? [])].sort((a,b)=>{
    for (let k=0;k<a.length;k++) if(a[k]!==b[k]) return a[k]-b[k];
    return 0;
  }));
  const boundaries=Array.from({length:faces.length+1},(_,degree)=>{
    const rows=degree===0?[]:faces[degree-1], cols=faces[degree]??[];
    const data=Array(rows.length*cols.length).fill('0');
    const index=new Map(rows.map((face,i)=>[JSON.stringify(face),i]));
    if(degree>0) cols.forEach((face,col)=>face.forEach((_,deleted)=>{
      const row=index.get(JSON.stringify(face.filter((_,i)=>i!==deleted)));
      if(row===undefined) throw new Error('reference closure missing');
      data[row*cols.length+col]=deleted%2===0?'1':'-1';
    }));
    return {rows:rows.length,cols:cols.length,data};
  });
  return {counts:faces.map(x=>String(x.length)),boundaries};
}
export function referenceProduct(a,b) {
  if(a.cols!==b.rows) throw new Error('reference product shape mismatch');
  return {rows:a.rows,cols:b.cols,data:Array.from({length:a.rows*b.cols},(_,i)=>{
    const row=Math.floor(i/b.cols),col=i%b.cols;let sum=0n;
    for(let k=0;k<a.cols;k++) sum+=BigInt(a.data[row*a.cols+k])*BigInt(b.data[k*b.cols+col]);
    return String(sum);
  })};
}
export function referenceDeterminant(matrix) {
  if(matrix.rows!==matrix.cols || matrix.rows>16) throw new Error('reference determinant requires a small square matrix');
  const n=matrix.rows,a=Array.from({length:n},(_,i)=>matrix.data.slice(i*n,(i+1)*n).map(BigInt));
  let previous=1n,sign=1n;
  for(let k=0;k<n-1;k++) {
    const pivotRow=a.findIndex((row,i)=>i>=k && row[k]!==0n);
    if(pivotRow<0) return 0n;
    if(pivotRow!==k) { [a[k],a[pivotRow]]=[a[pivotRow],a[k]];sign=-sign; }
    const pivot=a[k][k];
    for(let i=k+1;i<n;i++) {
      for(let j=k+1;j<n;j++) {
        const numerator=a[i][j]*pivot-a[i][k]*a[k][j];
        if(numerator%previous!==0n) throw new Error('reference exact division failed');
        a[i][j]=numerator/previous;
      }
      a[i][k]=0n;
    }
    previous=pivot;
  }
  return n===0?1n:sign*a[n-1][n-1];
}
export function checkIntegralHomology(wasm,equal) {
  const call=(operation,limits={})=>JSON.parse(wasm.cas_json(JSON.stringify({op:'integral_homology',request:{operation,limits}})));
  equal(JSON.parse(wasm.cas_json('{"op":"capabilities"}')).operations.includes('integral_homology'),true,'outer discovery includes integral homology');
  const catalog=call({op:'capabilities'},{work:'18446744073709551615'});
  equal(catalog.operations,['capabilities','homology','check'],'homology discovery');
  equal(catalog.effective_limits.work,'18446744073709551615','exact u64 work limit');
  equal(catalog.ring,'Z','integral coefficients');
  const fixtures=[
    {maximal:[],betti:['0'],torsion:[[]],euler:'0'},
    {maximal:[[7]],betti:['1'],torsion:[[]],euler:'1'},
    {maximal:[[0,1]],betti:['1','0'],torsion:[[],[]],euler:'1'},
    {maximal:[[0,1],[1,2],[0,2]],betti:['1','1'],torsion:[[],[]],euler:'0'},
    {maximal:[[0,1,2]],betti:['1','0','0'],torsion:[[],[],[]],euler:'1'},
    {maximal:[[0,1,2],[0,1,3],[0,2,3],[1,2,3]],betti:['1','0','1'],torsion:[[],[],[]],euler:'2'},
    {maximal:[[0,1,2],[0,1,4],[0,2,3],[0,3,5],[0,4,5],[1,2,5],[1,3,4],[1,3,5],[2,3,4],[2,4,5]],betti:['1','0','0'],torsion:[[],['2'],[]],euler:'1'},
  ];
  for(const fixture of fixtures) {
    const source={maximal_simplices:fixture.maximal}, reference=referenceBoundaries(fixture.maximal);
    const result=call({op:'homology',source});
    equal(result.status,'certified','ordinary integral homology publishes after replay');
    equal(result.kernel_admitted,false,'native checking is separate from kernel admission');
    equal(result.report,{simplex_counts:reference.counts,betti:fixture.betti,torsion:fixture.torsion,euler_characteristic:fixture.euler},'independently known complete report');
    const receipt=result.certificate;
    equal(receipt.schema,'axeyum.integral_homology.v1','homology receipt schema');
    equal(receipt.source,source,'complete submitted source retained');
    equal(receipt.max_dimension,reference.counts.length-1,'complete source dimension');
    equal(receipt.smith.length,reference.boundaries.length,'complete boundary receipt population');
    receipt.smith.forEach((smith,degree)=>{
      equal(smith.source,reference.boundaries[degree],'independently constructed oriented boundary');
      equal(referenceProduct(referenceProduct(smith.left,smith.source),smith.right),smith.diagonal,'independent BigInt Smith identity');
      for(const transform of [smith.left,smith.right]) {
        const determinant=referenceDeterminant(transform);
        equal(determinant===1n||determinant===-1n,true,'independent unimodularity');
      }
    });
    for(let degree=0;degree+1<reference.boundaries.length;degree++) {
      equal(referenceProduct(reference.boundaries[degree],reference.boundaries[degree+1]).data.every(x=>x==='0'),true,'independent boundary composition vanishes');
    }
    const checked=call({op:'check',certificate:receipt,expected:source});
    equal([checked.status,checked.kernel_admitted],['verified',false],'unchanged genuine receipt imports');
    equal(checked.report,result.report,'import recomputes complete report');
    equal(Object.hasOwn(checked,'certificate'),false,'import avoids duplicating receipt');
    equal(BigInt(checked.usage.work)>0n,true,'checking spends shared allowance');
    const renamed={maximal_simplices:fixture.maximal.map(face=>face.map(vertex=>vertex+20))};
    if(fixture.maximal.length) equal(call({op:'check',certificate:receipt,expected:renamed}).status,'error','unchanged receipt binds labels');
    for(const limits of [{work:'0'},{coefficients:'0'},{storage_bytes:'0'},{output_bytes:0}]) {
      for(const operation of [{op:'homology',source},{op:'check',certificate:receipt,expected:source}]) {
        // The empty complex has no numeric cells and need not spend coefficient quota.
        if(!fixture.maximal.length && Object.hasOwn(limits,'coefficients')) continue;
        const refused=call(operation,limits);
        equal(refused.status,'unknown','quota refusal declines the result');
        equal(Object.hasOwn(refused,'certificate'),false,'refusal publishes no partial receipt');
      }
    }
  }
}
