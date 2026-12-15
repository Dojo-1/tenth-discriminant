function controls441(){
 const M=1000000n,H=500001n;
 function C(n,k){if(k<0||k>n)return 0n;let c=1n;for(let i=0;i<k;i++)c=c*BigInt(n-i)/BigInt(i+1);return c}
 let checked=0,ratios=0;
 for(let r=1;r<=32;r++)for(let s=0;s<=r;s++)for(let j=0;j<=r;j++){
  let left=0n,right=0n;for(let k=0;k<=s;k++){
   left+=C(s,k)*C(r-s,j-k)*H**BigInt(s-k)*M**BigInt(k);
   right+=C(s,k)*C(r-k,j-k)*H**BigInt(s-k)*(M-H)**BigInt(k);
   if(k<=j&&C(r-k,j-k)*BigInt(r)**BigInt(k)>C(r,j)*BigInt(j)**BigInt(k))throw Error("ratio");ratios++;
  }
  if(left!==right)throw Error("generating coefficient identity");
  if(left*BigInt(r)**BigInt(s)>C(r,j)*(H*BigInt(r)+(M-H)*BigInt(j))**BigInt(s))throw Error("coefficient bound");
  checked++;
 }
 // Short blocks and derivative block rounding: exact rational inequalities
 // after clearing positive denominators, including the j=0 case.
 let blockChecks=0,derivChecks=0;
 for(let S of [12,63,64,65,127,128,129,256,1024,39000000,39000001,39691260]){
  const lo=Math.floor(S/64);
  for(let i=11;i<75;i++){
   for(let k of lo?[0,lo-1]:[]){let r=Math.ceil(i*S/64)+k;if(64*r<i*S||64*r>=(i+1)*S||6*r<S)throw Error("row band");blockChecks++}
  }
  for(let k=0;k<64;k++){let jlo=Math.ceil(k*S/64),jhi=Math.min(S-1,Math.ceil((k+1)*S/64)-1);if(jlo>jhi)continue;
   for(let j of [jlo,jhi]){if(64*j<k*S||64*j>=(k+1)*S||64*(S-1-j)<Math.max(0,(63-k)*S-64))throw Error("derivative band");if(k>=1&&j>0){const u=BigInt(j),z=BigInt(k*S),q=64n;if(q*q*u*(u-1n)<z*(z-q))throw Error("linear correction");}derivChecks++}
  }
 }
 if(!(M>H))throw Error("negative control");
 return {coefficientCases:checked,ratioCases:ratios,blockChecks,derivativeEndpointChecks:derivChecks,negativeControl:"r=s=j=1 gives coefficient/(r)_j=1>h; a uniform h^s multiplier is invalid.",scope:"Exact finite checks of coefficient identity, ratio and directed band endpoints; not the universal Lean proof."}
}
console.log(JSON.stringify(controls441(),null,2));
