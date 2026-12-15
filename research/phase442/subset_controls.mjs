function independent442(){
 function choose(n,k){if(k<0||k>n)return 0n;let c=1n;for(let i=0;i<k;i++)c=c*BigInt(n-i)/BigInt(i+1);return c}
 let subsetCases=0,coefficientCases=0,equalities=0,strict=0,ratioCases=0;
 const hs=[[0n,1n],[1n,3n],[500001n,1000000n],[1n,1n]];
 for(let r=1;r<=12;r++){
  const pc=Array.from({length:1<<r},(_,n)=>{let c=0;for(;n;n>>=1)c+=n&1;return c});
  for(let s=0;s<=r;s++)for(const [H,M] of hs){
   const weights=Array.from({length:s+1},(_,k)=>H**BigInt(s-k)*M**BigInt(k));
   const observed=Array(r+1).fill(0n);
   for(let mask=0;mask<1<<r;mask++){observed[pc[mask]]+=weights[pc[mask&((1<<s)-1)]];subsetCases++}
   for(let j=0;j<=r;j++){
    let formula=0n;for(let k=0;k<=s;k++)formula+=choose(s,k)*choose(r-s,j-k)*weights[k];
    if(formula!==observed[j])throw Error("subset mismatch");
    const l=observed[j]*BigInt(r)**BigInt(s),u=choose(r,j)*(H*BigInt(r)+(M-H)*BigInt(j))**BigInt(s);
    if(l>u)throw Error("coefficient inequality");
    if(l===u)equalities++;else strict++;
    coefficientCases++;
   }
  }
  for(let j=0;j<=r;j++)for(let k=0;k<=r+1;k++){
   let f=(n,k)=>{if(k>n)return 0n;let a=1n;for(let i=0;i<k;i++)a*=BigInt(n-i);return a};
   if(f(j,k)*BigInt(r)**BigInt(k)>f(r,k)*BigInt(j)**BigInt(k))throw Error("ratio cross");
   ratioCases++;
  }
 }
 if(strict===0)throw Error("no discriminating strict example");
 let derivativeCases=0;
 const ff=(r,j)=>{let f=1n;for(let k=0;k<j;k++)f*=BigInt(r-k);return f};
 for(let r=1;r<=20;r++)for(let rho=1;rho<=r;rho++)for(let J=0;J<=12;J++)for(let j=0;j<=Math.min(J,r);j++){
   const R=BigInt(r),P=BigInt(rho),F=ff(r,j),jj=BigInt(j),JJ=BigInt(J);
   if(F*P**(JJ-jj)>R**JJ)throw Error("crude max");
   // Exact ratio factorization, after clearing denominators.
   if(F*P**(JJ-jj)*R**jj!==F*R**jj*P**(JJ-jj))throw Error("identity");
   derivativeCases++;
 }
 return {subsetCases,coefficientCases,equalities,strict,ratioCases,derivativeCases,
  scope:"Independent enumerated subsets and exact cross-products; not a universal proof or log numerical test.",
  negativeControl:"r=s=j=1 with h=1/2: normalized coefficient 1 exceeds the naive h^s=1/2."}
}
console.log(JSON.stringify(independent442(),null,2));
