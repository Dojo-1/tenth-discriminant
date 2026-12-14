function controls433(){
 const add=([a,b],[c,d])=>[a+c,b+d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],scale=([a,b],n)=>[a*n,b*n],norm2=([a,b])=>a*a+b*b,conj=([a,b])=>[a,-b],one=[1n,0n];
 function pow(z,k){let u=one;for(;k>0;k=Math.floor(k/2)){if(k%2)u=mul(u,z);z=mul(z,z)}return u}
 function ff(n,k){if(k>n)return 0n;let a=1n;for(let i=0;i<k;i++)a*=BigInt(n-i);return a}
 function choose(n,k){return ff(n,k)/ff(k,k)}
 function jet(r,s,j,z,c){let out=[0n,0n];for(let k=0;k<=Math.min(r,s);k++){if(r-k<j)continue;let coef=choose(Math.min(r,s),k)*(-c)**BigInt(k)*ff(r-k,j);out=add(out,scale(mul(pow(z,r-k-j),pow(conj(z),s-k)),coef))}return out}
 const rho=2n,S=12,center=2n,pts=[];for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++)if(x*x+y*y<=4)pts.push([BigInt(x),BigInt(y)]);
 let checked=0,banded=0,falling=0;for(let r of [0,1,11,12,13,14,24,36,37,48,60,108,144,299])for(let s of [0,1,5,11])for(let j of [0,1,5,11])for(const z of pts){
  let n=norm2(jet(r,s,j,z,center));if(j>r){if(n!==0n)throw Error("high derivative");checked++;continue}
  let bn=1n,bd=1n;
  const i=Math.floor(16*r/S);if(i>=49&&i<400){bn=BigInt(i+16);bd=BigInt(2*(i-16));if(bn<bd)banded++;else{bn=1n;bd=1n}}
  const N=n*bd**BigInt(2*s);
  const old=ff(r,j)**2n*rho**BigInt(2*(r+s-j))*bn**BigInt(2*s);
  if(N>old)throw Error("radial band");
  if(r>=Math.ceil(7*S/6)){
   const F=ff(r,S-1)**2n*rho**BigInt(2*(r+s-(S-1)))*bn**BigInt(2*s);
   if(N>F)throw Error("falling monotone");falling++;
  }
  checked++;
 }
 let ratios=0;for(let r=1;r<=180;r++)for(let j=0;j<=Math.min(r,30);j++){
   const k=BigInt(j),R=BigInt(r);if(ff(r,j)>R**k)throw Error("ratio");ratios++;
 }
 if(!(ff(2,2)*4n<ff(2,1)*16n))throw Error("missing derivative guard");
 let countChecks=0;for(let S=1;S<=100;S++)for(let i=49;i<400;i++){const N=Math.ceil((i+1)*S/16)-Math.ceil(i*S/16);if(16*N<S-16)throw Error("band count");countChecks++}
 return {checked,banded,falling,ratios,countChecks,negativeControl:"For r=2,rho=4 the normalized factorial sequence decreases from j=1 to j=2; do not extend monotonicity past its guard.",scope:"Exact finite Gaussian integer ordinary-jet controls with even rho=2; generalized row lemma only, not a production-scale Gram computation."}
}
console.log(JSON.stringify(controls433(),null,2));
