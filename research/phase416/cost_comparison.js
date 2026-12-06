"use strict";
function costComparison416(seed0=41520261206n){
 const check=(v,m)=>{if(!v)throw Error(m)};
 const mod=(a,b)=>((a%b)+b)%b;
 function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a}
 function factors(n){let out=[];for(let p=2;p*p<=n;p++){let k=0;while(n%p===0){n/=p;k++}if(k)out.push([p,k])}if(n>1)out.push([n,1]);return out}
 const sf=n=>factors(n).every(([p,k])=>k===1);
 const fund=d=>d%4===3&&sf(d)||d%4===0&&[1,2].includes(d/4%4)&&sf(d/4);
 function chi(D,p){if(p===2)return D%2===0?0:[1,7].includes(mod(D,8))?1:-1;let a=mod(D,p);if(!a)return 0;let b=1,e=(p-1)/2;while(e){if(e%2)b=b*a%p;a=a*a%p;e=Math.floor(e/2)}return b===1?1:-1}
 function forms(d){let F=[];for(let a=1;3*a*a<=d;a++)for(let b=-a;b<=a;b++){let c=(b*b+d)/(4*a);if(Number.isInteger(c)&&a<=c&&gcd(gcd(a,b),c)===1&&!((Math.abs(b)===a||a===c)&&b<0))F.push({a,b,c})}return F}
 function coeff(d,F,N){
  let A=Array(N+1).fill(0),B=Array(N+1).fill(0);
  for(const {a,b,c} of F){
   let Y=Math.floor(Math.sqrt(4*a*N/d));while((Y+1)**2*d<=4*a*N)Y++;while(Y*Y*d>4*a*N)Y--;
   let X=Math.ceil((Math.sqrt(4*a*N)+Math.abs(b)*Y)/(2*a));
   for(let y=-Y;y<=Y;y++)for(let x=-X;x<=X;x++){
    let n=a*x*x+b*x*y+c*y*y;if(n<=0||n>N)continue;A[n]++;if(gcd(x,y)===1)B[n]++;
   }
  }
  check(A.every(v=>v%2===0)&&B.every(v=>v%2===0),"unit orbit");
  return {A:A.map(v=>v/2),B:B.map(v=>v/2)}
 }
 const N=256,counts={fields:0,forms:0,allCoefficients:0,primitiveCoefficients:0,squareMobius:0,squareReconstruction:0,oneClassFields:0,primeWindowCoefficients:0,primeWindowPrimitiveNorms:0,strictBoundary:0,nonprimitiveNegative:0};
 for(let d=5;d<=1000;d++)if(fund(d)){
  let F=forms(d),{A,B}=coeff(d,F,N);counts.fields++;counts.forms+=F.length;
  for(let n=1;n<=N;n++){
   const f=factors(n);let a=1,b=1;
   for(let[p,k]of f){let v=chi(-d,p);a*=v===1?k+1:v===0?1:k%2===0?1:0;b*=v===1?2:v===0&&k===1?1:0;}
   check(A[n]===a,"ideal Euler coefficient");counts.allCoefficients++;
   check(B[n]===b,"primitive local Euler coefficient");counts.primitiveCoefficients++;
   let inv=0,rec=0;for(let k=1;k*k<=n;k++)if(n%(k*k)===0){let fk=factors(k),mu=fk.every(([,e])=>e===1)?(-1)**fk.length:0;inv+=mu*A[n/(k*k)];rec+=B[n/(k*k)]}
   check(inv===B[n],"square Mobius");counts.squareMobius++;check(rec===A[n],"square reconstruction");counts.squareReconstruction++;
  }
  if(F.length===1){
   counts.oneClassFields++;
   let m=Math.ceil(d/4),L=m*m, C=coeff(d,F,L);
   for(let n=2;n<L;n++){if(C.B[n]){check(factors(n).length===1&&factors(n)[0][1]===1,"primitive prime window");check(n>=m,"first primitive gap");counts.primeWindowPrimitiveNorms+=C.B[n]}counts.primeWindowCoefficients++}
   if(d%2===1&&m>1){let a=m-1;check(a*a+a+m===m*m&&gcd(a,1)===1&&C.B[L]>0,"strict square boundary");counts.strictBoundary++}
   if(L>4){check(C.A[4]>0&&C.B[4]===0,"rational multiple must be removed");counts.nonprimitiveNegative++}
  }
 }
 // Large-d conditional witness comparison. Samples are CRT-constructed,
 // screened with several strong probable-prime bases; no primality claim.
 const bgcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const primes=Array.from({length:200},(_,i)=>i+2).filter(n=>factors(n).length===1&&factors(n)[0][1]===1);
 let seed=seed0;
 const rand=n=>{seed=(6364136223846793005n*seed+1442695040888963407n)&((1n<<64n)-1n);return seed%n};
 let modMult=0;
 function pow(a,e,n){let out=1n;a%=n;while(e){if(e&1n){out=out*a%n;modMult++}e>>=1n;if(e){a=a*a%n;modMult++}}return out}
 function mr(n,a){if(n<2n)return false;if(n===2n)return true;if(n%2n===0n)return false;a%=n;if(a===0n)return true;let d=n-1n,s=0;while(d%2n===0n){d/=2n;s++}let x=pow(a,d,n);if(x===1n||x===n-1n)return true;for(let i=1;i<s;i++){x=x*x%n;modMult++;if(x===n-1n)return true}return false}
 function residueOK(d,p){let r=Number(d%BigInt(p));return r!==0&&chi(-r,p)===-1}
 function crtResidues(ps){let x=3n,M=8n;for(const p of ps){if(p===2)continue;let r=BigInt(Array.from({length:p},(_,i)=>i).filter(i=>i&&chi(-i,p)===-1)[Number(rand(BigInt((p-1)/2)))]);let P=BigInt(p),k=0n;while((x+M*k)%P!==r)k++;x+=M*k;M*=P;}return[x,M]}
 function isqrt(x){if(x<2n)return x;let r=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let q=(r+x/r)/2n;if(q>=r)return r;r=q}}
 function testNorm(d,a,b){let m=(d+1n)/4n,n=a*a+a*b+m*b*b;check(bgcd(a,b)===1n&&n>1n&&n<m*m,"actual primitive window");return{n,reject:!mr(n,2n)}}
 let large=[],attempts=0,seen=new Set(),extraWitnesses=[];
 const cap=10000,composite=new Uint8Array(cap+1),ext=[];
 for(let p=2;p<=cap;p++)if(!composite[p]){ext.push(p);for(let n=p*p;n<=cap;n+=p)composite[n]=1}
 const masks=new Map();let prepSquares=0;
 function mask(p){if(!masks.has(p)){let a=new Uint8Array(p);for(let k=0;k<=(p-1)/2;k++){a[(k*k)%p]=1;prepSquares++}masks.set(p,a)}return masks.get(p)}
 function fastReject(d,p){let r=Number(d%BigInt(p));return mask(p)[(p-r)%p]===1}

 for(const [bits,prefixMax] of [[34,13],[44,29],[60,41]]){
  const lo=1n<<BigInt(bits),hi=lo*2n,ps=primes.filter(p=>p<=prefixMax),next=primes.filter(p=>p>prefixMax).slice(0,8);
  const c={bits,prefixMax,fields:0,attempts:0,baselineReject:0,boundaryReject:0,movingReject:0,boundaryOnly:0,movingOnly:0,bothNormMiss:0,baselineProbes:0,boundaryProbes:0,movingProbes:0,boundaryMult:0,movingMult:0,matchedReject:0,matchedProbes:0,matchedBudget:0,matchedOnly:0,normOnly:0,maxMatchedPrime:0,maxMatchedProbes:0,example:null};
  while(c.fields<256&&c.attempts<50000){c.attempts++;attempts++;let[x,M]=crtResidues(ps);let k0=(lo-x+M-1n)/M,k1=(hi-1n-x)/M;if(k1<k0)continue;let d=x+M*(k0+rand(k1-k0+1n));check(d>=lo&&d<hi&&d%8n===3n&&ps.filter(p=>p!==2).every(p=>residueOK(d,p)),"CRT source");
   if(![2n,3n,5n,7n,11n].every(a=>mr(d,a)))continue;
   if(seen.has(String(d)))continue;seen.add(String(d));
   c.fields++;
   let br=false,er=false,mrj=false;
   for(const p of next){c.baselineProbes++;if(!residueOK(d,p)){br=true;break}}
   let m=(d+1n)/4n,root=isqrt(m),witness=null,t0=modMult;
   for(let a=0n;a<8n;a++){c.boundaryProbes++;let r=testNorm(d,a,1n);if(r.reject){er=true;witness={a:String(a),b:"1",norm:String(r.n)};break}}
   const fixedCost=modMult-t0;c.boundaryMult+=fixedCost;t0=modMult;
   // Same eight probes, but move both coordinates with m. b odd,
   // choose a coprime to b, preserving primitive source.
   for(let j=0n;j<8n;j++){let b=2n*j+1n,a=root*(j+1n);while(bgcd(a,b)!==1n)a++;c.movingProbes++;let r=testNorm(d,a,b);if(r.reject){mrj=true;if(!witness)witness={a:String(a),b:String(b),norm:String(r.n)};break}}
   const movingCost=modMult-t0;c.movingMult+=movingCost;
   if(br)c.baselineReject++;if(er)c.boundaryReject++;if(mrj)c.movingReject++;
   if(!br&&er)c.boundaryOnly++;if(!br&&mrj)c.movingOnly++;if(!er&&!mrj)c.bothNormMiss++;
   const budget=Math.min(fixedCost,movingCost);
   check(budget>0,"positive norm modular budget");
   c.matchedBudget+=budget;let used=0,hit=false;
   for(const p of ext){if(p<=prefixMax)continue;if(used>=budget)break;
    check(4n*BigInt(p)<d,"strict small prime guard");used++;
    if(fastReject(d,p)){check(!residueOK(d,p),"independent exact root gate");hit=true;c.maxMatchedPrime=Math.max(c.maxMatchedPrime,p);break;}
   }
   c.matchedProbes+=used;c.maxMatchedProbes=Math.max(c.maxMatchedProbes,used);
   if(hit)c.matchedReject++;if(hit&&!er&&!mrj)c.matchedOnly++;if(!hit&&(er||mrj))c.normOnly++;
   check(used<=fixedCost&&used<=movingCost,"per-candidate modular reduction proxy");

  }
  check(c.fields===256,"sample budget");large.push(c)
 }
 // Composite n can pass a strong probable prime test. A pass cannot
 // certify primality or h=1. 2047=23*89 passes base 2.
 check(mr(2047n,2n)&&2047n===23n*89n,"pseudoprime control");
 return{scope:"exact bounded ideal/form coefficients and square inversion; conditional prime-window witnesses on CRT probable-prime-screened candidates; MR failure only certifies composite; no uniform endpoint or independent novelty claim",counts,N,large,attempts,seed:String(seed0),precomputation:{masks:masks.size,squareRemainders:prepSquares,primeCap:cap},extraWitnesses,negativePseudoprime:"2047=23*89"};
}
console.log(JSON.stringify([costComparison416(41520261206n),costComparison416(41620261206n)],null,2));
