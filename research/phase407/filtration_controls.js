"use strict";
function controls407(){
 const check=(v,m)=>{if(!v)throw Error(m)};
 let seed=40720261206n;
 const rnd=n=>{seed=(1664525n*seed+1013904223n)&0xffffffffn;return Number(seed%BigInt(n))};
 const a=(x,y)=>[x[0]+y[0],x[1]+y[1]],s=(x,c)=>[x[0]*c,x[1]*c],m=(x,y,D)=>[x[0]*y[0]-D*x[1]*y[1],x[0]*y[1]+x[1]*y[0]],conj=x=>[x[0],-x[1]],eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],zero=[0n,0n],one=[1n,0n];
 function pow(x,n,D){let out=one;while(n){if(n%2)out=m(out,x,D);x=m(x,x,D);n=Math.floor(n/2)}return out}
 function pmul(x,y,D){let out=Array.from({length:x.length+y.length-1},()=>zero);for(let i=0;i<x.length;i++)for(let j=0;j<y.length;j++)out[i+j]=a(out[i+j],m(x[i],y[j],D));return out}
 function ppow(x,n,D){let out=[one];while(n){if(n%2)out=pmul(out,x,D);if(n>1)x=pmul(x,x,D);n=Math.floor(n/2)}return out}
 function psub(x,y){return Array.from({length:Math.max(x.length,y.length)},(_,j)=>a(x[j]||zero,s(y[j]||zero,-1n)))}
 const fac=[1n];for(let j=1;j<=128;j++)fac.push(fac[j-1]*BigInt(j));
 const choose=(n,k)=>fac[n]/(fac[k]*fac[n-k]);
 function weight(p,j){let w=0;for(let e=2;e<=6;e++)w+=Math.floor(j/p**e);return w}
 function budget(p,k,P){let count=0;for(let j=0;j<P.length;j++){let q=BigInt(p)**BigInt(Math.max(0,k-Math.floor(j/p)));check(P[j].every(x=>x%q===0n),"coefficient budget");count++}return count}
 const ps=[2,3,5,7,11,13,17,19,23,29,31,37,41];
 let productCases=0,productCoefficients=0,factorialChecks=0,sourceRows=0,sourceCoefficients=0,sourceJetChecks=0,sourceConjugation=0,negative=0,primeFields=new Set();
 for(const p of ps){
 for(let trial=0;trial<100;trial++){let D=BigInt(rnd(30)+1),k=rnd(8),l=rnd(8);
 function gen(b){let P=[];let n=rnd(16)+1;for(let j=0;j<n;j++){let scale=BigInt(p)**BigInt(Math.max(0,b-Math.floor(j/p)));P.push(s([BigInt(rnd(101)-50),BigInt(rnd(101)-50)],scale))}return P}
 let P=gen(k),Q=gen(l);budget(p,k,P);budget(p,l,Q);productCoefficients+=budget(p,k+l,pmul(P,Q,D));productCases++}
 for(let j=0;j<=128;j++){let e=Math.floor(j/p)+weight(p,j);check(fac[j]%BigInt(p)**BigInt(e)===0n,"factorial");factorialChecks++}
 }
 function nonsquare(D,p){let x=(( -D%p)+p)%p;return !Array.from({length:p},(_,i)=>i*i%p).includes(x)}
 function raw(r,s0,j,z,D){return j>r?zero:s(m(pow(z,r-j,D),pow(conj(z),s0,D),D),fac[r]/fac[r-j])}
 function actual(p,D,R,S,r,s0,z){
 let w=conj(z),k=p===2?Math.floor(r/4):Math.min(Math.floor(r/p),S-1-s0),ell=Math.floor(s0/(p===2?4:p*p));
 let Z=[z,one],F,h,B,terms=[];
 if(p===2){F=psub(ppow(Z,4,D),ppow(Z,2,D));h=a(pow(w,4,D),s(pow(w,2,D),-1n));B=ppow(Z,r-4*k,D).map(x=>m(x,pow(w,s0-4*ell,D),D));
 for(let t=0;t<=k;t++)for(let u=0;u<=ell;u++)terms.push([r-2*t,s0-2*u,(-1n)**BigInt(t+u)*choose(k,t)*choose(ell,u)]);
 }else{F=psub(ppow(Z,p,D),[w]);h=a(pow(w,p*p,D),s(w,-1n));B=ppow(Z,r-p*k,D).map(x=>m(x,pow(w,s0-p*p*ell,D),D));
 for(let t=0;t<=k;t++)for(let u=0;u<=ell;u++)terms.push([r-p*t,s0+t-(p*p-1)*u,(-1n)**BigInt(t+u)*choose(k,t)*choose(ell,u)]);
 }
 budget(p,1,F);budget(p,1,[h]);
 let P=pmul(B,ppow(F,k,D),D).map(x=>m(x,pow(h,ell,D),D));sourceCoefficients+=budget(p,k+ell,P);
 for(const [rr,ss] of terms)check(rr>=0&&rr<R&&ss>=0&&ss<S,"actual rectangle no wrap");
 for(let j=0;j<=r+2;j++){let v=terms.reduce((out,[rr,ss,c])=>a(out,s(raw(rr,ss,j,z,D),c)),zero),q=s(P[j]||zero,fac[j]);check(eq(v,q),"original row vs shifted coefficient");let exponent=k+ell+weight(p,j);check(v.every(x=>x%BigInt(p)**BigInt(exponent)===0n),"joint jet");sourceJetChecks++;
 let vbar=terms.reduce((out,[rr,ss,c])=>a(out,s(raw(rr,ss,j,conj(z),D),c)),zero);check(eq(vbar,conj(v)),"conjugate original jet");sourceConjugation++;
 if(z[1]===0n)check(v[1]===0n,"real point channel");
 }
 sourceRows++;
 }
 for(const p of [2,3,5,7,11,13])for(const D of [3,7,11,19,23,43]){if(p!==2&&!nonsquare(D,p))continue;primeFields.add(`${p}/${D}`);const R=31,S=p===2?15:p*p+7;for(let trial=0;trial<25;trial++){let r=rnd(R),ss=rnd(S);if(trial%5===0){r=R-1;ss=S-1}if(trial%5===1){r=R-1;ss=0}let z=[BigInt(rnd(9)-4),BigInt(rnd(9)-4)];actual(p,BigInt(D),R,S,r,ss,z)}}
 for(const p of ps){const q=p===2?2:p;const v=p===2?-2n:fac[p];let exponent=1+Math.floor(q/p)+weight(p,q);check(v%BigInt(p)**BigInt(exponent)!==0n,"unearned factorial layer");negative++}
 let foldChecks=0,subsetChecks=0;
 for(let a0=0;a0<=4;a0++)for(let b0=0;b0<=4;b0++){let Q=[];for(let x=0;x<a0;x++)Q.push([x,0]);for(let y=1;y<=b0;y++)Q.push([0,y],[0,-y]);let retained=Q.flatMap(([x,y])=>y===0?[[x,y,0]]:y>0?[[x,y,0],[x,y,1]]:[]);check(retained.length===Q.length,"fold capacity");let back=retained.map(([x,y,c])=>[x,c?-y:y].join(","));check(new Set(back).size===Q.length&&Q.every(q=>back.includes(q.join(","))),"fold bijection");foldChecks++}
 for(const p of [2,3,5])for(let C=1;C<=3;C++)for(let J=1;J<=8;J++){let N=C*J;if(N>16)continue;let ws=Array.from({length:N},(_,i)=>weight(p,Math.floor(i/C))),prefix=[0];for(const v of ws)prefix.push(prefix.at(-1)+v);for(let mask=0;mask<2**N;mask++){let n=0,v=0;for(let i=0;i<N;i++)if(mask&(1<<i)){n++;v+=ws[i]}check(v>=prefix[n],"minimum injection");subsetChecks++}}
 return {scope:"exact BigInt controls, bounded, independent representations not human review",seed:"40720261206",productCases,productCoefficients,factorialChecks,sourcePrimeFieldPairs:primeFields.size,sourceRows,sourceCoefficients,sourceJetChecks,sourceConjugation,negative,foldChecks,subsetChecks};
}
console.log(JSON.stringify(controls407(),null,2));
