"use strict";
function heatGluing413(){
 const N=128,LIMIT=1000,check=(v,m)=>{if(!v)throw Error(m)};
 const mod=(a,b)=>((a%b)+b)%b;
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a};
 const fc=new Map();
 function factors(n){if(fc.has(n))return fc.get(n);let out=[],m=n;for(let p=2;p*p<=m;p++){let k=0;while(m%p===0){k++;m/=p}if(k)out.push([p,k])}if(m>1)out.push([m,1]);fc.set(n,out);return out}
 const sf=n=>factors(n).every(([p,k])=>k===1);
 const fund=d=>d%4===3&&sf(d)||d%4===0&&[1,2].includes(d/4%4)&&sf(d/4);
 function chiPrime(D,p){if(p===2)return D%2===0?0:[1,7].includes(mod(D,8))?1:-1;let a=mod(D,p);if(!a)return 0;let b=1,e=(p-1)/2;while(e){if(e%2)b=b*a%p;a=a*a%p;e=Math.floor(e/2)}return b===1?1:-1}
 function chi(D,n){return factors(n).reduce((a,[p,k])=>a*chiPrime(D,p)**k,1)}
 function forms(d){let F=[];for(let a=1;3*a*a<=d;a++)for(let b=-a;b<=a;b++){let c=(b*b+d)/(4*a);if(Number.isInteger(c)&&a<=c&&gcd(gcd(a,b),c)===1&&!((Math.abs(b)===a||a===c)&&b<0))F.push({a,b,c})}return F}
 function isqrt(n){let r=Math.floor(Math.sqrt(n));while((r+1)*(r+1)<=n)r++;while(r*r>n)r--;return r}
 function coeff(d,{a,b,c}){let cnt=Array(N+1).fill(0),Y=isqrt(Math.floor(4*a*N/d)),X=Math.floor((isqrt(4*a*N)+Math.abs(b)*Y)/(2*a));for(let y=-Y;y<=Y;y++)for(let x=-X;x<=X;x++){if(x===0&&y===0)continue;let n=a*x*x+b*x*y+c*y*y;if(n<=N){check(n>0,"positive form");cnt[n]++}}
 check(cnt.every(v=>v%2===0),"unit orbit pairs");return cnt.map(v=>v/2)}
 function conv(u,v){let a=Array(N+1).fill(0);for(let n=1;n<=N;n++)for(let m=1;m<=n;m++)if(n%m===0)a[n]+=u(m)*v(n/m);return a}
 const counts={fields:0,forms:0,untwistedCoefficients:0,twistedCoefficients:0,genusModes:0,dropClassNegative:0,classNumberOneControls:0,fullAndTwistedZeroMismatch:0,nonprincipalMissingFirstNormMax:0};
 for(let d=5;d<=LIMIT;d++){if(!fund(d))continue;let F=forms(d),E=F.map(f=>coeff(d,f)),h=F.length;counts.fields++;counts.forms+=h;
 let total=Array.from({length:N+1},(_,n)=>E.reduce((s,v)=>s+v[n],0)),expected=conv(()=>1,n=>chi(-d,n));
 for(let n=1;n<=N;n++){check(total[n]===expected[n],"actual class lattice heat vs Dedekind divisor coefficient");counts.untwistedCoefficients++}
 if(h===1){counts.classNumberOneControls++;for(let n=1;n<=N&&4*n<d;n++)check(total[n]===(isqrt(n)**2===n?1:0),"principal short norm square support")}
 else{let j=F.findIndex(f=>f.a!==1);check(j>=0,"nonprincipal form");let first=E[j].findIndex((a,n)=>n>0&&a>0);check(first===F[j].a,"least reduced norm");check(total[first]-E[j][first]!==expected[first],"omitted class hostile");counts.dropClassNegative++;counts.nonprincipalMissingFirstNormMax=Math.max(counts.nonprincipalMissingFirstNormMax,first)}
 let blocks=factors(d).filter(([p])=>p!==2).map(([p])=>p%4===1?p:-p),ev=-d/blocks.reduce((a,b)=>a*b,1);check([1,-4,8,-8].includes(ev),"discriminant factors");if(ev!==1)blocks.push(ev);
 const fs=[];for(let mask=1;mask<(1<<blocks.length)-1;mask++){let u=blocks.reduce((a,b,j)=>mask&(1<<j)?a*b:a,1);if(u>1)fs.push([u,-d/u])}
 check(fs.length===(1<<Math.max(0,blocks.length-1))-1,"genus mode count");
 for(let [u,v] of fs){let sign=F.map(f=>factors(f.a).reduce((a,[p,k])=>{let ch=chiPrime(-d,p);check(ch>=0,"primitive representative inert");let e=(chiPrime(u,p)+chiPrime(v,p))/(1+ch);check(Math.abs(e)===1,"genus character");return a*e**k},1));
 check(sign.reduce((s,v)=>s+v,0)===0,"nontrivial class genus mode");
 let twist=conv(n=>chi(u,n),n=>chi(v,n));for(let n=1;n<=N;n++){let actual=E.reduce((s,v,j)=>s+sign[j]*v[n],0);check(actual===twist[n],"actual genus heat vs product characters");counts.twistedCoefficients++}counts.genusModes++;
 }
 }
 return{scope:"exact bounded integral form norm coefficients versus divisor convolution; full reduced forms used for validation; classical ideal/form/genus bridge external; no class-number classification used in theorem",LIMIT,N,counts};
}
console.log(JSON.stringify(heatGluing413(),null,2));
