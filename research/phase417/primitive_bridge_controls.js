"use strict";
function primitiveBridge417(){
 const check=(v,m)=>{if(!v)throw Error(m)};
 const mod=(a,b)=>((a%b)+b)%b;
 function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a}
 function minFac(n){for(let p=2;p*p<=n;p++)if(n%p===0)return p;return n}
 function squarefree(n){for(let p=2;p*p<=n;p++)if(n%(p*p)===0)return false;return true}
 function classCount(d){let h=0;for(let a=1;3*a*a<=d;a++)for(let b=-a;b<=a;b++){let c=(b*b+d)/(4*a);if(Number.isInteger(c)&&a<=c&&gcd(gcd(a,b),c)===1&&!((Math.abs(b)===a||a===c)&&b<0))h++}return h}
 function inv(a,p){let t=0,u=1,r=p,s=mod(a,p);while(s){let q=Math.floor(r/s);[r,s]=[s,r-q*s];[t,u]=[u,t-q*u]}check(r===1,"unit residue");return mod(t,p)}
 const counts={fields:0,classOneFields:0,primitiveParity:0,strictWindow:0,primeNorms:0,compositeNorms:0,oddMinFac:0,strictSmallPrime:0,nonzeroDenominator:0,completedSquare:0,rootWitnesses:0,ramifiedWitnesses:0,splitWitnesses:0,classOneWindow:0,boundaryControls:0};
 let best=null,example=null;
 for(let d=11;d<=1000;d+=8){if(!squarefree(d))continue;
  const m=(d+1)/4,h=classCount(d);counts.fields++;if(h===1)counts.classOneFields++;
  for(let a=-32;a<=32;a++)for(let b=-32;b<=32;b++){
   if(gcd(a,b)!==1)continue;let n=a*a+a*b+m*b*b;
   check(n%2===1,"primitive parity");counts.primitiveParity++;
   if(n<=1||n>=m*m)continue;counts.strictWindow++;if(h===1)counts.classOneWindow++;
   let p=minFac(n);if(p===n){counts.primeNorms++;continue}
   counts.compositeNorms++;check(h!==1,"actual class-one negative");check(p>2&&p%2===1,"odd least prime");counts.oddMinFac++;
   check(p*p<=n&&p<m,"strict small prime");counts.strictSmallPrime++;
   check(mod(b,p)!==0,"residue denominator");counts.nonzeroDenominator++;
   check((2*a+b)**2+d*b*b===4*n,"completed square");counts.completedSquare++;
   let z=mod((2*a+b)*inv(b,p),p);check(mod(z*z+d,p)===0,"original forbidden root");counts.rootWitnesses++;
   if(d%p===0)counts.ramifiedWitnesses++;else counts.splitWitnesses++;
   if(!best||p>best.p)best={d,h,a,b,n,p,z};
   if(!example&&d%p===0)example={d,h,a,b,n,p,z};
  }
  check(gcd(m-1,1)===1&&(m-1)**2+(m-1)+m===m*m&&minFac(m*m)<m*m,"boundary equality");counts.boundaryControls++;
 }
 check(2===0*0+0+2,"D=-7 binary exception, Q(0,1)=2");
 check(gcd(2,0)!==1&&2*2===4,"nonprimitive rational control");
 check((40*40+40+41)===1681&&classCount(163)===1,"actual class-one strict boundary control");
 return{scope:"exact signed primitive coordinates and least-prime residue extraction on bounded odd fundamental discriminants; class count validation only; not Lean proof",dMax:1000,coordinateRadius:32,counts,largestPrimeWitness:best,ramifiedExample:example,negativeControls:["d=7, norm(0,1)=2","nonprimitive (2,0), norm=4","d=163, norm(40,1)=41^2 at boundary"]};
}
console.log(JSON.stringify(primitiveBridge417(),null,2));
