"use strict";
function nearOne412(){
 const check=(v,m)=>{if(!v)throw Error(m)};
 function gcd(a,b){if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a}
 function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),lt=(a,b)=>a[0]*b[1]<b[0]*a[1],str=a=>a.join("/"),num=a=>Number(a[0])/Number(a[1]);
 const x=Q(1,10000),H=Q(100),kappa=Q(1,3),M=16;
 // d>=2^32, x=2*pi/sqrt(d) <= (44/7)/65536 < 1/10000.
 check(lt(div(Q(44,7),Q(65536)),x),"uniform x guard");
 // e^(5/2)>10 by positive partial sum through degree 4, so log(10000)<10.
 let term=Q(1),sum=Q(1);for(let n=1;n<=4;n++){term=div(mul(term,Q(5,2)),Q(n));sum=add(sum,term)}
 check(lt(Q(10),sum),"elementary logarithm guard");
 // x(log(1/x)+1) increases on 0<x<1, so at x<=1/10000
 // it is <=11/10000; delta=H*x/3.
 const delta=mul(mul(H,x),kappa),debt=mul(mul(H,kappa),Q(11,10000));
 check(!lt(Q(1,300),delta)&&!lt(Q(11,300),debt),"delta and log debt");
 check(lt(mul(Q(M*M),x),Q(1)),"all retained rational rays within a<=1");
 let A=Q(0);for(let m=1;m<=M;m++)A=add(A,Q(1,m*m));
 check(lt(Q(79,50),A),"principal ray mass");
 let B=sub(mul(Q(79,50),sub(Q(1),Q(11,300))),mul(Q(M),x));
 let ratio=mul(mul(Q(2,3),Q(299,300)),B);
 check(lt(Q(1),ratio),"strict conditional zero-forcing sign");
 let strongerRatio=mul(mul(Q(2,3),Q(299,300)),sub(mul(A,sub(Q(1),Q(11,300))),mul(Q(M),x)));
 // Negative control: replacing all 16 rational rays by just m=1
 // does not prove the same narrow strip using this lower certificate.
 let oneRay=mul(mul(Q(2,3),Q(299,300)),sub(sub(Q(1),Q(11,300)),x));
 check(lt(oneRay,Q(1)),"one-ray matched lower-certificate control");
 // All constants checked exactly, conditional on the elementary
 // integral inequality, Poisson identity and classical zeta facts.
 return{scope:"exact rational guards only; paper zero-forcing theorem, not real-zero exclusion or Lean certification",dFloor:"4294967296",HMax:100,M,kappa:str(kappa),A16:str(A),A16Decimal:num(A),expPartial:str(sum),deltaUpper:str(delta),logDebtUpper:str(debt),coarseRatio:str(ratio),coarseRatioDecimal:num(ratio),signMargin:str(sub(ratio,Q(1))),signMarginDecimal:num(sub(ratio,Q(1))),exactRayMassRatioDecimal:num(strongerRatio),oneRayRatioDecimal:num(oneRay)};
}
console.log(JSON.stringify(nearOne412(),null,2));
