"use strict";
function exactCapacity407(){
 const check=(v,m)=>{if(!v)throw Error(m)};
 function isqrt(x){check(x>=0n,"negative root");if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let b=(a+x/a)/2n;if(b>=a)return a;a=b}}
 function gcd(a,b){if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a}
 function Q(a,b=1n){a=BigInt(a);b=BigInt(b);check(b>0n,"denominator");let g=gcd(a,b);return [a/g,b/g]}
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),lt=(a,b)=>a[0]*b[1]<b[0]*a[1],num=a=>Number(a[0])/Number(a[1]),str=a=>a.join("/");
 function ceilRadius(D){const N=81n**4n*D**3n,den=200n**4n;let r=isqrt(isqrt(N/den));if(r**4n*den<N)r++;check(r**4n*den>=N&&(r-1n)**4n*den<N,"radius bracket");return r}
 function count(D,r){let Y=isqrt(r*r/D),C=0n,real=0n,pos=0n;for(let y=0n;y<=Y;y++){let width=2n*isqrt(r*r-D*y*y)+1n;if(y===0n)real=width;else pos+=width}C=real+2n*pos;return {C,Y,real,pos}}
 function floorPrefix(n,B){let q=n/B,r=n%B;return B*q*(q-1n)/2n+q*r}
 function threshold(n,C,J,P){let B=C*P,q=n/B;check(n<=C*J&&q*P<=J,"capacity guard");let deficit=B*q*(q+1n)/2n;let v=n*q-deficit;check(v===floorPrefix(n,B),"dual equality");return v}
 let small=0;
 for(let C=1n;C<=6n;C++)for(let J=1n;J<=18n;J++)for(let P of [4n,8n,9n,16n,25n,27n])for(let n=0n;n<=C*J;n++){
  let exact=0n,def=0n,q=n/(C*P);for(let i=0n;i<n;i++)exact+=i/(C*P);for(let j=0n;j<J;j++){let v=q-j/P;def+=C*(v>0n?v:0n)}
  check(exact===threshold(n,C,J,P)&&exact===n*q-def,"direct prefix / exact dual");small++
 }
 const ps=[2,3,5,7,11,13,17,19,23,29,31,37,41];
 // Lower logarithm enclosures from the independently executed Phase406 scalar script.
 const logs=[693147,1098612,1609437,1945910,2397895,2564949,2833213,2944438,3135494,3367295,3433987,3610917,3713572];
 let rows=[];
 for(const t of [256n,257n,258n,287n,322n,1000n])for(const offset of [0n,3n]){
 const D=t**4n+offset,R=D/4n,S=D/100n,n=R*S,rho=ceilRadius(D),{C,Y,real,pos}=count(D,rho);
 check(C>2n*R+S,"strict actual interpolation guard");check(n<=C*S,"actual folded capacity");
 check(C*1000n<519n*D,"count upper guard");check(52n*S>C,"slot ratio");
 let gain=Q(0),coarse=Q(0);const detail=[];
 for(let i=0;i<ps.length;i++){let p=BigInt(ps[i]),I=0n,Iunfold=0n,q=Q(0);for(let e=2;e<=6;e++){let P=p**BigInt(e);I+=threshold(n,C,S,P);Iunfold+=threshold(n,2n*C,S,P);q=add(q,Q(1,P))}
 let exact=Q(2n*I,R*R*S),lower=sub(mul(q,Q(1,52)),Q(11,100000000));check(!lt(exact,lower),"uniform scalar comparison");
 const log=Q(logs[i],1000000);gain=add(gain,mul(exact,log));coarse=add(coarse,mul(lower,log));
 detail.push({p:Number(p),I:String(I),unfoldedI:String(Iunfold),normalized:num(exact)});
 }
 rows.push({t:String(t),offset:String(offset),D:String(D),R:String(R),S:String(S),n:String(n),rho:String(rho),C:String(C),Y:String(Y),real:String(real),positive:String(pos),interpolationMargin:String(C-(2n*R+S)),conditionalGain:num(gain),uniformGain:num(coarse),extraFiniteMargin:num(sub(gain,coarse)),detail});
 }
 return {scope:"exact integer count and dual selection floors; finite geometry only, no production determinant or actual-field result",small,rows};
}
console.log(JSON.stringify(exactCapacity407(),null,2));
