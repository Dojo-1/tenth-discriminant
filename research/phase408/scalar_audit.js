"use strict";
function exactAudit408(){
function gcd(a,b){if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a}
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>Q(a[0]**BigInt(n),a[1]**BigInt(n)),lt=(a,b)=>a[0]*b[1]<b[0]*a[1],num=a=>Number(a[0])/Number(a[1]),str=a=>a.join("/");
const check=(v,m)=>{if(!v)throw Error(m)};
function unit(x,N=8){const z=div(sub(x,Q(1)),add(x,Q(1)));let lo=Q(0);for(let i=0;i<N;i++)lo=add(lo,div(mul(Q(2),pow(z,2*i+1)),Q(2*i+1)));const rem=div(mul(Q(2),pow(z,2*N+1)),mul(Q(2*N+1),sub(Q(1),pow(z,2))));return[lo,add(lo,rem)]}
function log(x){let k=0;while(!lt(x,Q(2))){x=div(x,Q(2));k++}check(!lt(x,Q(1)),"range");const a=unit(x),b=unit(Q(2));return[add(a[0],mul(Q(k),b[0])),add(a[1],mul(Q(k),b[1])),k]}
const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41],logs=[693147,1098612,1609437,1945910,2397895,2564949,2833213,2944438,3135494,3367295,3433987,3610917,3713572];
let gain=Q(0),old=Q(0);const detail=[];
for(let i=0;i<primes.length;i++){let p=primes[i],lo=Q(logs[i],1000000),hi=Q(logs[i]+1,1000000),L=log(Q(p));check(!lt(L[0],lo)&&!lt(hi,L[1]),"log enclosure "+p);let z=Q(0);for(let a=2;a<=6;a++)z=add(z,Q(1,BigInt(p)**BigInt(a)));let w=sub(div(z,Q(52)),Q(1,200000000));check(lt(Q(0),w),"positive factor");gain=add(gain,mul(w,lo));old=add(old,mul(sub(div(z,Q(52)),Q(11,100000000)),lo));detail.push({p,k:L[2],lo:logs[i],hi:logs[i]+1,w:str(w)})}
const rad=log(Q(1000000,405001));check(!lt(rad[0],Q(90386,100000))&&!lt(Q(90387,100000),rad[1]),"radius log");
const floor=Q(22180704,1000000);const row=add(add(mul(Q(199997,1000000),floor),Q(-57103,10000)),add(Q(106958,100000),add(Q(693147,4000000),add(Q(4659,625000),add(Q(6931,1000000),sub(Q(873747,250000000),Q(11,1000000)))))));
const gap=add(row,gain);check(lt(Q(1386,100000),gain),"rounded column gain");check(lt(Q(0),add(row,Q(1386,100000))),"rounded scalar gap");
let checks=0;for(let B=1n;B<=64n;B++)for(let n=0n;n<=512n;n++){let q=n/B,r=n%B,I=B*q*(q-1n)/2n+q*r;check(2n*B*I===n*n-B*n+r*(B-r),"exact identity");check(n*n<=2n*B*I+B*n,"bound");checks++}
return{checks,gain:str(gain),gainDecimal:num(gain),oldDecimal:num(old),additionalUniformMargin:num(sub(gain,old)),gap:str(gap),gapDecimal:num(gap),roundedGap:num(add(row,Q(1386,100000))),radiusLog:[num(rad[0]),num(rad[1])],detail};
}
console.log(JSON.stringify(exactAudit408(),null,2));
