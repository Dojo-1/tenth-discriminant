// Phase431 exact integer C1 guard
function c1(){
const ms=[16,24,32,40,48,56,64,80,96],hs=[1,2,3,5,10,20,50,100],S=10n**12n;
function root(n,d,k){let lo=0n,hi=1n;while(hi**k*d<=n)hi*=2n;while(hi-lo>1n){const m=(lo+hi)/2n;if(m**k*d<=n)lo=m;else hi=m}if(!(lo**k*d<=n&&hi**k*d>n))throw Error("root");return lo}
let z=0n;for(let n=1n;n<=256n;n++)z+=root(S**8n,n**17n,8n);z+=root((8n*S)**8n,9n**8n*257n**9n,8n);if(z*25n<=38n*S)throw Error("zeta lower");
const rows=[];
for(const H of hs){
let choices=[];
for(const m of ms){
const M=BigInt(m),p=2n*M*M,k=M*M-M-1n;
const A=(266n*M*M)**p*4n**(82n*M),B=(550n*BigInt(H)*(M+1n)**3n)**p*(M+1n)**(4n*M)*11n**(82n*M);
const good=d=>A*BigInt(d)**k>B;
const logC=Math.log(266*m*m/(550*H*(m+1)**3))-2*Math.log(m+1)/m+41*Math.log(4/11)/m;
const pred=Math.floor(Math.exp(-logC/((m*m-m-1)/(2*m*m))))+1;
if(!Number.isSafeInteger(pred)||pred<2)throw Error("estimate");
let d=pred;if(!good(d)||good(d-1)){let lo=1,hi=pred;while(!good(hi))hi*=2;while(hi-lo>1){let mid=Math.floor((hi+lo)/2);if(good(mid))hi=mid;else lo=mid}d=hi;}if(!good(d)||good(d-1))throw Error("crossing");
choices.push({m,firstExcludedD:d});
}
choices.sort((a,b)=>a.firstExcludedD-b.firstExcludedD);rows.push({H,best:choices[0],choices});
}
return {zeta17over8Lower:z.toString()+"/"+S,rows}
}
console.log(JSON.stringify(c1(),null,2));
