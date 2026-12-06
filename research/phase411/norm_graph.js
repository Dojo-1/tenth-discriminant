"use strict";
function normGraph411(){
 const LIMIT=20000,N=64,HS=[1,2,5,10,20,50,100],CAP=4000;
 const check=(v,m)=>{if(!v)throw Error(m)};
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a},mod=(a,b)=>((a%b)+b)%b;
 const isq=x=>{let r=Math.floor(Math.sqrt(x));while((r+1)*(r+1)<=x)r++;while(r*r>x)r--;return r};
 const fc=new Map();function factors(n){if(fc.has(n))return fc.get(n);let m=n,out=[];for(let p=2;p*p<=m;p++){let k=0;while(m%p===0){m/=p;k++}if(k)out.push([p,k])}if(m>1)out.push([m,1]);fc.set(n,out);return out}
 const sqfree=n=>factors(n).every(([p,k])=>k===1);
 const fundamental=D=>D!==0&&D!==1&&((mod(D,4)===1&&sqfree(Math.abs(D)))||(D%4===0&&[2,3].includes(mod(D/4,4))&&sqfree(Math.abs(D/4))));
 const primes=Array.from({length:N-1},(_,i)=>i+2).filter(p=>factors(p).length===1&&factors(p)[0][1]===1);
 function chi(D,p){if(p===2)return D%2===0?0:[1,7].includes(mod(D,8))?1:-1;let a=mod(D,p);if(!a)return 0;let b=1,e=(p-1)/2;while(e){if(e%2)b=b*a%p;a=a*a%p;e=Math.floor(e/2)}return b===1?1:-1}
 function signatures(d){let D=-d,blocks=factors(d).filter(([p])=>p!==2).map(([p])=>p%4===1?p:-p);let ev=D/blocks.reduce((a,b)=>a*b,1);check([1,-4,8,-8].includes(ev),"discriminant block");if(ev!==1)blocks.push(ev);
 const fs=[];for(let mask=1;mask<(1<<blocks.length)-1;mask++){let u=blocks.reduce((a,b,j)=>mask&(1<<j)?a*b:a,1);if(u>1)fs.push([u,D/u])}
 const g=1<<Math.max(0,blocks.length-1);check(fs.length===g-1,"genus count");
 const pc=new Map();for(let p of primes){let v=chi(D,p);if(v<0){pc.set(p,null);continue}let sig=fs.map(([u,w])=>(chi(u,p)+chi(w,p))/(1+v));check(sig.every(x=>Math.abs(x)===1),"genus sign");pc.set(p,{v,sig})}
 const buckets=new Map();for(let n=1;n<=N;n++){let mult=1,sig=fs.map(()=>1);for(let[p,k]of factors(n)){let a=pc.get(p);if(!a||(a.v===0&&k>1)){mult=0;break}mult*=1+a.v;sig=sig.map((v,j)=>v*a.sig[j]**k)}if(mult){let key=sig.join(",");if(!buckets.has(key))buckets.set(key,[]);buckets.get(key).push([n,mult])}}
 let order=0;for(let[p,a]of pc)if(a&&a.v===1){let e=a.sig.every(x=>x===1)?1:2,r=0,x=1;while(4*x<d){x*=p;r++}order=Math.max(order,g*Math.ceil(r/e))}
 return {g,buckets,order}
 }
 function reduced(a,b,c){while(true){let k=Math.floor((a-b)/(2*a));c+=k*b+k*k*a;b+=2*k*a;if(a>c){[a,b,c]=[c,-b,a];continue}if(a===c&&b<0)b=-b;return [a,b,c].join(",")}}
 const roots=Array.from({length:N+1},(_,n)=>{let m=new Map();if(n)for(let b=-n+1;b<=n;b++){let k=mod(-b*b,4*n);if(!m.has(k))m.set(k,[]);m.get(k).push(b)}return m});
 function rootClasses(d,n){let out=[];for(let b of roots[n].get(d%(4*n))||[]){let c=(b*b+d)/(4*n);if(gcd(gcd(n,b),c)===1)out.push(reduced(n,b,c))}return out}
 function formCount(d){let h=0;for(let a=1;3*a*a<=d;a++)for(let b=-a;b<=a;b++){let c=(b*b+d)/(4*a);if(Number.isInteger(c)&&a<=c&&gcd(gcd(a,b),c)===1&&!((Math.abs(b)===a||a===c)&&b<0))h++}return h}
 function represented(d,m){for(let y=1;y*y*d<=4*m;y++){let t=4*m-d*y*y,x=isq(t);if(x*x===t&&mod(x-d*y,2)===0)return true}return false}
 // Hostile equality and above-bound controls run before the field sweep.
 check(represented(20,5),"strict equality hostile case D=-20");check(represented(20,6),"norm six represented");check(!represented(20,7),"nonshort norm obstruction example");check(rootClasses(20,1)[0]===rootClasses(20,5)[0],"boundary actual collision");
 let lcm=1n;function bgcd(a,b){while(b)[a,b]=[b,a%b];return a}for(let n=1;n<=N;n++)lcm=lcm*BigInt(n)/bgcd(lcm,BigInt(n));
 const mass=ns=>ns.reduce((a,n)=>a+lcm/BigInt(n),0n);
 function prefix(list,d){let ns=list.flatMap(([n,k])=>Array(k).fill(n)),i=Math.min(1,ns.length);while(i<ns.length&&4*ns[i-1]*ns[i]<d)i++;return ns.slice(0,i)}
 function optimize(nodes,edge,base,mode){
  let best=base.slice(),bestCount=best.length,bestMass=mass(best),visits=0,truncated=false;
  const w=i=>nodes[i].w,wm=i=>BigInt(w(i))*lcm/BigInt(nodes[i].n);
  function superior(c,m){return mode==="count"?(c>bestCount||(c===bestCount&&m>bestMass)):(m>bestMass||(m===bestMass&&c>bestCount))}
  function update(sel,c,m){if(superior(c,m)){bestCount=c;bestMass=m;best=sel.flatMap(i=>Array(w(i)).fill(nodes[i].n)).sort((a,b)=>a-b)}}
  function upper(V){let colors=[];for(let i of V){let k=colors.findIndex(c=>c.v.every(j=>!edge[i][j]));if(k<0){colors.push({v:[i],c:w(i),m:wm(i)})}else{let c=colors[k];c.v.push(i);c.c=Math.max(c.c,w(i));if(wm(i)>c.m)c.m=wm(i)}}return [colors.reduce((s,c)=>s+c.c,0),colors.reduce((s,c)=>s+c.m,0n)]}
  let order=nodes.map((_,i)=>i).sort((i,j)=>mode==="mass"?(wm(i)>wm(j)?-1:wm(i)<wm(j)?1:nodes[i].n-nodes[j].n):(w(j)-w(i)||nodes[i].n-nodes[j].n));
  for(let offset=0;offset<Math.min(8,order.length);offset++){let seq=order.slice(offset).concat(order.slice(0,offset)),sel=[],c=0,m=0n;for(let i of seq)if(sel.every(j=>edge[i][j])){sel.push(i);c+=w(i);m+=wm(i)}update(sel,c,m)}
  function dfs(V,sel,c,m){if(visits>=CAP){truncated=true;return}visits++;update(sel,c,m);if(!V.length)return;
   let [uc,um]=upper(V);if(!superior(c+uc,m+um))return;
   let i=V[0],rest=V.slice(1);dfs(rest.filter(j=>edge[i][j]),sel.concat(i),c+w(i),m+wm(i));dfs(rest,sel,c,m)}
  dfs(order,[],0,0n);return {ns:best,count:bestCount,mass:bestMass,visits,exact:!truncated}
 }
 const C={fields:0,shellChecks:0,normPairChecks:0,strictOnlyEdges:0,extraEdges:0,possiblePairs:0,distinctClassPairChecks:0,buckets:0,exactSearches:0,cappedSearches:0,searchVisits:0,capacityGain:0,packingOnlyGain:0,rayCountGain:0,reciprocalMassGain:0,fieldsWithExtraEdges:0};
 const exclusions=Object.fromEntries(HS.map(h=>[h,{old:0,new:0,additional:0}]));let best=null,bestMass=null;const examples=[];
 for(let d=5;d<=LIMIT;d++){if(!fundamental(-d))continue;let {g,buckets,order}=signatures(d),h=formCount(d),oldMax=1,newMax=1,oldMass=0n,newMass=0n,oldCount=0,newCount=0,extra=0,detail=[];
  const oracle=Array.from({length:N+1},(_,n)=>n?rootClasses(d,n):[]);let expected=Array(N+1).fill(0);
  for(let list of buckets.values())for(let[n,k]of list)expected[n]=k;
  for(let n=1;n<=N;n++){check(expected[n]===oracle[n].length,"independent primitive root multiplicity");C.shellChecks++}
  for(let list of buckets.values()){C.buckets++;let old=prefix(list,d),nodes=list.map(([n,k])=>({n,k,w:k})),edge=nodes.map(()=>Array(nodes.length).fill(false));
   for(let i=0;i<nodes.length;i++)for(let j=i;j<nodes.length;j++){let a=nodes[i],b=nodes[j];if(i===j&&a.k===1)continue;let short=4*a.n*b.n<d,rep=represented(d,a.n*b.n);check(!short||!rep,"strict guard included");C.normPairChecks++;
    if(rep)C.possiblePairs++;else{if(short)C.strictOnlyEdges++;else{C.extraEdges++;extra++}
     if(i===j){check(new Set(oracle[a.n]).size===a.k,"self norm collision");C.distinctClassPairChecks+=a.k*(a.k-1)/2}
     else{check(oracle[a.n].every(v=>!oracle[b.n].includes(v)),"nonrepresented norm collision");C.distinctClassPairChecks+=a.k*b.k}}
    if(i===j){a.w=rep?1:a.k}else edge[i][j]=edge[j][i]=!rep;
   }
   let a=optimize(nodes,edge,old,"count"),b=optimize(nodes,edge,old,"mass");
   for(let t of [a,b]){C.searchVisits+=t.visits;if(t.exact)C.exactSearches++;else C.cappedSearches++;
    let used=[],cnt=new Map();for(let n of t.ns)cnt.set(n,(cnt.get(n)||0)+1);for(let[n,k]of cnt){check(k<=oracle[n].length,"ray count");used.push(...oracle[n].slice(0,k))}
    check(new Set(used).size===used.length,"clique oracle class collision");
   }
   check(a.count>=old.length&&b.mass>=mass(old),"matched prefix dominance");
   oldMax=Math.max(oldMax,old.length);newMax=Math.max(newMax,a.count,b.count);oldMass+=mass(old);newMass+=b.mass;oldCount+=old.length;newCount+=a.count;
   if(a.count>old.length||b.mass>mass(old))detail.push({old,count:a.ns,mass:b.ns});
  }
  let oldCap=Math.max(g*oldMax,order),newCap=Math.max(g*newMax,order);
  check(h%g===0&&oldCap<=newCap&&newCap<=h,"class count validation");
  C.fields++;if(extra)C.fieldsWithExtraEdges++;if(newMax>oldMax)C.packingOnlyGain++;if(newCap>oldCap)C.capacityGain++;if(newCount>oldCount)C.rayCountGain++;if(newMass>oldMass)C.reciprocalMassGain++;
  for(let H of HS){if(oldCap>H)exclusions[H].old++;if(newCap>H)exclusions[H].new++;if(oldCap<=H&&newCap>H)exclusions[H].additional++}
  let gain=newCap-oldCap,mg=newMass-oldMass,entry={d,g,h,oldCap,newCap,oldCount,newCount,oldMass:Number(oldMass)/Number(lcm),newMass:Number(newMass)/Number(lcm),detail};
  if(best===null||gain>best.gain)best={gain,...entry};if(bestMass===null||mg>bestMass.mg)bestMass={mg,...entry};if(gain>0&&examples.length<6)examples.push(entry);
 }
 return {scope:"exact bounded integer arithmetic, classical ideal/genus bridge; no class-number oracle in certificate; reduced forms used only for validation",LIMIT,N,CAP,counts:C,exclusions,best,bestMass:{...bestMass,mg:String(bestMass.mg),gainDecimal:Number(bestMass.mg)/Number(lcm)},examples};
}
console.log(JSON.stringify(normGraph411(),null,2));
