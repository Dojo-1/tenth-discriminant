function contraction(){
 const cap=256**4, base=[3,5,7,11,13,17,19], suffix=[23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109], lo=437;
 const primes=base.concat(suffix); const masks=new Map();
 for(const p of primes){const a=new Uint8Array(p);for(let z=0;z<p;z++)a[(p-z*z%p)%p]=1;masks.set(p,a)}
 const root=(d,p)=>masks.get(p)[d%p]===1;
 let W=8,rs=[3];for(const p of base){const z=[];for(const r of rs)for(let k=0;k<p;k++){let d=r+W*k;if(!root(d,p))z.push(d)}W*=p;rs=z;}
 const count=Array(suffix.length+1).fill(0),last=[];for(const r of rs)for(let d=r+W*Math.max(0,Math.ceil((lo-r)/W));d<cap;d+=W){count[0]++;for(let i=0;i<suffix.length;i++){if(root(d,suffix[i]))break;count[i+1]++;if(i===suffix.length-2)last.push(d)}}
 function modpow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r}
 function inert(d,p){return modpow((p-d%p)%p,(p-1)/2,p)===p-1}
 let M=8,rr=[3];for(const p of base){const next=[],inv=modpow(M%p,p-2,p);for(let a=0;a<p;a++)if(inert(a,p))for(const r of rr){const k=((a-r%p+p)%p)*inv%p;next.push(r+M*k)}M*=p;rr=next}
 const sorted=a=>a.slice().sort((x,y)=>x-y);if(M!==W||JSON.stringify(sorted(rr))!==JSON.stringify(sorted(rs)))throw Error("wheel");
 const cc=Array(suffix.length+1).fill(0);for(let k=0;k<=Math.floor((cap-1)/M);k++)for(const r of rr){const d=r+M*k;if(d<lo||d>=cap)continue;cc[0]++;for(let i=0;i<suffix.length;i++){if(!inert(d,suffix[i]))break;cc[i+1]++}}
 if(JSON.stringify(count)!==JSON.stringify(cc)||count.at(-1)!==0)throw Error("closure");
 const small=[],smallWitness=[];for(let d=164;d<lo;d++)if(d%8===3){const p=primes.find(p=>4*p<=d&&root(d,p));if(!p)small.push(d);else smallWitness.push([d,p])}if(small.length)throw Error("small gap");
 const terminal=sorted(last).map(d=>({d,p:109,roots:Array.from({length:109},(_,r)=>r).filter(r=>(r*r+d)%109===0)}));
 if(!root(163,41)||4*41<=163||!terminal.every(x=>x.roots.length))throw Error("endpoint");
 const smallCandidates=[1,2,3,7];for(let d=1;d<=163;d++)if(d%8===3&&primes.every(p=>4*p>d||!root(d,p)))smallCandidates.push(d);
 const canonical=sorted([...new Set(smallCandidates)]);if(JSON.stringify(canonical)!=="[1,2,3,7,11,19,43,67,163]")throw Error("small candidates");
 return {cap,lo,base,suffix,wheel:W,residues:rs.length,counts:[{p:19,remaining:count[0]},...suffix.map((p,i)=>({p,remaining:count[i+1]}))],terminal,smallWitness,canonical,checks:{independentWheel:true,independentCounts:true,strictEndpoint163:true},scope:"Exact finite mirror of Phase269 restricted to the already checked Phase408 domain, not a new determinant inequality."};
}
console.log(JSON.stringify(contraction(),null,2));
