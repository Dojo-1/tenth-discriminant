// Phase394 bounded exact matrix and original ordinary-jet controls. Node >=18.
function phase394Controls() {
 const assert=(x,m)=>{if(!x)throw Error(m)}, pow=(x,n)=>x**BigInt(n);
 const mat=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j)));
 const det=A=>{let n=A.length;if(!n)return 1n;let B=A.map(r=>r.slice()),sgn=1n,prev=1n;for(let k=0;k<n-1;k++){let r=k;while(r<n&&B[r][k]===0n)r++;if(r===n)return 0n;if(r!==k){[B[r],B[k]]=[B[k],B[r]];sgn=-sgn}let a=B[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){let v=a*B[i][j]-B[i][k]*B[k][j];assert(v%prev===0n,"Bareiss exact division");B[i][j]=v/prev}B[i][k]=0n}prev=a}return sgn*B[n-1][n-1]};
 const gram=(A,b)=>mat(A.length,A.length,(i,j)=>b.reduce((v,x,c)=>v+A[i][c]*x*A[j][c],0n));
 const scaleCols=(A,p,w)=>A.map(r=>r.map((v,c)=>v*pow(p,w[c])));
 const scaleRows=(A,p,a)=>A.map((r,i)=>r.map(v=>v*pow(p,a[i])));
 const minor=(A,S)=>A.map(r=>S.map(c=>r[c]));
 const subsets=(m,n)=>{let out=[];function go(s,k){if(s.length===n){out.push(s);return}for(let i=k;i<=m-(n-s.length);i++)go(s.concat(i),i+1)}go([],0);return out};
 const sum=a=>a.reduce((v,x)=>v+x,0),minw=(w,n)=>sum(w.slice().sort((a,b)=>a-b).slice(0,n));
 const val=(x,p)=>{if(!x)return "infinite";let a=0;while(x%p===0n){a++;x/=p}return a};
 let seed=39420261201n;const rand=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(n))};
 let total=0,singular=0,undercomplete=0,nonunitBases=0,zeroMetric=0,nonzero=0;
 for(let t=0;t<160;t++){
   let n=rand(6),m=rand(8),p=[2n,3n,4n,5n,6n][t%5];
   if(p===4n||p===6n)nonunitBases++;if(n>m)undercomplete++;
   let A=mat(n,m,()=>BigInt(rand(9)-4)),b=Array.from({length:m},()=>BigInt(rand(7)-3)),w=Array.from({length:m},()=>rand(4)),a=Array.from({length:n},()=>rand(3));
   if(b.includes(0n))zeroMetric++;
   let F=scaleCols(A,p,w),E=scaleRows(F,p,a),d=det(gram(E,b));
   let rhs=subsets(m,n).reduce((v,S)=>v+det(minor(E,S))**2n*S.reduce((a,j)=>a*b[j],1n),0n);
   assert(d===rhs,"Cauchy-Binet exact mismatch");
   if(n<=m){let I=minw(w,n);assert(d%pow(p,2*(sum(a)+I))===0n,"joint floor fails")}else assert(d===0n,"undercomplete not singular");
   if(d===0n)singular++;else nonzero++;total++;
 }
 // Negative controls: no column factor, off-diagonal metric substitution, repeated columns.
 assert(det(gram([[1n]],[1n]))%9n!==0n,"missing factor negative");
 assert(det([[1n,1n],[1n,1n]])===0n,"duplicate minor nonzero");
 // Original source with both row factors and a genuinely positive column floor.
 const p=3n,D=7n,R=10,S=10,J=11,Q=Array.from({length:5},(_,i)=>[BigInt(i),1n]);
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],scale=(a,c)=>a.map(v=>v*c);
 const mul=(a,b)=>[a[0]*b[0]-D*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 const qp=(a,n)=>{let b=[1n,0n];for(let k=0;k<n;k++)b=mul(b,a);return b};
 const fac=n=>{let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a},choose=(n,k)=>fac(n)/(fac(k)*fac(n-k));
 const jet=(r,s,j,z)=>j>r?[0n,0n]:scale(mul(qp(z,r-j),qp([z[0],-z[1]],s)),fac(r)/fac(r-j));
 const slots=[];for(let j=0;j<J;j++)for(let q=0;q<Q.length;q++)for(let ch=0;ch<2;ch++)slots.push({j,q,ch});
 const rows=[];for(let r=0;r<R;r++)for(let s=0;s<S;s++)rows.push({r,s,k:Math.min(Math.floor(r/3),S-1-s),l:Math.floor(s/9)});
 const E=rows.map(({r,s})=>slots.map(({j,q,ch})=>jet(r,s,j,Q[q])[ch]));
 const a=rows.map(x=>x.k+x.l), w=slots.map(({j})=>Math.floor(j/9)),b=slots.map(({ch})=>ch===0?2n:2n*D);
 let checked=0;
 const F=rows.map(({r,s,k,l},i)=>slots.map(({j,q,ch},c)=>{
   let v=0n;for(let t=0;t<=k;t++)for(let u=0;u<=l;u++){let ri=r-3*t,si=s+t-8*u;assert(ri>=0&&ri<R&&si>=0&&si<S,"row label");let coeff=((t+u)%2?-1n:1n)*choose(k,t)*choose(l,u);v+=coeff*E[ri*S+si][c]}
   // Independent direct expansion with held W, exact source coordinates.
   let x=[0n,0n];for(let t=0;t<=k;t++)for(let u=0;u<=l;u++)x=add(x,scale(jet(r-3*t,s+t-8*u,j,Q[q]),((t+u)%2?-1n:1n)*choose(k,t)*choose(l,u)));
   assert(v===x[ch],"source expansion mismatch");
   let d=pow(p,a[i]);assert(v%d===0n,"row quotient");let f=v/d;assert(f%pow(p,w[c])===0n,"column quotient");checked++;return f;
 }));
 const C=F.map(r=>r.map((v,c)=>v/pow(p,w[c]))),G=gram(E,b),H=gram(F,b);
 const detG=det(G),detH=det(H),A=sum(a),I=minw(w,R*S);
 assert(detG>0n&&detH>0n&&I>0&&A>0,"source not nondegenerate");
 assert(detG===pow(p,2*A)*detH,"actual row determinant factor");
 assert(detH%pow(p,2*I)===0n,"residual column floor");
 const detWeighted=det(gram(C,b.map((v,j)=>v*pow(p,2*w[j]))));
 assert(detH===detWeighted,"weighted residual identity");
 // For this J=R+1 the final derivative order vanishes; separate square-minor oracle.
 const S0=Array.from({length:R*S},(_,i)=>i);
 assert(E.every(r=>r.slice(R*S).every(v=>v===0n)),"extra depth not zero");
 const square=det(minor(E,S0));
 const detSquare=square*square*S0.reduce((v,c)=>v*b[c],1n);
 assert(detSquare===detG,"square source determinant oracle");
 const unweighted=det(gram(C,b));
 assert(unweighted!==detH,"dropped column weight not detected");
 return {generic:{seed:"39420261201",cases:total,nonzero,singular,undercomplete,compositeBases:nonunitBases,zeroMetric},source:{p:3,D:7,R,S,J,Q:5,rows:R*S,columns:slots.length,coordinateComparisons:checked,vertical:sum(rows.map(r=>r.k)),horizontal:sum(rows.map(r=>r.l)),rowWeight:A,columnFloor:I,combinedGramFloor:2*(A+I),actualGramValuation:val(detG,p),residualGramValuation:val(detH,p),unweightedResidualValuation:val(unweighted,p),detDigits:String(detG).length,sourcePositive:true}};
}
console.log(JSON.stringify(phase394Controls(),null,2));
