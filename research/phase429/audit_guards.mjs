import {readFileSync} from 'node:fs';
function audit429(r){
 function frac(s){return s.split("/").map(BigInt)}
 const eq=([n,d],[m,e])=>n*e===m*d;
 function root(n){let z=1n;while((z+1n)*(z+1n)<=n){if(n>100000n)break;z++}if(n>100000n){let l=1n,u=n;while(u-l>1n){let m=(u+l)/2n;if(m*m<=n)l=m;else u=m}z=l}if(!(z*z<=n&&(z+1n)*(z+1n)>n))throw Error("root");return z}
 const AA=822968714749n,AD=519437318400n;
 function calc(c,H,k,arm){
 const [p,q]=frac(c),Y=2n**BigInt(k),a=2n*q*Y,b=p*BigInt(H),l=7n*BigInt(k),X=a-2n*b,Z=10n*a-b*l;
 if(X<=0n||Z<=0n)return null;
 const Ln=p*314159n*(a-b)*Z,Ld=60n*q*100000n*a*a;
 if(arm==="comp"){let Bn=p*(l*X+20n*a),Bd=X*Z;return[(Ln-Ld)*Bd-Bn*Ld,Ld*Bd]}
 if(arm==="all"){let Bn=p*a,Bd=q*root(Y)*X;return[(Ln-Ld)*Bd-Bn*Ld,Ld*Bd]}
 if(Y*7n<256n*22n)return null;
 let I=AA*(10n*a-b*(l+10n))*7n*Y-352n*AD*10n*a,ID=AD*10n*a*7n*Y;
 if(I<=0n)return null;
 return[p*7n*(a-b)*I-q*22n*a*ID,q*22n*a*ID];
 }
 let firstChecks=0,gridChecks=0,exactMargins=0;
 for(const row of r.rows)for(const arm of ["finite","all","comp"]){
 let first=null;
 for(let k=4;k<=32;k++){
  const z=calc(row.c,row.Hmax,k,arm);gridChecks++;
  if(z&&z[0]>0n){first=k;break}
 }
 if(first!==(row.first[arm]?.k??null))throw Error("first guard mismatch");
 firstChecks++;
 if(first!==null){if(!eq(calc(row.c,row.Hmax,first,arm),frac(row.first[arm].margin)))throw Error("first margin");exactMargins++}
 const z=calc(row.c,row.Hmax,15,arm),v=row.at2pow32[arm];
 if((z===null)!==(v===null)||z&&!eq(z,frac(v.margin)))throw Error("anchor margin");
 if(z)exactMargins++;
 }
 return {method:"Direct common-denominator integer cross-multiplication, separately coded from reduced-rational guard",firstChecks,gridChecks,exactMargins,allPass:true};
}
console.log(JSON.stringify(audit429(JSON.parse(readFileSync(new URL('./guard_receipt.json',import.meta.url),'utf8'))),null,2));
