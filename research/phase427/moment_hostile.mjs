// Exact integer hostile moment matrix (scale 5). Synthetic, not zeta data.
const M=[[5,3,3,0],[3,5,0,3],[3,0,5,3],[0,3,3,5]],v=[1,-1,-1,1];
const mv=M.map(row=>row.reduce((a,x,j)=>a+x*v[j],0));
const q=v.reduce((a,x,j)=>a+x*mv[j],0);
const starDet=5*(25-9-9);
if(q!==-4||mv.some((x,i)=>x!==-v[i])||starDet!==35)throw Error("control failure");
console.log(JSON.stringify({M,v,mv,q,scale:5,starDeterminantScaled:starDet},null,2));
