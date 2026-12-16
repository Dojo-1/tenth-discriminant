import {readFileSync} from "node:fs";
import {join} from "node:path";
function preflight465(files){
  // Scoped textual contracts; deliberately not a Lean parser or a proof checker.
  const norm=s=>s.replace(/\/-([\s\S]*?)-\//g,"").replace(/--[^\n]*/g,"").replace(/\s+/g,"");
  function decl(p,kind,n){
    const s=files[p];
    if(typeof s!=="string")throw Error("missing "+p);
    const re=new RegExp("^"+kind+" "+n+"\\b","m"),m=re.exec(s);
    if(!m)throw Error("missing declaration "+n);
    const tail=s.slice(m.index+m[0].length);
    const stop=/^(?:theorem |def |private theorem |private def |end$|end [A-Z]|#print |#audit_namespace)/m.exec(tail);
    return norm(s.slice(m.index,m.index+m[0].length+(stop?stop.index:tail.length)));
  }
  const tests=[];
  function check(name,p,kind,n,fragments){
    const body=decl(p,kind,n);
    for(const f of fragments)if(!body.includes(norm(f)))throw Error(name+": missing "+f);
    tests.push(name);
  }
  const d="Phase463Aspect28Domain198.lean",f="Phase464Field198Candidate.lean",g="Phase462Aspect28Geometry.lean",a="Phase461Aspect28Lower.lean",r="Phase452RetainedResidual.lean";
  check("row inventory",d,"def","S28",["def S28 (D : Nat) : Nat := R D/28"]);
  check("radius",d,"def","radius198",["⌈(4041/10000 : Real)*fourthRoot D^3⌉₊"]);
  check("domain aspect and activation",d,"theorem","stronger_dimensions_198",["13722800 ≤ S28 D","384238404 ≤ R D","28*S28 D ≤ R D","28000004/1000000","64*radius198 D ≤ 15*S28 D"]);
  check("actual lower count",d,"theorem","count_lower_198",["(508929/1000000 : Real)*(D : Real) ≤ ((ellipsePairs D (radius198 D)).card : Real) := by","Phase458.outward_area_lower D rho hD0"]);
  check("actual capacity",d,"theorem","count_capacity_198",["2*R D+S28 D < (ellipsePairs D (radius198 D)).card","≤ 58*S28 D","count_lower_198 D hD","count_le_sharp_198 D hD"]);
  check("observable",f,"def","originalSourceValue",["integerRectangularTraceGram (ellipsePairs D (Phase463.radius198 D)) D (Phase463.S28 D) (Tuned.R D) (Phase463.S28 D)","/ comparisonScale (Tuned.R D) (Phase463.S28 D)"]);
  check("upper same chart",f,"theorem","thin_original_gram_upper_198",["unfold originalSourceValue","Phase462.normalized_original_gram_upper (ellipsePairs D (Phase463.radius198 D)) D (Tuned.R D) (Phase463.S28 D) (Phase463.radius198 D)","Phase463.normalized_upper_198 D hD"]);
  check("lower same chart",f,"theorem","original_source_corrected_lower_198",["unfold originalSourceValue","Phase461.original_source_lower D (Phase463.radius198 D) (Tuned.R D) (Phase463.S28 D)","Phase463.gram_pos_198 D hD"]);
  check("collision same observable",f,"theorem","odd_large_classNumber_ne_one_198",["Phase464.thin_original_gram_upper_198 D hD","Phase464.original_source_corrected_lower_198 D hD hsq hc","Phase461.scalar_collision_198 (Real.log D) (Phase464.originalSourceValue D)"]);
  check("intrinsic field return",f,"theorem","totallyComplex_degree_two_classNumber_one_discriminant_bound_198",["(NumberField.discr K).natAbs < (198 : Nat)^4","imaginaryQuadratic_classNumber_one_discriminant_bound_198"]);
  check("bounded CRT return",f,"theorem","canonical_radicand_le_163_via_198",["imaginaryQuadratic_large_classNumber_ne_one_198","Phase269.classNumber_ne_one_below_322_of_large"]);
  check("radial mask",g,"def","radialBase",["64 ≤ rowIndex S r ∧ rowIndex S r < 1792"]);
  check("radial inventory",g,"theorem","radial_sum_lower_462",["block_sum_lower_aspect 28 64 S R 64 1792","Phase443.radial_prefix_lower i hil"]);
  check("long inventory",g,"theorem","inv_sum_lower_462",["64*rho ≤ 15*S","block_sum_lower_aspect 28 64 S R 79 1792"]);
  check("square inventory",g,"theorem","invSq_sum_lower_462",["64*rho ≤ 15*S","block_sum_lower_aspect 28 64 S R 79 1792"]);
  check("source determinant upper",g,"theorem","normalized_original_gram_upper",["comparisonScale R S-2438/100000","normalized_penalty_lower rho R S hS hR hK hrhoS","integer_log_upper Q D R S rho n"]);
  check("actual odd residual",r,"def","rampResidual",["((valuationWeight R S p : Real)-uniformValuationLower R S p)*Real.log p"]);
  check("corrected mass",r,"def","correctedMass",["rawPrimeMassLower R S FirstEnderInterval.tailBudget+2*small35Mass R S+2*rampResidual R S"]);
  check("joint source decomposition",a,"theorem","joint_log_split",["jointBinaryGramExponent_eq_old_add R S","jointOddMass_eq_enhanced_plus_ten R S hR","Phase262.enhancedOddMass_eq_old_plus R S"]);
  check("one lower divisor",a,"theorem","original_source_lower",["joint_selection_log_of_pos D rho R S","rw [joint_log_split R S (by omega)] at hsource","Phase452.correctedMass_le_exactOdd R S","unfold Phase452.correctedMass at hscaled"]);
  check("column capacity coefficient",a,"def","columnFloor",["reciprocalLayers p/58-14/1000000000"]);
  check("scalar endpoint",a,"theorem","scalar_collision_198",["21153/1000 ≤ u","(89/112 : Real)*u-10435/10000-2438/100000","(999997/1000000 : Real)*u-5933/1000+9189/100000+22793/100000+693147/4000000+1681/100000+1243/100000 ≤ x"]);
  return tests;
}
function audit465(files){
 const passed=preflight465(files);
 const f="Phase464Field198Candidate.lean",d="Phase463Aspect28Domain198.lean",g="Phase462Aspect28Geometry.lean",a="Phase461Aspect28Lower.lean",r="Phase452RetainedResidual.lean";
 const mutations=[
 ["old row inventory",d,"def S28 (D : Nat) : Nat := R D/28","def S28 (D : Nat) : Nat := R D/25","row inventory"],
 ["old radius",d,"⌈(4041/10000 : Real)*fourthRoot D^3⌉₊","⌈(81/200 : Real)*fourthRoot D^3⌉₊","radius"],
 ["wrong upper radius",f,"Phase462.normalized_original_gram_upper\n    (ellipsePairs D (Phase463.radius198 D))","Phase462.normalized_original_gram_upper\n    (ellipsePairs D (Tuned.radius200 D))","upper same chart"],
 ["wrong lower row inventory",f,"(Tuned.R D) (Phase463.S28 D) hsq hc","(Tuned.R D) (Tuned.S D) hsq hc","lower same chart"],
 ["wrong denominator",f,"comparisonScale (Tuned.R D) (Phase463.S28 D)","comparisonScale (Tuned.R D) (Tuned.S D)","observable"],
 ["old mask",g,"rowIndex S r < 1792","rowIndex S r < 1600","radial mask"],
 ["old long start",g,"block_sum_lower_aspect 28 64 S R 79 1792","block_sum_lower_aspect 28 64 S R 77 1792","long inventory"],
 ["full valuation credited",r,"((valuationWeight R S p : Real)-uniformValuationLower R S p)*Real.log p","(valuationWeight R S p : Real)*Real.log p","actual odd residual"],
 ["old column capacity",a,"reciprocalLayers p/58-14/1000000000","reciprocalLayers p/53-14/1000000000","column capacity coefficient"],
 ["bypass scalar contradiction",f,"Phase461.scalar_collision_198 (Real.log D) (Phase464.originalSourceValue D)","False.elim (by contradiction)","collision same observable"],
 ["weaken narrow lower guard",d,"508929/1000000","5089/10000","actual lower count"]
 ];
 const rejected=[];
 for(const [name,p,old,replacement,expected] of mutations){
   if(!files[p].includes(old))throw Error("mutation site absent "+name);
   const v={...files,[p]:files[p].replace(old,replacement)};
   let reason=null;
   try{preflight465(v)}catch(e){reason=String(e.message).split(":")[0]}
   if(reason!==expected)throw Error("unexpected mutation result "+name+": "+reason+" (expected "+expected+")");
   rejected.push({name,contract:reason});
 }
 return {checks:passed,rejected,scope:"Scoped textual source contracts and single-site negative controls; no elaboration, proof, or universal mathematical validation."};
}
const root=process.argv[2]??".";
const files=Object.fromEntries(["Phase452RetainedResidual.lean","Phase461Aspect28Lower.lean","Phase462Aspect28Geometry.lean","Phase463Aspect28Domain198.lean","Phase464Field198Candidate.lean"].map(p=>[p,readFileSync(join(root,"lean","TenthDiscriminant",p),"utf8")]));
console.log(JSON.stringify(audit465(files),null,2));
