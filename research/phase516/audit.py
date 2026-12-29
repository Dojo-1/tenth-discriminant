"""Audit transitive dependencies of Phase 516 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["derivative_tail","excluded_mass","shell_mass","energy_from_decay","pointCheck","chord_total","count_lower_873600000","gram_pos_873600000","normalized_upper_873600000","thin_original_gram_upper_873600000","original_source_corrected_lower_873600000","scalar_separation","odd_large_classNumber_ne_one_873600000","imaginaryQuadratic_large_classNumber_ne_one_873600000","imaginaryQuadratic_classNumber_one_discriminant_bound_873600000","totallyComplex_degree_two_classNumber_one_discriminant_bound_873600000"]:
    target = "'TenthDiscriminant.Phase516." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
