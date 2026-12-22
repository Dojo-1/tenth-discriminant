"""Audit transitive dependencies of Phase 503 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["stronger_dimensions_190","normalized_upper_190","pointCheck","chord_total","count_capacity_190","gram_pos_190","thin_original_gram_upper_190","original_source_corrected_lower_190","odd_large_classNumber_ne_one_190","imaginaryQuadratic_classNumber_one_discriminant_bound_190","totallyComplex_degree_two_classNumber_one_discriminant_bound_190"]:
    target = "'TenthDiscriminant.Phase504." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
