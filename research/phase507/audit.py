"""Audit transitive dependencies of Phase 507 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["radial_gain","normalized_gram_upper","normalized_horizontal_lower","normalized_extraMass_lower","original_source_lower","stronger_dimensions_181","normalized_upper_181","pointCheck","chord_total","count_lower_181","count_capacity_181","gram_pos_181","thin_original_gram_upper_181","original_source_corrected_lower_181","odd_large_classNumber_ne_one_181","imaginaryQuadratic_classNumber_one_discriminant_bound_181","totallyComplex_degree_two_classNumber_one_discriminant_bound_181"]:
    target = "'TenthDiscriminant.Phase507." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
