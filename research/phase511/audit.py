"""Audit transitive dependencies of Phase 511 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["scales","shifted_max","shifted_jet","mixed_det","shift_loss","bonus_slice","corrected_sum","active_diagonal","bonus_lower","normalized_gram_upper","normalized_horizontal_lower","normalized_extraMass_lower","original_source_lower","stronger_dimensions_177","normalized_upper_177","pointCheck","chord_total","count_lower_177","count_capacity_177","gram_pos_177","thin_original_gram_upper_177","original_source_corrected_lower_177","odd_large_classNumber_ne_one_177","imaginaryQuadratic_classNumber_one_discriminant_bound_177","totallyComplex_degree_two_classNumber_one_discriminant_bound_177"]:
    target = "'TenthDiscriminant.Phase511." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
