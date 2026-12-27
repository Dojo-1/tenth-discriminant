"""Audit transitive dependencies of Phase 512 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["projection_energy","scales","preserved_labels","finite_gain","step_loss","slice_lower","mixed_det","shift_loss","bonus_slice","corrected_sum","active_diagonal","bonus_lower","normalized_gram_upper","normalized_horizontal_lower","normalized_extraMass_lower","original_source_lower","stronger_dimensions_176","normalized_upper_176","pointCheck","chord_total","count_lower_176","count_capacity_176","gram_pos_176","thin_original_gram_upper_176","original_source_corrected_lower_176","odd_large_classNumber_ne_one_176","imaginaryQuadratic_classNumber_one_discriminant_bound_176","totallyComplex_degree_two_classNumber_one_discriminant_bound_176"]:
    target = "'TenthDiscriminant.Phase512." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
