"""Audit transitive dependencies of Phase 515 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["ratio_saving","first_saving","spacing_budget","linear_spacing","spaced_shell_obstruction","scalar_separation","full_max","shifted_jet","scales","spaced_energy","terminal_loss","terminal_lower","valid_band","radial_gain","finite_gain","step_loss","slice_lower","mixed_det","shift_loss","bonus_slice","corrected_sum","active_diagonal","bonus_lower","normalized_gram_upper","normalized_horizontal_lower","normalized_extraMass_lower","original_source_lower","stronger_dimensions_172","normalized_upper_172","pointCheck","chord_total","count_lower_172","count_capacity_172","gram_pos_172","thin_original_gram_upper_172","original_source_corrected_lower_172","odd_large_classNumber_ne_one_172","imaginaryQuadratic_classNumber_one_discriminant_bound_172","totallyComplex_degree_two_classNumber_one_discriminant_bound_172"]:
    target = "'TenthDiscriminant.Phase515." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
