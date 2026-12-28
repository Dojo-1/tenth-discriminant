"""Audit transitive dependencies of Phase 514 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["scalar_separation","shell_obstruction","recurring_shell_not_summable","rotation","orthogonal","binomial","improve","full_max","eval_coeff","top_derivative","shifted_jet","scales","off_diagonal_energy","spaced_energy","terminal_loss","terminal_lower","valid_band","radial_gain","finite_gain","step_loss","slice_lower","mixed_det","shift_loss","bonus_slice","corrected_sum","active_diagonal","bonus_lower","normalized_gram_upper","normalized_horizontal_lower","normalized_extraMass_lower","original_source_lower","stronger_dimensions_173","normalized_upper_173","pointCheck","chord_total","count_lower_173","count_capacity_173","gram_pos_173","thin_original_gram_upper_173","original_source_corrected_lower_173","odd_large_classNumber_ne_one_173","imaginaryQuadratic_classNumber_one_discriminant_bound_173","totallyComplex_degree_two_classNumber_one_discriminant_bound_173"]:
    target = "'TenthDiscriminant.Phase514." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
