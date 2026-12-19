"""Audit transitive dependencies of Phase 498 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["weighted_volterra","segment_step","jet_descent","top_derivative","lower_at_zero","determinant_one","gram_det","polynomial_action","jet_action","innovation_descent","tangent","section_max","radial_scalar","sectional_descent","uniform_jet","matrix_jet_bound"]:
    target = "'TenthDiscriminant.Phase498." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
