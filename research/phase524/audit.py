"""Audit transitive dependencies of Phase 524 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in "normalized_extraMass_lower normalized_horizontal_lower original_source_lower pointCheck chord_total count_capacity_841000000 stronger_dimensions_841000000 normalized_upper_841000000 ceiling original_source_corrected_lower_841000000 scalar_separation odd_large_classNumber_ne_one_841000000 imaginaryQuadratic_large_classNumber_ne_one_841000000 imaginaryQuadratic_classNumber_one_discriminant_bound_841000000 totallyComplex_degree_two_classNumber_one_discriminant_bound_841000000".split():
    target = "'TenthDiscriminant.Phase524." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
