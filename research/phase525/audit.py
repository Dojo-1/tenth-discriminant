"""Audit transitive dependencies of Phase 525 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in "normalized_extraMass_lower normalized_horizontal_lower original_source_lower budget assembly credit pointCheck chord_total count_capacity_837000000 stronger_dimensions_837000000 normalized_upper_837000000 ceiling original_source_corrected_lower_837000000 scalar_separation odd_large_classNumber_ne_one_837000000 imaginaryQuadratic_large_classNumber_ne_one_837000000 imaginaryQuadratic_classNumber_one_discriminant_bound_837000000 totallyComplex_degree_two_classNumber_one_discriminant_bound_837000000".split():
    target = "'TenthDiscriminant.Phase525." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
