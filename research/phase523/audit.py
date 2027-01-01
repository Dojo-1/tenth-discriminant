"""Audit transitive dependencies of Phase 523 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in "pointCheck chord_total count_capacity_872000000 stronger_dimensions_872000000 normalized_upper_872000000 ceiling original_source_corrected_lower_872000000 scalar_separation odd_large_classNumber_ne_one_872000000 imaginaryQuadratic_large_classNumber_ne_one_872000000 imaginaryQuadratic_classNumber_one_discriminant_bound_872000000 totallyComplex_degree_two_classNumber_one_discriminant_bound_872000000".split():
    target = "'TenthDiscriminant.Phase523." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
