"""Audit transitive dependencies of Phase 502 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["radial_row","radial_gain","normalized_gram_upper","stronger_dimensions_192","normalized_upper_192","pointCheck","chord_total","count_capacity_192","gram_pos_192","thin_original_gram_upper_192","original_source_corrected_lower_192","odd_large_classNumber_ne_one_192","imaginaryQuadratic_classNumber_one_discriminant_bound_192","totallyComplex_degree_two_classNumber_one_discriminant_bound_192"]:
    target = "'TenthDiscriminant.Phase502." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
