"""Audit transitive dependencies of Phase 501 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["original_source_lower","stronger_dimensions_193","normalized_upper_193","pointCheck","chord_total","count_capacity_193","gram_pos_193","thin_original_gram_upper_193","original_source_corrected_lower_193","odd_large_classNumber_ne_one_193","imaginaryQuadratic_classNumber_one_discriminant_bound_193","totallyComplex_degree_two_classNumber_one_discriminant_bound_193"]:
    target = "'TenthDiscriminant.Phase501." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
