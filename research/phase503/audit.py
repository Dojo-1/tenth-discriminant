"""Audit transitive dependencies of Phase 503 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["stronger_dimensions_191","normalized_upper_191","pointCheck","chord_total","count_capacity_191","gram_pos_191","thin_original_gram_upper_191","original_source_corrected_lower_191","odd_large_classNumber_ne_one_191","imaginaryQuadratic_classNumber_one_discriminant_bound_191","totallyComplex_degree_two_classNumber_one_discriminant_bound_191"]:
    target = "'TenthDiscriminant.Phase503." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
