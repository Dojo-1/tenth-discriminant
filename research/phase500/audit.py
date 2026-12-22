"""Audit transitive dependencies of Phase 500 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["telescope","prefix_sum","full_slice","exact_credit","gain_lower","normalized_gram_upper"]:
    target = "'TenthDiscriminant.Phase500." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
