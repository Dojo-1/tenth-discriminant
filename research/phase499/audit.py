"""Audit transitive dependencies of Phase 499 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["diagonal","mixed_det","active_diagonal","inactive_diagonal","integer_log_upper","section_valid","twelve_sections","relative_square","corrected_sum"]:
    target = "'TenthDiscriminant.Phase499." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
