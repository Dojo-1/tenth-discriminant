"""Audit transitive dependencies of Phase 521 endpoints."""
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text(encoding="utf-8")
allowed = {"Classical.choice", "propext", "Quot.sound"}
for name in ["border_det","affine","psd","split_det","one_column","restore","diagonal_cost","transport","ellipse_det","restore_power","graded_bound","scale_floor","graded_jet","budget"]:
    target = "'TenthDiscriminant.Phase521." + name + "'"
    matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if len(matches) != 1 or not set(x.strip() for x in matches[0].split(",")) <= allowed:
        raise ValueError((target, matches))
    print("AXIOMS_OK", target)
