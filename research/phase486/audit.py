"""Require all thirteen Lean endpoints and exactly the allowed axioms, including wrapped output."""
import re
import sys
from pathlib import Path

def check(log):
    for name in ("totallyComplex_degree_two_classNumber_one_discriminant_bound_37616",
                 "totallyComplex_degree_two_classNumber_one_discriminant_bound_37620",
                 "totallyComplex_degree_two_classNumber_one_discriminant_bound_37628",
                 "totallyComplex_degree_two_classNumber_one_discriminant_bound_194",
                 "totallyComplex_degree_two_classNumber_one_discriminant_bound_37692",
                 "totallyComplex_degree_two_classNumber_one_discriminant_bound_37710",
                 "totallyComplex_degree_two_classNumber_one_discriminant_bound_37730",
                 "totallyComplex_degree_two_classNumber_one_discriminant_bound_37744",
                 "totallyComplex_degree_two_classNumber_one_discriminant_bound_37770",
                 "totallyComplex_degree_two_classNumber_one_discriminant_bound_37800",
                 "totallyComplex_degree_two_classNumber_one_discriminant_bound_38000",
                 "totallyComplex_degree_two_classNumber_one_discriminant_bound_195",
                 "field_discriminant_abs_le_163_via_195"):
        target = "'TenthDiscriminant.Threshold195." + name + "'"
        matches = re.findall(re.escape(target) + r" depends on axioms:\s*\[([^\]]*)\]", log)
        if len(matches) != 1 or sorted(x.strip() for x in matches[0].split(",")) != [
                "Classical.choice", "Quot.sound", "propext"]:
            raise ValueError((target, matches))
        print("AXIOMS_OK", target)

if __name__ == "__main__":
    check(Path(sys.argv[1]).read_text())
