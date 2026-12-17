from fractions import Fraction as F
import json

old = F(9210440367148,10**12)/10000 + F(99995001,10**12)
new = F(41,171325)
lower = F(9999,10000)*F(10332,1000)*(F(1021,10**6)-new)
assert old >= F(1021,10**6) and lower >= F(8075,10**6)
rows = []
for k in (195,196,197,198):
    D = k**4
    R = D//4
    S = R//28
    assert 10000 <= S and 28*S <= R <= 10000*S
    coefficient = (2*S-1)*F(R*(R-1),2) + F(R*(R-1)*(2*R-1),6)
    assert coefficient == R*(R-1)*(S+F(R-2,3))
    gain = (old-new)*coefficient/(R*R*S)
    assert gain >= lower
    rows.append(dict(k=k,R=R,S=S,gain=str(gain),decimal=round(float(gain),12)))
print(json.dumps(dict(old=str(old),new=str(new),uniform_lower=str(lower),rows=rows),indent=2))
