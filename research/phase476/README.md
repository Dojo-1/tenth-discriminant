# Phases 476–477

Phase476PrimeTail.lean uses the injection (p,i) ↦ (p mod 210,p−i)
for 0 ≤ i < 210. The second coordinate is at least 9792 and uniquely
determines p given its residue and the shift range. The proof relaxes
the lower endpoint to 9791 to reuse the Phase 475 budget.

Theorem budget_gain uses the literal FirstEnderInterval.tailBudget and
the **unclipped** old tail. The new lower bound permits clipping.
The coefficient of a reduction in the budget is R(R−1)(S+(R−2)/3).
The gain is at least 0.008075 times R²S when S ≥ 10000 and
28S ≤ R ≤ 10000S. This can be added to a lower bound obtained from
the old raw tail plus any separately certified small-prime estimate
bounded above by smallOddValuationMass.

Run python3 research/phase476/gain.py for exact comparisons at four
sample dimensions. These are arithmetic probes only. The upper bound,
dimension hypotheses and field certificate still need checking for
any proposed smaller discriminant cutoff.
