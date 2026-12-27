# A lower bound for interactions between distinct jet chains

This is an analytical argument with exact integer examples. Only the finite projection inequality and chain-label claim are submitted for Lean checking here.

## The statistic

Use the Phase 512 domain with D ≥ 176⁴, S = floor(D/112), m = S − 1 and ρ = ceil(0.402780 D^(3/4)). These matrices are defined without assuming a class-number-one field exists. Take s = 0 and r = m + 2S + jg for integers j ≥ 0 with jg < 2S, where g ≥ 1 is an integer spacing. There are N = ceil(2S/g) rows in section one. Each is a distinct chain labeled by r − s and its jet transformation is the identity since t = 0 is the only term.

Let G be the correlation matrix of these rows, obtained by normalizing each feature vector to unit Euclidean norm. We study E = (1/N) ∑ᵢ ∑ⱼ≠ᵢ |Gᵢⱼ|². This tests uniform square summability across other chain labels as the matrices grow. It does not test correlations between different discriminants or a fixed pair of labels.

## Common projection

The definitions in TraceGram, GramMatrix, IntegerTraceGram and LatticeEllipse give real and imaginary features of (r descending h) z^(r−h), for 0 ≤ h ≤ m and z = x + i√D y with integer x,y and |z| ≤ ρ. The common trace factor two cancels under normalization.

At each point, stepping down one derivative multiplies the magnitude by at most q = ρ/(2S+1). The top derivative therefore accounts for at least 1−q² of the total squared norm. Take L = bit_length(D), Δ = ceil(ρ² L/S), and project to the top derivative at points with |z|² > ρ²−Δ. Each excluded point contributes at most (1−Δ/ρ²)^(2S) ≤ exp(−2L) ≤ D⁻² times the top energy at (ρ,0), since r−m ≥ 2S. If Δ exceeds ρ² there are no excluded points. There are at most D points by the ellipse upper bound. Thus each unit row projects with squared norm at least α = (1−q²)(1−1/D).

If H points remain, this projection has K = 2H real coordinates. For the matrix V of unit rows the sum of squared entries of V Vᵀ equals that of Vᵀ V. Restricting the latter to the K chosen diagonal positions and applying Cauchy–Schwarz gives

    E ≥ α² N / (2H) − 1.

The script shell.py computes these quantities using integer roots and fractions. For D = 176⁴ and g = 176 it gives H = 1,592, N = 97,354 and E ≥ 28. This is a lower bound on a sum of squares per row averaged over rows, not a correlation coefficient.

## Growth and limitations

For each of O(D^(1/4)) ordinates, the nonnegative abscissae in the shell occupy an interval of length at most √Δ. Counting both signs gives H = O(D^(1/2) √log D). Since q tends to zero, E grows without bound for g = ceil(D^(1/4)), at least on the order of D^(1/4)/√log D. In particular no dimension-independent summable majorant in the chain distance can control all these squared correlations. Even rows spaced increasingly far apart share too few effective coordinates.

This does not contradict factorial decay for the rescaled change of basis within a single chain. It does not rule out other weights, cancellation of signed terms, or summability for sparser families. It does not improve the cutoff by itself.
