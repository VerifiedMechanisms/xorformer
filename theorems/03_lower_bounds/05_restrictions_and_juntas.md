# Proposition 3.5. Restrictions and dummy variables

## Statement

Let $f$ be an $n$-bit Boolean function. Every [coordinate restriction (Definition 3.1)](../../definitions/3_01_restrictions.md) to $k\geq1$ free bits produces a function $g$ satisfying

$$ H^{\ast}(g)\leq H^{\ast}(f). $$

Equality holds when only dummy variables are removed. Permuting the coordinates, complementing every input bit simultaneously or complementing the output also preserves head complexity.

## Proof

Work at any feasible head count using [Theorem 1.4](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md). Substituting constants preserves denominator positivity on the remaining cube. The remaining slopes obey the same [admissibility rules](../../definitions/08_admissible_ratios.md) because a uniformly strict sign is preserved on any nonempty subset. This proves the restriction bound, including the empty head sum.

For the reverse direction with dummy variables, begin with any classifying score on the essential bits, or on any nonempty block containing them. Use the [atom representation of Lemma 1.1](../01_foundations_and_normal_form/01_head_to_atom_reduction.md). In each [atom](../../definitions/06_atoms.md), give each new bit weight $\rho_i=\varepsilon\gt0$ and set $m_i=0$, keeping the other parameters fixed. As $\varepsilon$ decreases to zero the new contributions to both numerator and denominator vanish. Each original denominator is positive. The scores therefore converge pointwise, hence uniformly on this finite cube, to the original score.

Its minimum absolute value is positive by strict classification. Choose a positive $\varepsilon$ giving error below half this minimum. [Lemma 1.2](../01_foundations_and_normal_form/02_atom_sum_realization.md) realizes the extended sum with the same head count. This proves equality without requiring a zero attention weight.

Permuting inputs permutes slopes. Replacing every bit by its complement reverses all slopes and preserves positivity of each denominator on the cube. Negating the score complements its labels. Each transformation preserves admissibility and is invertible. $\blacksquare$

## Consequences

A nonconstant junta costs exactly as many heads as its restriction to the essential coordinates. Constants already have cost zero by [Proposition 2.1](../02_elementary_exact_results/01_zero_head_constants.md). If a restriction is parity or its complement on $k$ bits, [Corollary 2.10](../02_elementary_exact_results/10_parity_complexity.md) forces at least $k$ heads for the original function.

## Dependencies

The proof uses the score equivalence, extraction, realization and strict signs cited above. Adapted from [Result 028, first three lemmas](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/02_complexity_measure_upper_bounds/028_restrictions_and_sign_rank.md).
