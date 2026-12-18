# Theorem 4.4. One head per change along a positive projection

## Statement

Suppose an $n$-bit Boolean function $f$ factors through a [positive weighted statistic (Definition 4.1)](../../definitions/15_positive_weighted_statistics.md) $t$, with $n\geq1$. The [change counts (Definition 4.3)](../../definitions/4_03_projection_changes.md) satisfy

$$ H^{\ast}(f)\leq C_t(f),\qquad H^{\ast}(f)\leq C_{+}(f)\leq M_{+}(f)-1. $$

## Proof

Write $f=F\circ t$. Let $J$ consist of the indices where the label changes in the ordered list of attained values. If $J$ is empty, the labels are constant and [Proposition 2.1](../02_elementary_exact_results/01_zero_head_constants.md) applies.

Otherwise put $k=\lvert J\rvert$. Choose $a_j$ strictly between $\tau_{j-1}$ and $\tau_j$ for every $j\in J$, and set

$$ P(z)=(2F(\tau_0)-1)\prod_{j\in J}(a_j-z). $$

At the first level all factors are positive. Exactly one factor flips sign across each selected gap, and no factor vanishes at an attained value. Thus $P(t(x))$ has the required strict signs.

Choose distinct positive shifts $r_1,\ldots,r_k$. The [partial-fraction lemma in Theorem 2.9](../02_elementary_exact_results/09_exact_symmetric_head_complexity.md#partial-fractions-for-shifted-reciprocals) applies to any polynomial of degree at most $k$. Applying it before substituting the statistic gives

$$ \frac{P(z)}{\prod_{i=1}^k(z+r_i)}=c+\sum_{i=1}^k\frac{b_i}{z+r_i}. $$

At $z=t(x)$ the denominator on the left is positive. On the right every denominator has strictly positive slopes and positive intercept, so every ratio is [admissible](../../definitions/08_admissible_ratios.md). [Theorem 1.4](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md) realizes the sum with $k$ heads.

Minimizing gives the first inequality involving $C_{+}$. Take a statistic with the smallest possible image, which exists by [Corollary 4.3](03_universal_head_bound.md). It has only $M_{+}(f)-1$ adjacent gaps. $\blacksquare$

## Example. The heavier bit

For $t(x)=x_1+2x_2$, the levels $0,1,2,3$ have labels $0,0,1,1$ for $f(x)=x_2$. Interpolating arbitrary scores on those four levels would give three heads. A single ratio $(t(x)-3/2)/(t(x)+1)$ already has the desired signs.

## Dependencies

The proof uses the normal form, zero-head characterization, partial-fraction identity and existence of a minimizing [positive image](../../definitions/16_positive_image_complexity.md) cited above. Adapted from [Result 013 on positive projections](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/01_foundations_and_normal_form/013_positive_projection_sign_changes.md).
