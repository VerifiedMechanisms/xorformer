# Proposition 5.1. Shared projection closure

## Statement

Let $n\geq1$ and $m\geq0$ be integers. Fix a [positive weighted statistic (Definition 4.1)](../../definitions/15_positive_weighted_statistics.md)

$$ t(x)=\sum_{i=1}^{n}\lambda_i x_i, \qquad \lambda_i\gt0, $$

whose image has $M$ distinct values. Suppose Boolean functions $f_1,\ldots,f_m$ factor through this same statistic, with

$$ f_j(x)=F_j(t(x)), \qquad F_j:\mathrm{Im}(t)\to\lbrace0,1\rbrace. $$

For any Boolean operation $G:\lbrace0,1\rbrace^m\to\lbrace0,1\rbrace$, define

$$ g(x)=G(f_1(x),\ldots,f_m(x)). $$

Then $g$ also factors through $t$, and its [projection change count (Definition 4.3)](../../definitions/4_03_projection_changes.md) gives

$$ H^{\ast}(g)\leq C_t(g)\leq\min\left\lbrace M-1,\sum_{j=1}^{m}C_t(f_j)\right\rbrace. $$

## Proof

Define the Boolean profile $F$ on the image of $t$ by

$$ F(\tau)=G(F_1(\tau),\ldots,F_m(\tau)). $$

Then $g(x)=F(t(x))$. The [positive-projection sign-change bound (Theorem 4.4)](../04_constructive_upper_bounds/04_positive_projection_sign_changes.md) therefore gives $H^{\ast}(g)\leq C_t(g)$.

Write the image in increasing order as $\tau_0\lt\cdots\lt\tau_{M-1}$. If $F$ changes between two adjacent levels, the vectors of feature values at those levels must differ. At least one profile $F_j$ must therefore change there. The set of changes of $F$ is contained in the union of the feature change sets, so

$$ C_t(g)\leq\sum_{j=1}^{m}C_t(f_j). $$

There are only $M-1$ adjacent cuts, giving the other bound $C_t(g)\leq M-1$. If $m=0$, the Boolean operation has a single possible input, the empty tuple. Its output is constant, both change counts are zero, and Theorem 4.4 supplies the zero-head bound. $\blacksquare$

## Worked example. Two thresholds on one statistic

Choose real cut values $a\lt b$ and features

$$ f_1(x)=\mathbf{1}[t(x)\geq a], \qquad f_2(x)=\mathbf{1}[t(x)\geq b]. $$

Each profile has at most one change. Their XOR is the interval predicate $\mathbf{1}[a\leq t(x)\lt b]$, whose change count is at most two. Proposition 5.1 therefore constructs it with at most two heads. If a cut lies outside the attained levels, a feature can be constant and the actual change count may be smaller.

The same proposition applies to conjunction, disjunction, and every other Boolean operation on the two features. The bound uses their changes along the common statistic; it does not require separate model realizations of the feature indicators.

## Dependencies

**Definitions**

- [Definition 1.5. Head complexity](../../definitions/05_head_complexity.md).
- [Definition 4.1. Positive weighted statistics](../../definitions/15_positive_weighted_statistics.md).
- [Definition 4.3. Projection changes](../../definitions/4_03_projection_changes.md).

**Results**

- [Theorem 4.4. Positive-projection sign-change bound](../04_constructive_upper_bounds/04_positive_projection_sign_changes.md).

## Source

This proposition reorganizes [autoresearch result 033, Shared Projection Boolean Closure](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/02_complexity_measure_upper_bounds/033_shared_projection_closure.md). The two upper bounds are combined by taking their minimum, and the empty-feature case is stated explicitly.
