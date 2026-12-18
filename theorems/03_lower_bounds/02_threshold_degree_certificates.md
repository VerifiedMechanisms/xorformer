# Proposition 3.2. Certificates for threshold degree

## Statement

Fix an $n$-bit Boolean function $f$ with $n\geq1$ and let $0\leq d\leq n$ be an integer. Put $y(x)=2f(x)-1$. Use one row per input and one column per subset $S$ of at most $d$ coordinates. Define

$$ A_d[x,S]=y(x)\prod_{i\in S}(1-2x_i). $$

The empty product is one. Exactly one of the following certificates exists.

- **Upper bound.** A real coefficient vector $a$ satisfies $A_da\geq\mathbf 1$. This is equivalent to $\deg_{\pm}(f)\leq d$.
- **Lower bound.** A probability vector $\lambda$ on the inputs satisfies $A_d^\top\lambda=0$. This is equivalent to $\deg_{\pm}(f)\gt d$.

## Proof

Changing to sign coordinates preserves degree, and a squared sign equals one. Thus the columns before multiplication by the labels span all polynomial evaluations of degree at most $d$. A strict sign representation gives a positive minimum signed value on the finite cube. Dividing its coefficients by that minimum gives the upper certificate. Conversely, the inequalities imply strict signs.

If both certificates existed, we would have

$$ 1\leq\lambda^\top A_da=(A_d^\top\lambda)^\top a=0. $$

To see that one exists, take the convex hull of the rows. If it contains the origin, the convex weights give the lower certificate. Otherwise choose a point $v$ of minimum Euclidean norm in this compact hull. For every row $r$, the squared norm along the segment from $v$ to $r$ has nonnegative right derivative at zero. Thus

$$ \langle r,v\rangle\geq\langle v,v\rangle\gt0. $$

Taking $a=v/\langle v,v\rangle$ gives the upper certificate. $\blacksquare$

## Worked example. Two-bit XOR

At degree one, equal weights on the four inputs cancel the signed constant column and both signed coordinate columns. At degree two the single monomial $-(1-2x_1)(1-2x_2)$ gives the target signs with margin one. The two certificates prove threshold degree two. [Theorem 2.7](../02_elementary_exact_results/07_threshold_degree_head_bound.md) now excludes one head.

## Computing the degree

Feasibility is monotone in $d$. Use binary search between zero and the bound $n$ from [Lemma 2.6](../02_elementary_exact_results/06_boolean_polynomial_interpolation.md). At the first feasible degree, retain the polynomial and, for a positive degree, a lower certificate for the preceding degree. The linear program has $2^n$ inequalities and $\sum_{k=0}^d\binom nk$ coefficient variables. This is practical chiefly for small truth tables.

The [threshold-degree solver](https://github.com/VerifiedMechanisms/xorformer/tree/17c959e6f234dce1a613aa3670839f0f9610c5dd/experiments/threshold-degree) distinguishes numerical answers from independently checked integer witnesses. Scale a nonzero nonnegative integer lower witness by the reciprocal of its sum to obtain the probability vector above.

## Dependencies

[Strict sign representation](../../definitions/13_strict_sign_representation.md) and [threshold degree](../../definitions/14_threshold_degree.md) suffice for the equivalence. The example and search also use the two results cited above.
