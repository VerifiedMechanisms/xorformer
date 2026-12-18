# From polynomial sign patterns to truth tables

**Sources.** Hugh E. Warren, [Lower bounds for approximation by nonlinear manifolds](https://doi.org/10.1090/S0002-9947-1968-0226281-1), Theorem 3 (1968). For the strict-sign formulation see Alon, Moran and Yehudayoff, [Sign rank versus VC dimension](https://proceedings.mlr.press/v49/alon16.pdf), Appendix C.2, Theorem 23 (2016).

## The external input

For $N$ polynomials of degree at most $d$ in $p$ real variables, with $d\geq1$ and $1\leq p\leq N$, the number of simultaneous strict sign patterns is bounded above by $(4edN/p)^p$. A parameter point at which any polynomial vanishes contributes no strict pattern.

## Applying the estimate

The [normal form](../theorems/01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md) has a bias and two affine forms per head. Fix each input, then clear positive denominators. There are $N=2^n$ polynomials, $p=1+2H(n+1)$ real parameters and degree at most $d=H+1$ in those parameters. The extra degree comes from multiplying the bias by every denominator.

For $p\gt N$ use the total number of truth tables. Zero heads yield just two constant functions. For $n\geq1$ and $1\leq H\leq2^n$ the combined upper bound is $2^{35n^2H}$. The [textbook proof](../theorems/03_lower_bounds/01_counting_lower_bound.md) derives the distributional corollary.

## What counting can tell us

Choose a truth table uniformly. The proportion covered by a fixed budget is the size of the class divided by $2^N$. This is why the counting estimate can bound the probability of a small representation. It does not tell us which individual functions lie outside the class.

For a given truth table, [Proposition 3.2](../theorems/03_lower_bounds/02_threshold_degree_certificates.md) instead fixes those labels and tests a system of linear inequalities. Its unknowns are polynomial coefficients in the input bits. The two methods answer different questions even though both start from strict signs.

[Chapter 3](../theorems/03_lower_bounds/README.md) · [Literature review](../literature_survey.md)
