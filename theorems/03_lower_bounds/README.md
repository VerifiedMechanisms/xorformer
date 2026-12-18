# Chapter 3. Lower bounds and their limitations

> **Central question.** How many Boolean functions can a fixed budget of attention heads classify?

A degree argument rules out small head counts for individual functions, but a polynomial on the Boolean cube can always be made multilinear and hence has a representative of degree at most the input length. To go further, we can ask how many different truth tables an entire family of models can realize.

## Counting truth tables with Warren's theorem

Fix the inputs and vary the model parameters. Clearing denominators now gives one polynomial in those parameters per input. A truth table specifies the signs of all these polynomials at once. The [normal form](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md) limits the number of parameters, and Warren's theorem limits the number of sign patterns.

| Result | Proof | Contribution |
|---|---|---|
| Theorem 3.1 | [Counting lower bound](01_counting_lower_bound.md) | Bound the number of functions of head complexity at most $H$ by $2^{35n^2H}$ for $1\leq H\leq2^n$. |
| Corollary | [Typical and worst-case lower bounds](01_counting_lower_bound.md#corollary-typical-and-worst-case-lower-bounds) | Show that almost all truth tables need exponentially many heads. |

**Answer.** Almost all Boolean functions require $\Omega(2^n/n^2)$ heads. This conclusion concerns a uniformly chosen truth table. To prove a bound for a named function we still need an obstruction specific to its labels.

[Book contents](../README.md) · [Result index](../../theorems.md)
