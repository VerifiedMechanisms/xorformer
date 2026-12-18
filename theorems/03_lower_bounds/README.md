# Chapter 3. Lower bounds and their limitations

> **Central question.** How can we prove that a classifier needs more heads, and how much information does threshold degree discard?

The [degree bound](../02_elementary_exact_results/07_threshold_degree_head_bound.md) examines a polynomial in the input bits. We first change perspective and count all possible classifiers. Then we return to a single truth table and look for evidence that a small classifier is impossible.

## Counting truth tables with Warren's theorem

Fix the inputs and vary the model parameters. Clearing denominators now gives one polynomial in those parameters per input. A truth table specifies the signs of all these polynomials at once. The [normal form](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md) limits the number of parameters, and Warren's theorem limits the number of sign patterns.

| Result | Proof | Contribution |
|---|---|---|
| Theorem 3.1 | [Counting lower bound](01_counting_lower_bound.md) | Bound the number of functions of head complexity at most $H$ by $2^{35n^2H}$ for $1\leq H\leq2^n$. |
| Corollary | [Typical and worst-case lower bounds](01_counting_lower_bound.md#corollary-typical-and-worst-case-lower-bounds) | Show that almost all truth tables need exponentially many heads. |

The [literature note](../../references/warren.md) separates Warren's analytic estimate from its application to attention.

## Certificates for one truth table

Evaluating every monomial at each input makes the unknown coefficients enter linearly. A distribution on inputs that cancels all signed monomials of low degree rules out any classifier of that degree. Parity offers an extreme example of this cancellation.

| Result | Proof | Contribution |
|---|---|---|
| Proposition 3.2 | [Threshold-degree certificates](02_threshold_degree_certificates.md) | Give verifiable upper and lower witnesses and work through XOR. |
| Proposition 3.3 | [Top threshold degree](03_top_threshold_degree.md) | Identify parity and its complement as the only functions of threshold degree equal to the input length. |

## Two heads leave a trace

Multiplying by two positive denominators produces a quadratic, but its terms come in two products of affine forms. That extra structure gives us a way to rule out two heads even when a quadratic with the correct signs exists.

| Result | Proof | Contribution |
|---|---|---|
| Lemma 3.4 | [Two-head denominator clearing](04_two_head_denominator_clearing.md) | Retain the factorization used in Chapter 7. |

## Restricting inputs and splitting variables

A [coordinate restriction (Definition 3.1)](../../definitions/3_01_restrictions.md) isolates a smaller cube. If its labels already require many heads, so do the original labels. Removing irrelevant coordinates costs nothing, even though an attention weight cannot be set to zero.

Alternatively, divide the variables into two blocks. Every assignment to the first block specifies a row of labels on the second. The [partition sign rank (Definition 3.2)](../../definitions/3_02_sign_rank.md) measures the minimum rank compatible with those labels. Clearing denominators limits this rank because each affine form splits into a row term and a column term.

| Result | Proof | Contribution |
|---|---|---|
| Proposition 3.5 | [Restrictions and dummy variables](05_restrictions_and_juntas.md) | Transfer a lower bound from a smaller cube and remove irrelevant inputs. |
| Theorem 3.6 | [Partition sign rank](06_partition_sign_rank.md) | Bound rank by counting outer products in the cleared score. |

**Answer.** Threshold degree never exceeds $n$, while almost all Boolean functions require $\Omega(2^n/n^2)$ heads. The two-product obstruction will give an explicit separation in [Chapter 7](../07_separations_and_certificates/README.md). First, how many heads always suffice?

[Previous chapter](../02_elementary_exact_results/README.md) · [Book contents](../README.md) · [Next chapter](../04_constructive_upper_bounds/README.md)
