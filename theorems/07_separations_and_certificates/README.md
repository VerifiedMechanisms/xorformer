# Chapter 7. Separations, certificates, and open problems

> **Central question.** Can two Boolean functions have the same threshold degree but require different numbers of heads?

Two-bit parity has threshold degree two and needs exactly two heads by [Corollary 2.10](../02_elementary_exact_results/10_parity_complexity.md). To find a different head count at the same degree, we need an obstruction that survives the choice of sign polynomial.

## A quadratic with a rank obstruction

The [separation example (Definition 7.1)](../../definitions/22_separation_example.md) splits ten bits into two blocks of five signs. Its defining quadratic gives the upper bound on degree. A checkerboard excludes degree one.

The [mixed antipodal difference (Definition 7.2)](../../definitions/23_mixed_antipodal_difference.md) cancels terms depending on just one block. Each affine product contributes at most two rank-one terms to what remains. Thus the [two-product form](../03_lower_bounds/04_two_head_denominator_clearing.md) forces rank at most four. Five choices of the second block force a strictly diagonally dominant matrix of rank five for *every* polynomial of that form with the target signs.

| Result | Proof | Contribution |
|---|---|---|
| Lemma 7.1 | [Degree of the example](01_threshold_degree_of_the_separation_example.md) | Prove nonvanishing and exact threshold degree two. |
| Lemma 7.2 | [Mixed-rank bound](02_mixed_rank_bound_for_two_affine_products.md) | Extract the rank constraint from two affine products. |
| Theorem 7.3 | [Strict separation](03_strict_threshold_degree_separation.md) | Force incompatible ranks and compare with parity. |

## What the certificates establish

The example has $\deg_{\pm}(f_{10})=2$ and $H^{\ast}(f_{10})\geq3$. This answers the question affirmatively. A [degree certificate](../03_lower_bounds/02_threshold_degree_certificates.md) can verify the first statement. The second uses the stronger factorization constraint.

We can even compare functions on the same ten-bit cube. Let $g(x)=x_1\oplus x_2$ and ignore the other eight bits. [Proposition 3.5](../03_lower_bounds/05_restrictions_and_juntas.md) keeps its cost at two heads. A quadratic for XOR still works, and fixing the eight unused bits rules out a linear separator. Thus $g$ and $f_{10}$ have the same input length and threshold degree, yet their head counts differ.

**Question left by this proof.** Is the lower bound of three attained? A three-head construction would have to supply admissible coefficients with the correct strict signs on all 1,024 inputs. Failure to find such coefficients numerically would leave the question undecided. This is a limit of the argument here, without a claim about the status of later research.

[Previous chapter](../06_atomic_margins_and_sparsification/README.md) · [Book contents](../README.md) · [Result index](../../theorems.md)
