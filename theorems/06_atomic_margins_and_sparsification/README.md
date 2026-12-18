# Chapter 6. Atomic margins and sparsification

> **Central question.** When can a large sum of one-head contributions be compressed while preserving every Boolean label?

The normal form identifies attention heads with admissible atoms. This chapter uses that description to compress a score whose normalized atomic contributions have a sufficiently large margin. A finite convex combination can be replaced by a short sample of its atoms. The sampled score approximates the original values, and the retained positive margin makes its classification exact on the entire Boolean cube.

The relevant quantity is the ratio between the total atomic scale and the margin. For example, multiplying a score and its bias by ten multiplies both quantities by ten, leaving the ratio unchanged. Rescaling alone cannot improve the bound.

## Normalization and the margin certificate

An [output-normalized atomic margin certificate (Definition 6.1)](../../definitions/6_01_atomic_margins.md) separates the size of a score from the distribution of its contributions. Bounding each atom on the cube makes a single random draw useful for estimation.

For a Boolean function $f$, write $y_x=2f(x)-1$. A certificate has the form

$$ u=\sum_{j\in J}p_j a_j,\qquad \lVert a_j\rVert_{\infty}\leq1,\qquad p_j\geq0,\qquad \sum_{j\in J}p_j=1,\qquad y_x\bigl(c+\Lambda u(x)\bigr)\geq\gamma\gt0. $$

The weights form a finite probability distribution. The condition number $\kappa_{\mathrm{atom}}(f)$ is the infimum of $\Lambda/\gamma$ over all such certificates. The full definition specifies the global bias, admissibility, and the convention for an empty feasible set.

## Sampling a shorter exact classifier

We now have a normalized score and a positive margin. The remaining task is to approximate all its values simultaneously. At a fixed input, an average of independently sampled atom values concentrates around the convex combination. A union bound over the $2^n$ inputs turns this into a uniform approximation. Choosing the error below the margin then preserves every label.

| Result | Proof | Contribution |
|---|---|---|
| Theorem 6.1 | [Atomic-margin sparsification](01_atomic_margin_sparsification.md) | A certificate yields an exact Boolean classifier with at most $\lceil32(n+1)(\Lambda/\gamma)^2\rceil$ heads. For nonconstant functions, $H^{\ast}(f)\leq33(n+1)\kappa_{\mathrm{atom}}(f)^2$. |

The proof makes two points explicit. First, sampling preserves a positive margin even though it need not preserve the original score values exactly. Second, the condition-number bound does not assume that the defining infimum is attained.

## Reading and using the bound

The head count depends on the ambient input count and the certificate ratio, with no dependence on the number of atoms in the starting mixture. The theorem is useful when this bound is smaller than the available representation. It does not assert that every representation can be shortened by the same amount.

The proof file also explains how any nonconstant function obtains a finite certificate, why its condition ratio is at least one, and how a fixed denominator turns the search for a normalized affine numerator into a linear program. A verified finite decomposition supplies an upper bound on head complexity. Failure of a search to find a favorable certificate supplies no lower bound.

## Dependencies and source

Read [Theorem 1.4. Exact linear-fractional normal form](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md) for the conversion between atoms and heads, and [Corollary 4.3. Universal head bound](../04_constructive_upper_bounds/03_universal_head_bound.md) for existence of a finite representation.

This chapter develops [autoresearch Result 195](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/02_complexity_measure_upper_bounds/195_atomic_margin_sparsification.md). The sampling proof expands the finite-sampling method recorded in that source. Its later [constant refinement](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/artifacts/theorem-subsumption/atomic-margin-refinement.md) and [further strengthening report](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/artifacts/theorem-subsumption/atomic-strengthenings.md) provide additional results.

**Answer.** Sampling shortens a representation whenever the margin bound costs fewer heads than the original sum. The next chapter examines separations and certificates that distinguish these upper bounds from exact characterizations.

[Previous chapter](../05_composition_and_structured_families/README.md) · [Book contents](../README.md) · [Next chapter](../07_separations_and_certificates/README.md)
