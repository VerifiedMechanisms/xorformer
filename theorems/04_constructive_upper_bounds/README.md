# Chapter 4. Constructive upper bounds

> **Central question.** How can we turn a one-dimensional description of a Boolean function into attention heads?

A [positive weighted statistic (Definition 4.1)](../../definitions/15_positive_weighted_statistics.md) sends each input to a weighted sum of its bits. If inputs with equal sums have equal labels, we only have to classify the distinct sums. [Positive-image complexity (Definition 4.2)](../../definitions/16_positive_image_complexity.md) asks how few levels suffice.

## Prescribing scores on every level

On $M$ distinct levels, a constant and $M-1$ shifted reciprocals form a basis. A linear combination can therefore match any prescribed real values. Unit weights recover Hamming weight, and powers of two give every input its own level.

| Result | Proof | Contribution |
|---|---|---|
| Theorem 4.1 | [Weighted interpolation](01_weighted_sum_interpolation_upper_bound.md) | Realize arbitrary scores with explicit dimensions. |
| Corollary 4.2 | [Symmetric scores](02_symmetric_score_interpolation.md) | Remove positional embeddings and reduce the dimension. |
| Corollary 4.3 | [Universality](03_universal_head_bound.md) | Establish a finite upper bound for every truth table. |

For comparison, the [literature on counting and approximation](../../literature_survey.md#constructing-scores) asks which operations are available to construct the statistic and what kind of approximation the architecture must achieve.

## Prescribing only signs

For classification we can choose the values ourselves. The [change count (Definition 4.3)](../../definitions/4_03_projection_changes.md) records the gaps where a sign flip is necessary. Place a root in each such gap and apply the partial fractions from Chapter 2. Unequal weights still give an upper bound, though the symmetry argument for a matching lower bound no longer applies.

| Result | Proof | Contribution |
|---|---|---|
| Theorem 4.4 | [Projected sign changes](04_positive_projection_sign_changes.md) | Pay only for the changes in the ordered labels. |

**Answer.** The choice between matching values and matching labels explains the two upper bounds in the chain

$$ \deg_{\pm}(f)\leq H^{\ast}(f)=L(f)\leq C_{+}(f)\leq M_{+}(f)-1\leq2^n-1. $$

If several functions share one statistic, which of these costs must we pay again when we combine them?

[Previous chapter](../03_lower_bounds/README.md) · [Book contents](../README.md) · [Next chapter](../05_composition_and_structured_families/README.md)
