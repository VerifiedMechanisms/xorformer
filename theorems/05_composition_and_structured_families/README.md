# Chapter 5. Composition and structured families

> **Central question.** Which structure lets us turn a Boolean combination of simpler features into a controlled number of attention heads?

A construction for each feature supplies a score with the required signs. Combining features requires further information about their joint description or their numerical values. We will use either a common ordering of the inputs or a bound on the error in an outer vote.

For example, two thresholds on the same weighted sum have an XOR that selects an interval of that sum. The final labels change at most twice, so at most two heads suffice. The proof uses the common ordering of inputs directly. A different construction applies to a weighted vote over arbitrary features, provided their approximations preserve that vote's signs.

The tools come from [Chapter 4: Constructive upper bounds](../04_constructive_upper_bounds/README.md) and the [exact normal form in Chapter 1](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md). The [definitions index](../../definitions/README.md) remains the reference for the full conventions.

## Boolean operations on a common statistic

A [positive weighted statistic (Definition 4.1)](../../definitions/15_positive_weighted_statistics.md) places inputs at finitely many ordered levels. For a function that factors through it, the [projection change count (Definition 4.3)](../../definitions/4_03_projection_changes.md) $C_t(f)$ counts adjacent levels with different labels. [Theorem 4.4](../04_constructive_upper_bounds/04_positive_projection_sign_changes.md) supplies a head construction from that count.

Suppose several features all use the same statistic. Their Boolean combination still has one label per level. Whenever the output changes between adjacent levels, at least one feature must change there. Counting those gaps gives

$$ H^{\ast}(g)\leq C_t(g)\leq\sum_{j=1}^{m}C_t(f_j). $$

| Result | Proof | Contribution |
|---|---|---|
| Proposition 5.1 | [Shared projection closure](01_shared_projection_closure.md) | Arbitrary Boolean operations preserve dependence on the common statistic, with a head bound from the union of its feature changes. |

The proposition also retains the image-size bound and covers constant features and an empty feature family. Its interval example shows why overlapping or cancelled feature changes can make the final change count smaller than the sum.

## Votes with a controlled approximation error

Features need not share a statistic to admit a useful composition theorem. For a weighted vote, the relevant quantities are the feature values and the distance of the vote score from zero. [Calibrated threshold votes (Definition 5.1)](../../definitions/5_01_calibrated_votes.md) specify the features, the real outer weights, a positive vote margin, and an atom approximation for each Boolean indicator.

An error in feature $j$ is amplified by the absolute value of its vote weight. The total error allowance is therefore

$$ E=\sum_{j=1}^{s}\lvert c_j\rvert\epsilon_j. $$

If $E\lt\mu$, where $\mu$ is the strict vote margin, replacing every feature indicator by its supplied atom preserves all labels. Scaling atom numerators absorbs the outer weights, so the resulting score has one atom per feature. The normal form turns it into actual attention heads.

| Result | Proof | Contribution |
|---|---|---|
| Theorem 5.2 | [Calibrated votes](02_calibrated_votes.md) | A weighted indicator error below the vote margin gives an $s$-head classifier with retained margin at least $\mu-E$. |

The error requirement concerns approximation of zero and one. Knowing how to classify each feature does not itself supply this numerical guarantee. The theorem's conjunction example makes the required error budget explicit.

**Answer.** A common statistic preserves an ordering that supports a direct construction for the combined labels. A calibrated vote preserves a signed margin when its feature indicators are replaced by atoms. Both constructions use a single attention layer.

If a large atom combination already has a positive margin, how many atoms must we keep to preserve its signs?

[Previous chapter](../04_constructive_upper_bounds/README.md) · [Book contents](../README.md) · [Next chapter](../06_atomic_margins_and_sparsification/README.md)
