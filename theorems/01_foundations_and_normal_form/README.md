# Chapter 1. The model and its normal form

> **Central question.** What functions can an individual attention head contribute to the classification score, and what do these contributions imply for the number of heads needed to compute a Boolean function?

We begin with a precise attention model and characterize its scalar scores. On Boolean inputs, each head contributes a ratio of affine forms with specific coefficient constraints. Conversely, every sum of such admissible ratios can be realized by a model with the same number of heads. This normal form lets us study head complexity through explicit algebraic constructions and obstructions.

For instance, an affine score with mixed slopes can fail the coefficient test if written over a constant denominator. Dividing it by one plus the Hamming weight keeps its signs and makes the ratio admissible. This observation will settle the one-head case in Chapter 2.

## Model, scores, and complexity

The [model (Definition 1.1)](../../definitions/01_model.md) takes a positive number of input bits followed by a fixed query token. It has one softmax attention layer, shared token and positional embeddings, and a linear readout from the query residual. Each realization may choose arbitrary positive finite model and head dimensions. The number of heads is the resource we measure.

A [score (Definition 1.2)](../../definitions/02_score.md) assigns a real value to each Boolean input. It [classifies a function (Definition 1.3)](../../definitions/03_classification.md) when its value is strictly positive on true inputs and strictly negative on false inputs. Exact score realization specifies all of these real values. Classification specifies their signs.

A function is [computable with a given head count (Definition 1.4)](../../definitions/04_computability.md) when some score realized by that many heads classifies it. Its [head complexity (Definition 1.5)](../../definitions/05_head_complexity.md), denoted $H^{\ast}(f)$, is the least feasible head count. Zero heads are permitted. The definition allows infinity until the universal construction in Chapter 4 establishes that every Boolean function has finite head complexity.

## Normal form

The first step is to express an individual head's contribution as an [atom (Definition 1.6)](../../definitions/06_atoms.md). Because each input coordinate is Boolean, the atom's numerator and denominator expand into [real affine forms (Definition 1.7)](../../definitions/07_real_affine_forms.md). The resulting [admissible ratios (Definition 1.8)](../../definitions/08_admissible_ratios.md) retain the constraints imposed by the attention model. In particular, positivity of the denominator alone is not sufficient for a prescribed coefficient tuple to be admissible.

The exact normal form identifies the realizable scores as

$$ \Phi(x)=c+\sum_{h=1}^{H}\frac{A_h^\top x+b_h}{C_h^\top x+d_h}, $$

with one admissible ratio per head and an arbitrary constant $c$. The [ratio complexity (Definition 1.9)](../../definitions/09_ratio_complexity.md) $L(f)$ counts the fewest such ratios needed to classify a Boolean function. The equivalence preserves the head count, so it also gives $H^{\ast}(f)=L(f)$.

## From one head to a shared model

An input bit changes both how much its position is attended to and what value it contributes. The first lemma collects those effects in a single fraction. The converse has to realize all the fractions together, since every head sees the same embeddings. The third lemma tells us exactly which coefficients survive this translation.

| Result | Proof | Contribution |
|---|---|---|
| Lemma 1.1 | [Head-to-atom reduction](01_head_to_atom_reduction.md) | Extract one scalar atom per head. |
| Lemma 1.2 | [Atom-sum realization](02_atom_sum_realization.md) | Construct a single model realizing all the atoms. |
| Lemma 1.3 | [Coefficient admissibility](03_coefficient_admissibility.md) | Prove necessity and sufficiency of the coefficient tests. |

## From scores to Boolean functions

Combining both directions identifies the scores available at each fixed head count. Taking the minimum over scores with the required signs now gives the classification result, including the empty sum for zero heads.

| Result | Proof | Contribution |
|---|---|---|
| Theorem 1.4 | [Exact linear-fractional normal form](04_exact_linear_fractional_normal_form.md) | Characterize the entire score, point by point. |
| Corollary 1.5 | [Head and ratio complexity](05_head_and_ratio_complexity.md) | Minimize the number of admissible ratios. |

**Answer.** Each head contributes one admissible ratio, and every such sum is realizable with the same number of heads. We can therefore work directly with the fractions.

## Five conclusions to follow

The first applications of the normal form fit into five statements. The links lead to the proofs in dependency order.

1. The [normal form](04_exact_linear_fractional_normal_form.md) identifies scores, so [Corollary 1.5](05_head_and_ratio_complexity.md) identifies head complexity with ratio complexity.
2. [Zero and one head](../02_elementary_exact_results/README.md) distinguish constants from nonconstant linear threshold functions.
3. [Clearing denominators](../02_elementary_exact_results/07_threshold_degree_head_bound.md) bounds threshold degree by head count.
4. [Symmetric classification](../02_elementary_exact_results/09_exact_symmetric_head_complexity.md) attains that bound with one head per change of label.
5. [Interpolation](../04_constructive_upper_bounds/01_weighted_sum_interpolation_upper_bound.md) realizes arbitrary scores on a positive weighted sum with one fewer head than the number of distinct levels.

[Book contents](../README.md) · [Next chapter](../02_elementary_exact_results/README.md)
