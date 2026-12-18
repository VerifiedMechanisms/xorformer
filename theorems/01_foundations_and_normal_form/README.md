# Chapter 1. The model and its normal form

> **Central question.** What functions can an individual attention head contribute to the classification score, and what do these contributions imply for the number of heads needed to compute a Boolean function?

We begin with a precise attention model and characterize its scalar scores. On Boolean inputs, each head contributes a ratio of affine forms with specific coefficient constraints. Conversely, every sum of such admissible ratios can be realized by a model with the same number of heads. This normal form lets us study head complexity through explicit algebraic constructions and obstructions.

The chapter develops the first consequences of this correspondence: the functions computable with zero or one head, a lower bound from polynomial threshold degree, constructive upper bounds, and exact answers for symmetric functions. Definitions are introduced below in the order they are needed. The [definitions index](../../definitions/README.md) links to the complete statements and conventions.

## Model, scores, and complexity

The [model (Definition 1.1)](../../definitions/01_model.md) takes a positive number of input bits followed by a fixed query token. It has one softmax attention layer, shared token and positional embeddings, and a linear readout from the query residual. Each realization may choose arbitrary positive finite model and head dimensions; the number of heads is the resource we measure.

A [score (Definition 1.2)](../../definitions/02_score.md) assigns a real value to each Boolean input. It [classifies a function (Definition 1.3)](../../definitions/03_classification.md) when its value is strictly positive on true inputs and strictly negative on false inputs. Exact score realization specifies all of these real values; classification specifies their signs.

A function is [computable with a given head count (Definition 1.4)](../../definitions/04_computability.md) when some score realized by that many heads classifies it. Its [head complexity (Definition 1.5)](../../definitions/05_head_complexity.md), denoted $H^{\ast}(f)$, is the least feasible head count. Zero heads are permitted. The definition allows infinity until the universal construction below establishes that every Boolean function has finite head complexity.

## Normal form

The first step is to express an individual head's contribution as an [atom (Definition 1.6)](../../definitions/06_atoms.md). Because each input coordinate is Boolean, the atom's numerator and denominator expand into [real affine forms (Definition 1.7)](../../definitions/07_real_affine_forms.md). The resulting [admissible ratios (Definition 1.8)](../../definitions/08_admissible_ratios.md) retain the constraints imposed by the attention model. In particular, positivity of the denominator alone is not sufficient for a prescribed coefficient tuple to be admissible.

The exact normal form identifies the realizable scores as

$$ \Phi(x)=c+\sum_{h=1}^{H}\frac{A_h^\top x+b_h}{C_h^\top x+d_h}, $$

with one admissible ratio per head and an arbitrary constant $c$. The [ratio complexity (Definition 1.9)](../../definitions/09_ratio_complexity.md) $L(f)$ counts the fewest such ratios needed to classify a Boolean function. The equivalence preserves the head count, so it also gives $H^{\ast}(f)=L(f)$.

The proof has three ingredients: extract atoms from model parameters, realize an arbitrary atom sum using shared embeddings, and characterize the coefficient tuples that occur. The score equivalence and the equality of complexity measures then follow.

| Number | Theorem | Content |
|---|---|---|
| 1.1 | [Head-to-atom reduction](01_head_to_atom_reduction.md) | Extract one atom per attention head. |
| 1.2 | [Atom-sum realization](02_atom_sum_realization.md) | Realize an arbitrary atom sum with an explicit model. |
| 1.3 | [Coefficient admissibility](03_coefficient_admissibility.md) | Characterize the affine coefficient tuples obtained from atoms. |
| 1.4 | [Exact linear-fractional normal form](04_exact_linear_fractional_normal_form.md) | Identify realizable scores with sums of admissible ratios. |
| 1.5 | [Head and ratio complexity](05_head_and_ratio_complexity.md) | Identify minimum head and ratio counts. |

Theorems 1.1–1.3 use only the definitions. Theorem 1.4 combines those three results, and Theorem 1.5 applies Theorem 1.4 to classification.

## Zero heads, one head, and checkerboards

The normal form first resolves the smallest head counts. Zero heads give exactly the constant functions. A single head computes every nonconstant [linear threshold function (Definition 1.10)](../../definitions/10_linear_threshold_functions.md), and no other nonconstant Boolean function. The positive denominator is decisive: multiplying a one-head score by it preserves the classification and leaves an affine score.

This characterization gives a simple obstruction. A [two-coordinate restriction (Definition 1.11)](../../definitions/11_two_coordinate_restrictions.md) fixes all but two input bits. If its two diagonals have opposite labels, it is a [checkerboard restriction (Definition 1.12)](../../definitions/12_checkerboard_restrictions.md). No affine classifier separates that pattern, so a function containing it needs at least two heads. An independent geometric argument explains the same obstruction through the intersection of the two output-diagonal segments.

| Number | Theorem | Content |
|---|---|---|
| 1.6 | [Zero-head constants](06_zero_head_constants.md) | Characterize functions of head complexity zero. |
| 1.7 | [One-head characterization](07_one_head_characterization.md) | Characterize functions of head complexity one. |
| 1.8 | [Affine checkerboard nonseparability](08_affine_checkerboard_nonseparability.md) | Exclude affine classifiers for both checkerboard orientations. |
| 1.9 | [Intersection of output diagonals](09_intersection_of_output_diagonals.md) | Find a common point of the two projected output segments. |
| 1.10 | [Checkerboard head bound](10_checkerboard_head_bound.md) | Rule out zero and one head for any function containing a checkerboard restriction. |

Theorem 1.7 uses the normal form and Theorem 1.6. Theorems 1.8 and 1.9 use only the definitions. Theorem 1.10 gives an affine proof using Theorems 1.6–1.8 and a geometric proof using Theorems 1.6 and 1.9.

## Polynomial lower bounds

For larger head counts, positive denominator clearing connects attention to polynomial classification. A polynomial [strictly sign-represents a Boolean function (Definition 1.13)](../../definitions/13_strict_sign_representation.md) when its values have the required strict signs on the cube. The least possible total degree is the function's [threshold degree (Definition 1.14)](../../definitions/14_threshold_degree.md).

Every Boolean function has such a polynomial representation. Clearing the denominators in an $H$-head score produces a sign-representing polynomial of degree at most $H$, giving the general lower bound

$$ \deg_{\pm}(f)\leq H^{\ast}(f). $$

For two heads, the cleared polynomial has additional structure: it is a sum of two products of affine forms. Retaining this factorization will allow the separation chapter to obtain an obstruction that the degree bound alone does not capture.

| Number | Theorem | Content |
|---|---|---|
| 1.11 | [Boolean polynomial interpolation](11_boolean_polynomial_interpolation.md) | Represent every cube function by a multilinear polynomial and establish finite threshold degree. |
| 1.12 | [Threshold-degree head bound](12_threshold_degree_head_bound.md) | Bound threshold degree by head complexity using positive denominator clearing. |
| 1.13 | [Two-head denominator clearing](13_two_head_denominator_clearing.md) | Express a two-head classifier's polynomial sign representation as two products of affine forms. |

Theorem 1.11 uses only the definitions. Theorem 1.12 uses the normal form and Theorem 1.11, including zero heads and an empty feasible set. Theorem 1.13 uses the normal form directly to obtain the two-product structure.

## Interpolation and upper bounds

Upper bounds require explicit constructions. A [positive weighted statistic (Definition 1.15)](../../definitions/15_positive_weighted_statistics.md) assigns each input a positive weighted sum of its bits. If the statistic takes $M$ distinct values, interpolation gives a model with $M-1$ heads realizing any prescribed real score on those values.

For a Boolean function that factors through such a statistic, this construction supplies a classifier. Minimizing the statistic's image size gives its [positive-image complexity (Definition 1.16)](../../definitions/16_positive_image_complexity.md). Choosing binary weights distinguishes every Boolean input and establishes a finite universal head bound.

Taking every weight to be one gives the Hamming weight, used to define [symmetric functions (Definition 1.17)](../../definitions/17_symmetric_functions.md). This specialization realizes any prescribed symmetric real score with zero positional embeddings and a smaller dimension bound. These constructions match prescribed real score values exactly. The later symmetric classification theorem can use fewer heads because it is free to choose score values that have the required strict signs.

| Number | Theorem | Content |
|---|---|---|
| 1.14 | [Weighted-sum interpolation upper bound](14_weighted_sum_interpolation_upper_bound.md) | Realize arbitrary scores on positive weighted statistics with explicit dimensions. |
| 1.15 | [Symmetric score interpolation](15_symmetric_score_interpolation.md) | Realize arbitrary Hamming-weight scores with zero positional embeddings and explicit dimensions. |
| 1.16 | [Universal head bound](16_universal_head_bound.md) | Bound head complexity by positive-image complexity and establish finite universal bounds using binary weights. |

Theorem 1.14 proves the reciprocal interpolation basis and gives an explicit attention construction using only the definitions. Theorem 1.15 specializes that construction to equal weights and removes the unused positional coordinate. Theorem 1.16 uses binary weights to establish finite positive-image complexity, then applies interpolation to a minimizing statistic.

## Symmetric complexity

A symmetric Boolean function assigns a label to each possible Hamming weight. Its [sign-change count (Definition 1.18)](../../definitions/18_sign_change_count.md) records how often the label changes between adjacent weights. This count turns out to determine both threshold degree and head complexity exactly.

The lower bound comes from symmetrizing a polynomial sign representation and counting the roots needed between consecutive weights with different labels. For the upper bound, a polynomial with those sign changes is divided by a positive polynomial and decomposed into admissible ratios. The two arguments meet at the same count, including zero for constant functions.

| Number | Theorem | Content |
|---|---|---|
| 1.17 | [Symmetric threshold degree](17_symmetric_threshold_degree.md) | Identify threshold degree with sign-change count and construct a polynomial in Hamming weight attaining it. |
| 1.18 | [Exact symmetric head complexity](18_exact_symmetric_head_complexity.md) | Identify head complexity with sign-change count, including constant functions. |

Theorem 1.17 proves the polynomial construction and symmetrization argument using only the definitions. Theorem 1.18 combines its witness and the threshold-degree head bound with a partial-fraction construction, realized through the normal form. The zero-head characterization handles constants.

## Standard symmetric families

The symmetric characterization gives immediate answers for familiar functions. A nonconstant [symmetric threshold (Definition 1.19)](../../definitions/19_symmetric_thresholds.md) changes label once. [Parity (Definition 1.20)](../../definitions/20_parity.md) changes label at every adjacent weight. An [exact-count predicate (Definition 1.21)](../../definitions/21_exact_count_predicates.md) changes label twice for an internal count and once for an endpoint count.

These examples show how one general result explains apparently different tasks. The files also retain useful constructions and alternative arguments: an explicit two-dimensional threshold model, a Fourier proof of parity's lower bound, and checkerboard examples that connect the exact answers to the earlier obstruction.

| Number | Theorem | Content |
|---|---|---|
| 1.19 | [Symmetric threshold complexity](19_symmetric_threshold_complexity.md) | Prove exact one-head complexity and give a two-dimensional construction with zero positional embeddings, including OR, AND, and majority. |
| 1.20 | [Parity complexity](20_parity_complexity.md) | Identify parity's threshold degree and head complexity with its number of inputs. |
| 1.21 | [Exact-count complexity](21_exact_count_complexity.md) | Determine exact head counts for both internal and endpoint counts. |

All three results apply Theorem 1.18. Theorem 1.19 also supplies the explicit two-dimensional realization. Theorem 1.20 uses Theorem 1.17 and retains the Fourier lower bound, combined with Theorem 1.12. Theorems 1.20 and 1.21 retain the two-coordinate checkerboard arguments using Theorem 1.10.

## What the chapter establishes

The normal form, polynomial lower bound, and interpolation construction give

$$ \deg_{\pm}(f)\leq H^{\ast}(f)=L(f)\leq M_{+}(f)-1\leq2^n-1. $$

For a symmetric function $f(x)=F(|x|)$, the lower and upper bounds meet:

$$ \deg_{\pm}(f)=H^{\ast}(f)=C(F). $$

The next question is whether threshold degree determines head complexity for arbitrary Boolean functions. Continue with [Chapter 2: Threshold-degree separation analysis](../02_tdeg_separation_analysis/README.md), which gives an explicit counterexample. Its [separation-example](../../definitions/22_separation_example.md) and [mixed-antipodal-difference](../../definitions/23_mixed_antipodal_difference.md) definitions are introduced there.
