# Chapter 2. Elementary exact results

> **Central question.** When can we read the exact head count directly from a Boolean function?

Consider OR and XOR on two bits. In order of increasing Hamming weight their labels are respectively $0,1,1$ and $0,1,0$. One changes once and the other twice. We will prove that this count gives the exact answer for every symmetric function.

## Zero heads, one head, and checkerboards

Zero heads leave only the constant query contribution. With one head, multiplying the score by its positive denominator leaves an affine expression with the same signs. Conversely, dividing an affine classifier by $1+\sum_i x_i$ gives a valid one-head score. This characterizes the nonconstant [linear threshold functions (Definition 2.1)](../../definitions/10_linear_threshold_functions.md).

A [two-coordinate restriction (Definition 2.2)](../../definitions/11_two_coordinate_restrictions.md) exposes a square inside the cube. In a [checkerboard (Definition 2.3)](../../definitions/12_checkerboard_restrictions.md), the labels are constant on each diagonal and opposite across diagonals. The two diagonal sums of an affine score must agree, which rules out those signs. Lemma 2.4 gives a geometric route to the same obstruction.

| Result | Proof | Contribution |
|---|---|---|
| Proposition 2.1 | [Zero-head constants](01_zero_head_constants.md) | Identify the constant classifiers. |
| Theorem 2.2 | [One-head characterization](02_one_head_characterization.md) | Prove the equivalence for nonconstant functions. |
| Lemma 2.3 | [Affine nonseparability](03_affine_checkerboard_nonseparability.md) | Exclude both checkerboard orientations. |
| Lemma 2.4 | [Intersection of output diagonals](04_intersection_of_output_diagonals.md) | Find a shared point before readout. |
| Corollary 2.5 | [Checkerboard bound](05_checkerboard_head_bound.md) | Infer at least two heads from one square. |

## A lower bound that can be sharp

A [strict sign representation (Definition 2.4)](../../definitions/13_strict_sign_representation.md) takes positive values on true inputs and negative values on false inputs. The smallest total degree of a polynomial doing this is the [threshold degree (Definition 2.5)](../../definitions/14_threshold_degree.md). Multiplying a sum of $H$ ratios plus a constant by the product of its positive denominators preserves signs and yields degree at most $H$.

| Result | Proof | Contribution |
|---|---|---|
| Lemma 2.6 | [Boolean polynomial interpolation](06_boolean_polynomial_interpolation.md) | Establish a finite minimum by representing all cube values. |
| Theorem 2.7 | [Threshold-degree bound](07_threshold_degree_head_bound.md) | Turn a polynomial obstruction into a head lower bound. |

## One head per change of label

A [symmetric function (Definition 2.6)](../../definitions/17_symmetric_functions.md) has the form $f(x)=F(|x|)$. Its [sign-change count (Definition 2.7)](../../definitions/18_sign_change_count.md) counts adjacent weights with different labels. Averaging a sign polynomial over each weight layer forces one root between each such pair. In the other direction, placing roots halfway between those weights and expanding a rational function into partial fractions gives a matching score.

| Result | Proof | Contribution |
|---|---|---|
| Proposition 2.8 | [Symmetric threshold degree](08_symmetric_threshold_degree.md) | Count roots and construct a polynomial attaining the count. |
| Theorem 2.9 | [Exact symmetric complexity](09_exact_symmetric_head_complexity.md) | Convert the polynomial to the same number of heads. |

## Three consequences

A [symmetric threshold (Definition 2.8)](../../definitions/19_symmetric_thresholds.md) changes once. [Parity (Definition 2.9)](../../definitions/20_parity.md) changes at every step. An [exact-count predicate (Definition 2.10)](../../definitions/21_exact_count_predicates.md) changes twice for an internal count and once at either endpoint. The three counts follow from Theorem 2.9. The additional proofs explain what geometry, Fourier analysis and explicit dimensions contribute.

| Result | Proof | Contribution |
|---|---|---|
| Corollary 2.10 | [Parity](10_parity_complexity.md) | Obtain the input length and an alternative Fourier lower bound. |
| Corollary 2.11 | [Thresholds](11_symmetric_threshold_complexity.md) | Use one head and exhibit a two-dimensional realization. |
| Corollary 2.12 | [Exact counts](12_exact_count_complexity.md) | Distinguish internal and endpoint counts. |

The [parity comparison](../../references/parity.md) explains how the answer depends on the readout and on which parameters may change with the input length.

**Answer.** For every symmetric profile, including a constant one,

$$ \deg_{\pm}(f)=H^{\ast}(f)=C(F). $$

Thus OR needs one head and two-bit XOR needs two. Which parts of this argument survive when two inputs of the same weight can have opposite labels?

[Previous chapter](../01_foundations_and_normal_form/README.md) · [Book contents](../README.md) · [Next chapter](../03_lower_bounds/README.md)
