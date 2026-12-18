# Definitions

Each chapter introduces the terms it uses. Follow the links below for the complete statements and conventions. The first number identifies the chapter.

## Chapter 1. The model and its normal form

| Number | Definition | Meaning |
|---|---|---|
| 1.1 | [Model](01_model.md) | Inputs, embeddings, attention, and the query residual. |
| 1.2 | [Score](02_score.md) | Scalar scores and exact realization. |
| 1.3 | [Classification](03_classification.md) | Strict signs and the treatment of threshold ties. |
| 1.4 | [Computability](04_computability.md) | Computing a Boolean function with a specified number of heads. |
| 1.5 | [Head complexity](05_head_complexity.md) | The minimum head count. |
| 1.6 | [Atoms](06_atoms.md) | The scalar expressions used in the normal form. |
| 1.7 | [Real affine forms](07_real_affine_forms.md) | A constant plus a linear combination of the input coordinates. |
| 1.8 | [Admissible ratios](08_admissible_ratios.md) | The allowed affine coefficient tuples. |
| 1.9 | [Ratio complexity](09_ratio_complexity.md) | The minimum admissible ratio count. |

## Chapter 2. Elementary exact results

| Number | Definition | Meaning |
|---|---|---|
| 2.1 | [Linear threshold functions](10_linear_threshold_functions.md) | Classification by an affine score. |
| 2.2 | [Two-coordinate restrictions](11_two_coordinate_restrictions.md) | Two free input bits with all other coordinates fixed. |
| 2.3 | [Checkerboard restrictions](12_checkerboard_restrictions.md) | Opposite labels on the two diagonals of a restricted square. |
| 2.4 | [Strict sign representation](13_strict_sign_representation.md) | Representing Boolean labels by the strict signs of a function or polynomial. |
| 2.5 | [Threshold degree](14_threshold_degree.md) | The minimum total degree of a polynomial strict sign representation. |
| 2.6 | [Symmetric functions](17_symmetric_functions.md) | Boolean functions whose labels depend only on Hamming weight. |
| 2.7 | [Sign-change count](18_sign_change_count.md) | The number of label changes between adjacent weights. |
| 2.8 | [Symmetric thresholds](19_symmetric_thresholds.md) | Hamming-weight thresholds, including OR, AND, and majority. |
| 2.9 | [Parity](20_parity.md) | The odd-weight predicate, also called XOR. |
| 2.10 | [Exact-count predicates](21_exact_count_predicates.md) | Predicates for a specified Hamming weight, including internal and endpoint counts. |

## Chapter 3. Lower bounds and their limitations

| Number | Definition | Meaning |
|---|---|---|
| 3.1 | [Restrictions and juntas](3_01_restrictions.md) | Fix coordinates and identify which bits affect the answer. |
| 3.2 | [Partition sign rank](3_02_sign_rank.md) | Minimize matrix rank over all magnitudes consistent with the signs. |

## Chapter 4. Constructive upper bounds

| Number | Definition | Meaning |
|---|---|---|
| 4.1 | [Positive weighted statistics](15_positive_weighted_statistics.md) | Positive weighted sums of bits and their sets of attained values. |
| 4.2 | [Positive-image complexity](16_positive_image_complexity.md) | The smallest image of a positive weighted statistic through which a Boolean function factors. |
| 4.3 | [Changes along a positive projection](4_03_projection_changes.md) | Count label changes after sorting a positive statistic. |

## Chapter 5. Composition and structured families

| Number | Definition | Meaning |
|---|---|---|
| 5.1 | [Calibrated threshold votes](5_01_calibrated_votes.md) | Compare weighted approximation error with the strict margin of a vote. |

## Chapter 6. Atomic margins and sparsification

| Number | Definition | Meaning |
|---|---|---|
| 6.1 | [Output-normalized atomic margins](6_01_atomic_margins.md) | Normalize atom outputs and minimize the ratio of scale to margin. |

## Chapter 7. Separations, certificates, and open problems

| Number | Definition | Meaning |
|---|---|---|
| 7.1 | [Separation example](22_separation_example.md) | A ten-bit Boolean function defined by a quadratic polynomial in sign coordinates. |
| 7.2 | [Mixed antipodal difference](23_mixed_antipodal_difference.md) | The alternating sum obtained by negating either or both coordinate blocks. |

[Book contents](../theorems/README.md) · [Results and dependencies](../theorems.md)
