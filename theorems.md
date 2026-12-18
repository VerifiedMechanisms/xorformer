# Results and dependencies

The [book contents](theorems/README.md) give the reading order. Each proof lists its assumptions and dependencies. The last column tracks the [previous numbering on clean](https://github.com/VerifiedMechanisms/xorformer/blob/3f591dab1a4548a2d38d07c249088310e0d63450/theorems.md). For material added here, it links to the specific research note or experiment. Earlier results include those used in worked examples and consequences.

## [Chapter 1. The model and its normal form](theorems/01_foundations_and_normal_form/README.md)

| Result | Statement and proof | Earlier results used | Previous number or source |
|---|---|---|---|
| Lemma 1.1 | [Head-to-atom reduction](theorems/01_foundations_and_normal_form/01_head_to_atom_reduction.md) | None | 1.1 |
| Lemma 1.2 | [Atom-sum realization](theorems/01_foundations_and_normal_form/02_atom_sum_realization.md) | None | 1.2 |
| Lemma 1.3 | [Coefficient admissibility](theorems/01_foundations_and_normal_form/03_coefficient_admissibility.md) | None | 1.3 |
| Theorem 1.4 | [Exact linear-fractional normal form](theorems/01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md) | 1.1, 1.2, 1.3 | 1.4 |
| Corollary 1.5 | [Head and ratio complexity](theorems/01_foundations_and_normal_form/05_head_and_ratio_complexity.md) | 1.4 | 1.5 |

## [Chapter 2. Elementary exact results](theorems/02_elementary_exact_results/README.md)

| Result | Statement and proof | Earlier results used | Previous number or source |
|---|---|---|---|
| Proposition 2.1 | [Zero-head constants](theorems/02_elementary_exact_results/01_zero_head_constants.md) | None | 1.6 |
| Theorem 2.2 | [One-head characterization](theorems/02_elementary_exact_results/02_one_head_characterization.md) | 1.4, 2.1 | 1.7 |
| Lemma 2.3 | [Affine checkerboard nonseparability](theorems/02_elementary_exact_results/03_affine_checkerboard_nonseparability.md) | None | 1.8 |
| Lemma 2.4 | [Intersection of output diagonals](theorems/02_elementary_exact_results/04_intersection_of_output_diagonals.md) | None | 1.9 |
| Corollary 2.5 | [Checkerboard head bound](theorems/02_elementary_exact_results/05_checkerboard_head_bound.md) | 2.1, 2.2, 2.3, 2.4 | 1.10 |
| Lemma 2.6 | [Boolean polynomial interpolation](theorems/02_elementary_exact_results/06_boolean_polynomial_interpolation.md) | None | 1.11 |
| Theorem 2.7 | [Threshold-degree head bound](theorems/02_elementary_exact_results/07_threshold_degree_head_bound.md) | 1.4, 2.6 | 1.12 |
| Proposition 2.8 | [Symmetric threshold degree](theorems/02_elementary_exact_results/08_symmetric_threshold_degree.md) | None | 1.17 |
| Theorem 2.9 | [Exact symmetric head complexity](theorems/02_elementary_exact_results/09_exact_symmetric_head_complexity.md) | 1.4, 2.1, 2.7, 2.8 | 1.18 |
| Corollary 2.10 | [Parity complexity](theorems/02_elementary_exact_results/10_parity_complexity.md) | 2.5, 2.7, 2.8, 2.9 | 1.20 |
| Corollary 2.11 | [Symmetric threshold complexity](theorems/02_elementary_exact_results/11_symmetric_threshold_complexity.md) | 2.9 | 1.19 |
| Corollary 2.12 | [Exact-count complexity](theorems/02_elementary_exact_results/12_exact_count_complexity.md) | 2.5, 2.9 | 1.21 |

## [Chapter 3. Lower bounds and their limitations](theorems/03_lower_bounds/README.md)

| Result | Statement and proof | Earlier results used | Previous number or source |
|---|---|---|---|
| Theorem 3.1 | [Counting lower bound for head complexity](theorems/03_lower_bounds/01_counting_lower_bound.md) | 1.4, Warren’s theorem | [Result 026](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/01_foundations_and_normal_form/026_counting_lower_bound.md) |
| Proposition 3.2 | [Certificates for threshold degree](theorems/03_lower_bounds/02_threshold_degree_certificates.md) | 2.6, 2.7 | [Threshold-degree solver](https://github.com/VerifiedMechanisms/xorformer/tree/17c959e6f234dce1a613aa3670839f0f9610c5dd/experiments/threshold-degree) |
| Proposition 3.3 | [Top threshold degree characterizes parity](theorems/03_lower_bounds/03_top_threshold_degree.md) | 2.7, 2.10, 3.1 | [Result 027](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/01_foundations_and_normal_form/027_top_threshold_degree.md) |
| Lemma 3.4 | [Two-head denominator clearing](theorems/03_lower_bounds/04_two_head_denominator_clearing.md) | 1.4 | 1.13 |
| Proposition 3.5 | [Restrictions and dummy variables](theorems/03_lower_bounds/05_restrictions_and_juntas.md) | 1.1, 1.2, 1.4, 2.1, 2.10 | [Result 028](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/02_complexity_measure_upper_bounds/028_restrictions_and_sign_rank.md) |
| Theorem 3.6 | [Partition sign rank bounds the head count](theorems/03_lower_bounds/06_partition_sign_rank.md) | 1.4, 2.1, 2.7 | [Result 028](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/02_complexity_measure_upper_bounds/028_restrictions_and_sign_rank.md) |

## [Chapter 4. Constructive upper bounds](theorems/04_constructive_upper_bounds/README.md)

| Result | Statement and proof | Earlier results used | Previous number or source |
|---|---|---|---|
| Theorem 4.1 | [Weighted-sum interpolation upper bound](theorems/04_constructive_upper_bounds/01_weighted_sum_interpolation_upper_bound.md) | None | 1.14 |
| Corollary 4.2 | [Symmetric score interpolation](theorems/04_constructive_upper_bounds/02_symmetric_score_interpolation.md) | 4.1 | 1.15 |
| Corollary 4.3 | [Universal head bound](theorems/04_constructive_upper_bounds/03_universal_head_bound.md) | 4.1 | 1.16 |
| Theorem 4.4 | [One head per change along a positive projection](theorems/04_constructive_upper_bounds/04_positive_projection_sign_changes.md) | 1.4, 2.1, 2.9, 4.3 | [Result 013](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/01_foundations_and_normal_form/013_positive_projection_sign_changes.md) |

## [Chapter 5. Composition and structured families](theorems/05_composition_and_structured_families/README.md)

| Result | Statement and proof | Earlier results used | Previous number or source |
|---|---|---|---|
| Proposition 5.1 | [Shared projection closure](theorems/05_composition_and_structured_families/01_shared_projection_closure.md) | 4.4 | [Result 033](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/02_complexity_measure_upper_bounds/033_shared_projection_closure.md) |
| Theorem 5.2 | [Calibrated votes](theorems/05_composition_and_structured_families/02_calibrated_votes.md) | 1.4 | [Result 085](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/04_recursions_and_cost_invariants/085_calibrated_threshold_vote_upper_bound.md) |

## [Chapter 6. Atomic margins and sparsification](theorems/06_atomic_margins_and_sparsification/README.md)

| Result | Statement and proof | Earlier results used | Previous number or source |
|---|---|---|---|
| Theorem 6.1 | [Atomic-margin sparsification](theorems/06_atomic_margins_and_sparsification/01_atomic_margin_sparsification.md) | 1.4, 4.3 | [Result 195](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/02_complexity_measure_upper_bounds/195_atomic_margin_sparsification.md) |

## [Chapter 7. Separations, certificates, and open problems](theorems/07_separations_and_certificates/README.md)

| Result | Statement and proof | Earlier results used | Previous number or source |
|---|---|---|---|
| Lemma 7.1 | [Threshold degree of the separation example](theorems/07_separations_and_certificates/01_threshold_degree_of_the_separation_example.md) | 2.3 | 2.1 |
| Lemma 7.2 | [Mixed-rank bound for two affine products](theorems/07_separations_and_certificates/02_mixed_rank_bound_for_two_affine_products.md) | None | 2.2 |
| Theorem 7.3 | [Strict threshold-degree separation](theorems/07_separations_and_certificates/03_strict_threshold_degree_separation.md) | 2.7, 2.10, 3.4, 7.1, 7.2 | 2.3 |

[Definitions](definitions/README.md) · [Book contents](theorems/README.md)
