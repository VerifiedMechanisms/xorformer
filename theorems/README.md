# How many heads does a Boolean function need?

Two-bit XOR has four inputs, but the reason it needs two heads is visible in a single square. The opposite corners carry the same label. A one-head classifier reduces to an affine test, and the two diagonal sums of an affine function agree. Two heads suffice because the label changes twice as the number of ones increases.

The same two ideas recur throughout this book. A lower bound rules out simpler scores. A construction gives a score with the desired signs. When the bounds meet, we know the exact cost.

| Chapter | Central question |
|---|---|
| [1. The model and its normal form](01_foundations_and_normal_form/README.md) | What functions can one head contribute to a score? |
| [2. Elementary exact results](02_elementary_exact_results/README.md) | When can we read the head count directly from the labels? |
| [3. Lower bounds and their limitations](03_lower_bounds/README.md) | How can we prove that more heads are necessary? |
| [4. Constructive upper bounds](04_constructive_upper_bounds/README.md) | How do we build heads from a representation of the function? |
| [5. Composition and structured families](05_composition_and_structured_families/README.md) | What happens when we combine simpler functions? |
| [6. Atomic margins and sparsification](06_atomic_margins_and_sparsification/README.md) | When can a short sum preserve the signs of a longer one? |
| [7. Separations, certificates, and open problems](07_separations_and_certificates/README.md) | Which functions expose the limits of the simpler bounds? |

## Reading paths

For the exact answer to XOR, follow the [normal form](01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md), the [one-head criterion](02_elementary_exact_results/02_one_head_characterization.md) and the [symmetric theorem](02_elementary_exact_results/09_exact_symmetric_head_complexity.md).

For the gap between degree and head count, follow [denominator clearing](02_elementary_exact_results/07_threshold_degree_head_bound.md), the [two-product constraint](03_lower_bounds/04_two_head_denominator_clearing.md) and the [ten-bit separation](07_separations_and_certificates/03_strict_threshold_degree_separation.md).

For compression, compare the [weighted interpolation construction](04_constructive_upper_bounds/01_weighted_sum_interpolation_upper_bound.md), [vote margins](05_composition_and_structured_families/02_calibrated_votes.md) and [atomic sparsification](06_atomic_margins_and_sparsification/01_atomic_margin_sparsification.md).

[Literature review](../literature_survey.md) · [Definitions](../definitions/README.md) · [Results and dependencies](../theorems.md) · [Problem statement](../problem_statement.md)
