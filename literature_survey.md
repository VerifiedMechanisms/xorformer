# Literature review for Boolean head complexity

> **Central question.** Which results about attention or Boolean functions actually constrain the minimum number of heads in this model?

Fix an input length and allow any finite width. The [model](definitions/01_model.md) has a fixed query, one attention layer and a scalar readout. A [classifier](definitions/03_classification.md) must have the prescribed strict signs at every input. When comparing a paper, check which quantities stay fixed as the input length changes and what the output must reproduce.

## Lower bounds in Chapters 2 and 3

Parity and counting illustrate two different uses of a paper. A result on a related architecture can explain why an assumption matters. A theorem whose hypotheses we check can supply a step of a proof.

| Source and locator | Role in the book | Where to read the comparison |
|---|---|---|
| Kozachinskiy, Steifer and Wałȩga (2026), [Parity, Sensitivity, and Transformers](https://arxiv.org/pdf/2602.05896v3), Theorem 3 and Corollary 4 | Compare a single model across lengths with the exact cost at one length. | [Parity and quantifiers](references/parity.md) |
| Hsu (2026), [Lower bounds for one-layer transformers that compute parity](https://arxiv.org/pdf/2605.12171v1), Theorem 1 | Compare rational post-processing with our fixed query and affine readout. | [Parity and the readout](references/parity.md#what-changes-with-the-readout) |
| Warren (1968), [Lower bounds for approximation by nonlinear manifolds](https://doi.org/10.1090/S0002-9947-1968-0226281-1), Theorem 3 | Supply the strict sign-pattern estimate used in [Theorem 3.1](theorems/03_lower_bounds/01_counting_lower_bound.md). | [Checking the hypotheses](references/warren.md) |
| Alon, Moran and Yehudayoff (2016), [Sign rank versus VC dimension](https://proceedings.mlr.press/v49/alon16.pdf), Appendix C.2, Theorem 23 | State the estimate in the convention used here. | [Strict signs](references/warren.md#the-external-input) |

## Constructing scores

A small set of attainable statistics can suggest an upper bound. To prove it here, exhibit realizable ratios and account for each head. The [weighted construction](theorems/04_constructive_upper_bounds/01_weighted_sum_interpolation_upper_bound.md) does this for positive weighted sums.

| Reference | Relevance and boundary |
|---|---|
| Weiss, Goldberg and Yahav (2021), [Thinking Like Transformers](https://proceedings.mlr.press/v139/weiss21a.html) | RASP gives useful counting programs. A program still needs a translation to the single query and linear readout. |
| Yang and Chiang (2024), [Counting Like Transformers](https://arxiv.org/abs/2404.04393) | Temporal counting logic and C-RASP supply constructions for masked attention. Check the number of layers and intermediate operations before importing one. |
| Likhosherstov, Choromanski and Weller (2021), [On the Expressive Power of Self-Attention Matrices](https://arxiv.org/abs/2106.03764) | Controlling the attention matrix is one step. Here a shared parameter choice must also yield the required scalar signs across all inputs. |
| Kajitsuka and Sato (2024), [One-layer self-attention with low-rank weights](https://proceedings.iclr.cc/paper_files/paper/2024/hash/96ee35c170cb8720033b16259c305da9-Abstract-Conference.html) | Compare contextual mappings and approximation guarantees with the restrictions on post-attention processing. |
| Sälzer et al. (2026), [The Counting Power of Transformers](https://arxiv.org/abs/2505.11199) | Compare counting properties of sequences with [Boolean combinations of features](theorems/05_composition_and_structured_families/01_shared_projection_closure.md) on a common statistic. |
| Yu et al. (2026), [The Effect of Attention Head Count on Transformer Approximation](https://arxiv.org/abs/2510.06662) | Compare the approximation objective and its error metric with the pointwise margin required by [atomic sparsification](theorems/06_atomic_margins_and_sparsification/01_atomic_margin_sparsification.md). |
| Yun et al. (2020), [Universal approximation of sequence-to-sequence functions](https://openreview.net/forum?id=ByxRM0Ntvr) | The approximation metric and architecture matter. An average error guarantee alone need not protect every vertex. |

## Polynomial and rational complexity

A uniform approximation to Boolean values with error strictly less than one half yields strict signs after subtracting one half. Converting those signs to heads still requires a construction. [Denominator clearing](theorems/02_elementary_exact_results/07_threshold_degree_head_bound.md) travels in the opposite direction.

| Reference | Relevance and boundary |
|---|---|
| Paturi (1992), [Approximation of symmetric Boolean functions](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/Paturi_1992_stoc.pdf) | Approximate degree depends on where the symmetric profile changes. Strict sign degree counts changes, whatever their locations. |
| Nisan and Szegedy (1994), [On the Degree of Boolean Functions as Real Polynomials](https://doi.org/10.1007/BF01263419) | Exact polynomial values, uniform approximation and sign agreement impose different conditions. |
| Klivans and Servedio (2004), [Learning DNF](https://doi.org/10.1016/j.jcss.2003.07.007) | Low-degree polynomial thresholds for DNF provide candidate sign witnesses. Their degree alone does not upper-bound head count. |
| Sherstov (2018), [Algorithmic Polynomials](https://eccc.weizmann.ac.il/report/2018/010/) | Constructive approximants can supply explicit scores. Check the approximation tolerance and the cost of realizing the polynomial. |
| Iyer et al. (2023), [On the Rational Degree of Boolean Functions and Applications](https://arxiv.org/abs/2310.08004) | Exact rational degree concerns one quotient. Our [normal form](theorems/01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md) counts sums of admissible affine quotients with a free constant. |

## Expressivity across lengths

Before using a language-recognition result, compare precision, attention rule, depth, positional encoding and the quantifier over sequence lengths. The following references provide context. The proofs in the book do not depend on these results.

| Reference | Distinction to check |
|---|---|
| Pérez, Barceló and Marinkovic (2021), [Attention is Turing-Complete](https://www.jmlr.org/papers/v22/20-302.html) | Hard attention and the computation model used in the simulation. |
| Hahn (2020), [Theoretical Limitations of Self-Attention in Neural Sequence Models](https://aclanthology.org/2020.tacl-1.11/) | Language recognition as lengths grow and the assumptions on output separation. |
| Bhattamishra, Patel and Goyal (2020), [On the Computational Power of Transformers](https://aclanthology.org/2020.conll-1.37/) | The role of residual paths and repeated computation. |
| Chiang, Cholak and Pillay (2023), [Tighter Bounds on the Expressivity of Transformer Encoders](https://proceedings.mlr.press/v202/chiang23a.html) | The logic upper-bounds fixed-precision encoders. Its realization uses a broader encoder class. |
| Merrill and Sabharwal (2023), [A Logic for Expressing Log-Precision Transformers](https://proceedings.neurips.cc/paper_files/paper/2023/hash/a48e5877c7bf86a513950ab23b360498-Abstract-Conference.html) | Logarithmic precision is a computational resource. The present model uses real coefficients. |

## Maintaining this review

This review consolidates the [original survey](https://github.com/VerifiedMechanisms/xorformer/blob/17c959e6f234dce1a613aa3670839f0f9610c5dd/literature_survey.md) and draws on the [article bibliography](artifacts/automlr/references.bib). Keep one row per work, with a stable link, date and the distinction that matters for head count. Cite specific versions when a theorem changes. Preserve the earlier locator in the comparison note.

When a proof uses a paper, give its theorem number, state the assumptions in the book's notation and show where each is checked. Link back from the chapter. When a paper supplies context, identify what differs and which local argument establishes the claim. Check the links in both directions after a chapter moves.

[Book contents](theorems/README.md) · [Definitions](definitions/README.md) · [Result index](theorems.md)
