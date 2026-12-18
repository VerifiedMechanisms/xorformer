# Parity across input lengths

**Source.** Kozachinskiy, Steifer and Wałȩga, *Parity, Sensitivity, and Transformers*. The [first version](https://arxiv.org/abs/2602.05896v1) gives a one-layer, one-head obstruction. The [third version](https://arxiv.org/pdf/2602.05896v3) bounds average sensitivity in Theorem 3 and deduces the one-layer impossibility in Corollary 4. The [archived copy on main](https://github.com/VerifiedMechanisms/xorformer/blob/17c959e6f234dce1a613aa3670839f0f9610c5dd/references/2602.05896v1.pdf) is version 1.

## Which quantifier changes?

The paper asks whether one transformer works for all lengths. Here a designer can choose fresh parameters and widths at each length, within the [specified model](../definitions/01_model.md). The local argument asks whether a fixed head budget suffices even after this freedom is granted.

For this model, [Theorem 2.9](../theorems/02_elementary_exact_results/09_exact_symmetric_head_complexity.md) makes the answer visible on a line. List the labels in order of Hamming weight. Each of the $n$ gaps changes sign for parity, so [Corollary 2.10](../theorems/02_elementary_exact_results/10_parity_complexity.md) gives

$$ H^{\ast}(\mathrm{PARITY}_n)=n. $$

For any proposed head budget $H$, choose $n=H+1$. Even a classifier designed specifically for this length exceeds the budget. This deduction uses the fixed query and affine readout of the book. It leaves the paper's average-sensitivity theorem as a separate result.

## What changes with the readout?

[Hsu (2026), Theorem 1](https://arxiv.org/pdf/2605.12171v1) permits rational post-processing of degree at most $p$ and proves that sign-representing parity requires $hp\geq n/4$, with $h$ heads. Lemma 1 represents the coordinates of one head by quotients of degree at most two. Lemma 2 tracks the degree through the rational readout.

Two details sharpen the argument in this book. The fixed query makes the forms in [Theorem 1.4](../theorems/01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md) affine in the bits. The final score is a sum of those ratios plus a constant, with positive denominators. Clearing them preserves the signs and gives degree at most $h$ by [Theorem 2.7](../theorems/02_elementary_exact_results/07_threshold_degree_head_bound.md). The parity lower bound is then $h\geq n$. The matching construction comes from the symmetric theorem.

[Chapter 2](../theorems/02_elementary_exact_results/README.md) · [Literature review](../literature_survey.md)
