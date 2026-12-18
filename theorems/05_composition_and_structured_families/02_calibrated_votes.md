# Theorem 5.2. Calibrated votes

## Statement

Let $n\geq1$ and $s\geq0$ be integers. Suppose a Boolean function $f$ is defined by a [calibrated threshold vote (Definition 5.1)](../../definitions/5_01_calibrated_votes.md), with vote score $V$, weights $c_0,\ldots,c_s$, positive margin $\mu$, atoms $\phi_1,\ldots,\phi_s$, and weighted error budget $E\lt\mu$.

The score

$$ \widetilde V(x)=c_0+\sum_{j=1}^{s}c_j\phi_j(x) $$

is realizable with $s$ heads and classifies $f$. More precisely, its signed margin satisfies

$$ (2f(x)-1)\widetilde V(x)\geq\mu-E\gt0 \qquad\text{for every }x\in\lbrace0,1\rbrace^n. $$

Consequently,

$$ H^{\ast}(f)\leq s. $$

## Proof

### The error budget preserves the vote signs

For every input, the certificate's feature errors give

$$ \begin{aligned} \lvert\widetilde V(x)-V(x)\rvert &=\left\lvert\sum_{j=1}^{s}c_j(\phi_j(x)-T_j(x))\right\rvert \cr &\leq\sum_{j=1}^{s}\lvert c_j\rvert\lvert\phi_j(x)-T_j(x)\rvert \cr &\leq\sum_{j=1}^{s}\lvert c_j\rvert\epsilon_j=E. \end{aligned} $$

Put $y_x=2f(x)-1$. Since the vote is strict, $y_x\in\lbrace-1,1\rbrace$ and $y_xV(x)=\lvert V(x)\rvert\geq\mu$. Therefore

$$ y_x\widetilde V(x)\geq y_xV(x)-\lvert\widetilde V(x)-V(x)\rvert\geq\mu-E\gt0. $$

This proves the stated retained margin and both classification signs.

### The weighted atoms give actual heads

An atom multiplied by any real scalar remains an atom: multiply its numerator parameters $\eta$, $\delta$, and all $m_i$ by that scalar, while keeping its positive denominator parameters $\gamma$, $\alpha$, and all $\rho_i$ fixed. This includes negative scalars and zero.

Thus each $c_j\phi_j$ is an atom, and $\widetilde V$ is a constant plus $s$ atoms. The [exact linear-fractional normal form (Theorem 1.4)](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md) realizes this score with $s$ heads. Together with strict sign preservation, this proves $H^{\ast}(f)\leq s$.

When $s=0$, the sums are empty, $E=0$, and $V=\widetilde V=c_0\neq0$. The zero-head case of the same normal form realizes this constant score. $\blacksquare$

## Worked example. A calibrated conjunction

For two Boolean features, the vote

$$ V(x)=T_1(x)+T_2(x)-\frac32 $$

classifies their conjunction. Its possible values are $-3/2$, $-1/2$, and $1/2$, so its margin is at least $1/2$. If two supplied atoms satisfy the uniform indicator errors in Definition 5.1 with

$$ \epsilon_1+\epsilon_2\lt\frac12, $$

then Theorem 5.2 gives a two-head realization of the conjunction's labels.

The approximation hypotheses must be checked for these particular indicators. A head that classifies an individual feature can have arbitrary positive and negative score magnitudes, so its classification alone does not establish the required indicator error bound.

## Dependencies

**Definitions**

- [Definition 1.2. Score](../../definitions/02_score.md).
- [Definition 1.3. Classification](../../definitions/03_classification.md).
- [Definition 1.5. Head complexity](../../definitions/05_head_complexity.md).
- [Definition 1.6. Atoms](../../definitions/06_atoms.md).
- [Definition 5.1. Calibrated threshold votes](../../definitions/5_01_calibrated_votes.md).

**Results**

- [Theorem 1.4. Exact linear-fractional normal form](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md).

## Source

This theorem reorganizes [autoresearch result 085, Calibrated Threshold-Vote Upper Bound](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/04_recursions_and_cost_invariants/085_calibrated_threshold_vote_upper_bound.md). Its proof retains the separate feature error allowances, arbitrary real vote weights, and strict margin budget. The retained-margin formula records the quantitative conclusion of the same estimate.
