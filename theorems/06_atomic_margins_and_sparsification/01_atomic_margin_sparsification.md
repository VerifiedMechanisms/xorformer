# Theorem 6.1. Atomic-margin sparsification

## Statement

Let $n\in\mathbb{Z}_{\geq1}$ and $f:\Omega_n\to\lbrace0,1\rbrace$, where $\Omega_n=\lbrace0,1\rbrace^n$ and $y_x=2f(x)-1$. Suppose that [Definition 6.1](../../definitions/6_01_atomic_margins.md) supplies an atomic-margin certificate

$$ u(x)=\sum_{j\in J}p_j a_j(x),\qquad \Phi(x)=c+\Lambda u(x),\qquad y_x\Phi(x)\geq\gamma\gt0, $$

where $J$ is finite and nonempty, $p_j\geq0$, $\sum_jp_j=1$, every $a_j$ is a genuine atom with $\lVert a_j\rVert_{\infty}\leq1$, and $\Lambda\gt0$.

Set

$$ m=\left\lceil32(n+1)\left(\frac{\Lambda}{\gamma}\right)^2\right\rceil. $$

There are indices $j_1,\ldots,j_m\in J$, with repetitions allowed, such that the score

$$ \widetilde\Phi(x)=c+\frac{\Lambda}{m}\sum_{\ell=1}^{m}a_{j_\ell}(x) $$

is realizable with $m$ heads and satisfies

$$ \max_{x\in\Omega_n}|\widetilde\Phi(x)-\Phi(x)|\leq\frac{\gamma}{2},\qquad y_x\widetilde\Phi(x)\geq\frac{\gamma}{2}\gt0. $$

Consequently,

$$ H^{\ast}(f)\leq m\leq33(n+1)\left(\frac{\Lambda}{\gamma}\right)^2 $$

when $f$ is nonconstant. The real-valued head bound also holds for constants, whose head complexity is zero.

Every nonconstant Boolean function has a finite atomic-margin certificate. Its atomic condition number satisfies

$$ 1\leq\kappa_{\mathrm{atom}}(f)\lt\infty,\qquad H^{\ast}(f)\leq33(n+1)\kappa_{\mathrm{atom}}(f)^2. $$

The constants are explicit sufficient choices. They need not be optimal.

## Proof

### A finite sampling estimate

We first record the bounded-variable estimate used below. Let $Z$ be a real random variable with finite support in $[-1,1]$, and let $Z_1,\ldots,Z_m$ be independent copies. For every $\varepsilon\gt0$,

$$ \Pr\left(\left|\frac1m\sum_{\ell=1}^{m}Z_\ell-\mathbb E Z\right|\geq\varepsilon\right)\leq2\exp\left(-\frac{m\varepsilon^2}{2}\right). $$

**Reason.** Define $\psi(t)=\log\mathbb E\exp(t(Z-\mathbb E Z))$. The expectation is a positive finite sum, so it can be differentiated. Its logarithm has $\psi(0)=\psi'(0)=0$, and $\psi''(t)$ is the variance of $Z$ under probabilities proportional to its original probabilities times $\exp(tZ)$. These probabilities still place $Z$ in $[-1,1]$. Its variance is at most its second moment, which is at most one. Integrating $\psi''(t)\leq1$ twice from zero gives

$$ \mathbb E\exp(t(Z-\mathbb E Z))\leq\exp(t^2/2)\qquad(t\geq0). $$

Independence and Markov's inequality therefore give, for $t\gt0$,

$$ \Pr\left(\sum_{\ell=1}^{m}(Z_\ell-\mathbb E Z)\geq m\varepsilon\right)\leq\exp(-tm\varepsilon+mt^2/2). $$

Taking $t=\varepsilon$ gives the upper tail. Applying the same argument to $-Z$ gives the lower tail. Adding the two bounds proves the estimate.

### Approximate every input at once

Draw $j_1,\ldots,j_m$ independently from $J$ with probabilities $p_j$, and define

$$ \widetilde u(x)=\frac1m\sum_{\ell=1}^{m}a_{j_\ell}(x). $$

For a fixed input $x$, the random atom value $a_j(x)$ belongs to $[-1,1]$ and has expectation $u(x)$. The sampling estimate applies at that input. A union bound over all $2^n$ inputs gives

$$ \Pr\left(\max_{x\in\Omega_n}|\widetilde u(x)-u(x)|\geq\varepsilon\right)\leq2^{n+1}\exp\left(-\frac{m\varepsilon^2}{2}\right). $$

Choose $\varepsilon=\gamma/(2\Lambda)$. Since $m\geq32(n+1)(\Lambda/\gamma)^2$,

$$ \frac{m\varepsilon^2}{2}=\frac{m\gamma^2}{8\Lambda^2}\geq4(n+1). $$

The failure probability is thus at most $2^{n+1}\exp(-4(n+1))\lt1$. Some finite sample therefore satisfies $|\widetilde u(x)-u(x)|\lt\gamma/(2\Lambda)$ simultaneously at every input.

With $\widetilde\Phi=c+\Lambda\widetilde u$, this yields the stated score error bound. For every input,

$$ \begin{aligned} y_x\widetilde\Phi(x)&=y_x\Phi(x)+y_x\bigl(\widetilde\Phi(x)-\Phi(x)\bigr) \cr &\geq\gamma-|\widetilde\Phi(x)-\Phi(x)| \cr &\geq\gamma/2\gt0. \end{aligned} $$

The values have been approximated, and all Boolean labels are preserved exactly.

### Convert the sampled atoms into heads

The coefficient $\Lambda/m$ can be absorbed into each sampled atom's numerator. Scaling an admissible numerator by a real scalar preserves its admissibility: a nonconstant denominator allows every numerator, while a constant denominator requires uniformly signed or zero slopes, a condition preserved by scaling.

Thus $\widetilde\Phi$ is a constant plus $m$ admissible ratios. [Theorem 1.4](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md) realizes this score with $m$ heads, using shared embeddings and unrestricted finite width. Repeated sample indices cause no difficulty; combining repeated contributions may reduce the head count further. The strict signs proved above give $H^{\ast}(f)\leq m$.

### Normalize the ratio and remove the ceiling

Suppose $f$ is nonconstant. Choose a true input $x_+$ and a false input $x_-$. Their margin inequalities imply

$$ \Lambda\bigl(u(x_+)-u(x_-)\bigr)\geq2\gamma. $$

A convex combination of normalized atoms has values in $[-1,1]$, so the left-hand side is at most $2\Lambda$. Hence $\Lambda/\gamma\geq1$.

Set $A=(n+1)(\Lambda/\gamma)^2$. Then $A\geq1$, and

$$ H^{\ast}(f)\leq\lceil32A\rceil\leq32A+1\leq33A. $$

If $f$ is constant, an empty atom sum with a nonzero bias already classifies it. Its head complexity is zero, so the real-valued bound holds as well.

### Existence of finite certificates

By [Corollary 4.3](../04_constructive_upper_bounds/03_universal_head_bound.md), every Boolean function has a finite head representation. The normal form writes a strictly classifying score as

$$ \Phi(x)=c+\sum_{j=1}^{H}\phi_j(x), $$

with genuine atoms $\phi_j$. Remove any atom whose values vanish on the cube. For a nonconstant function at least one atom remains. Put

$$ s_j=\lVert\phi_j\rVert_{\infty}\gt0,\qquad \Lambda=\sum_j s_j,\qquad a_j=\phi_j/s_j,\qquad p_j=s_j/\Lambda. $$

Every $s_j$ is finite because the cube is finite and every atom denominator is positive there. The normalized functions $a_j$ are genuine atoms, their norms are one, and their weights form a finite probability distribution. They give $\Phi=c+\Lambda\sum_jp_j a_j$.

Strict classification on a finite cube also supplies a positive margin:

$$ \gamma=\min_{x\in\Omega_n}y_x\Phi(x)\gt0. $$

These data form an atomic-margin certificate. Its ratio is finite, and every feasible ratio for a nonconstant function is at least one by the preceding argument. Therefore $1\leq\kappa_{\mathrm{atom}}(f)\lt\infty$.

For a constant function, take the zero atom, the constant bias $c=2f(x)-1$, and $\gamma=1$. Any $\Lambda\gt0$ is feasible, so the infimum of the ratios is zero.

### Pass to the infimum

Let $f$ be nonconstant and put $\kappa=\kappa_{\mathrm{atom}}(f)$. For every $\delta\gt0$, the definition of the finite infimum supplies a feasible ratio $R\lt\kappa+\delta$. The certificate bound gives

$$ H^{\ast}(f)\leq33(n+1)R^2\leq33(n+1)(\kappa+\delta)^2. $$

Letting $\delta$ decrease to zero proves the condition-number bound. This step requires no certificate attaining the infimum. $\blacksquare$

## Certificate and estimation consequence

The theorem begins with a genuine finite atomic decomposition and a positive full-cube margin. It also suggests how to search for such a certificate.

Fix an affine denominator $D(x)=C^\top x+d$ that is strictly positive on the cube and whose slopes are all strictly positive or all strictly negative. For this nonconstant denominator, every affine numerator $N(x)$ is permitted by [Definition 1.8](../../definitions/08_admissible_ratios.md). Given real pricing weights $r_x$, choosing a normalized numerator is the linear program

$$ \max_N\sum_{x\in\Omega_n}r_x\frac{N(x)}{D(x)}\qquad\text{subject to}\qquad-D(x)\leq N(x)\leq D(x)\quad(x\in\Omega_n). $$

The constraints are precisely $|N(x)/D(x)|\leq1$, and the objective and constraints are linear in the numerator coefficients. The strict orientation qualification matters: a constant denominator imposes the additional numerator-slope restriction from Definition 1.8.

At fixed scale, one can maximize the margin over a finite nonempty library of normalized atoms by a linear program in the convex weights, bias and margin. For a nonconstant target the scale bounds the margin from above. For a constant target the free bias makes the objective unbounded, and zero heads already suffice. One may enlarge the library by pricing numerators for candidate denominators. Choosing denominators remains a separate nonlinear search.

If a proposed finite decomposition has rational coefficients and admissible denominators, evaluating it on every cube vertex with exact arithmetic can certify a positive margin and an upper bound on head complexity. Rounding or rationalizing a numerical candidate requires this check again. The sampling theorem guarantees existence of a short representation from a verified margin certificate; unsuccessful numerical search does not establish a head lower bound.

## Source and further reading

This theorem reorganizes the statement, atomic condition number, and certificate consequence of [autoresearch Result 195](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/02_complexity_measure_upper_bounds/195_atomic_margin_sparsification.md).

Result 195 describes both an approximate Carathéodory argument and finite sampling. The proof here develops the sampling argument and keeps the explicit coefficients $32$ and $33$.

Later results, including sharper constants and further margin refinements, are developed in the pinned [refinement report](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/artifacts/theorem-subsumption/atomic-margin-refinement.md) and [strengthening report](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/artifacts/theorem-subsumption/atomic-strengthenings.md).

## Dependencies

**Definitions**

- [Definition 1.2. Score](../../definitions/02_score.md).
- [Definition 1.3. Classification](../../definitions/03_classification.md).
- [Definition 1.5. Head complexity](../../definitions/05_head_complexity.md).
- [Definition 1.6. Atoms](../../definitions/06_atoms.md).
- [Definition 1.8. Admissible ratios](../../definitions/08_admissible_ratios.md).
- [Definition 6.1. Output-normalized atomic margins](../../definitions/6_01_atomic_margins.md).

**Results**

- [Theorem 1.4. Exact linear-fractional normal form](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md).
- [Corollary 4.3. Universal head bound](../04_constructive_upper_bounds/03_universal_head_bound.md), used to prove that the condition-number feasible set is nonempty.

The sampling estimate is proved above from finite probability, elementary differentiation, independence, and Markov's inequality. A finite union bound provides the simultaneous guarantee.
