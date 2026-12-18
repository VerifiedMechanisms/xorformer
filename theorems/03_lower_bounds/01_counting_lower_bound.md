# Theorem 3.1. Counting lower bound for head complexity

## Statement

Let $n\in\mathbb{Z}_{\geq1}$, put $N=2^n$, and let $H$ be a nonnegative integer. Using [head complexity (Definition 1.5)](../../definitions/05_head_complexity.md), define

$$ \mathcal{F} _{n,H}=\lbrace f:\lbrace0,1\rbrace^n\to\lbrace0,1\rbrace:H^{\ast}(f)\leq H\rbrace, \qquad W(n)=\max_{f:\lbrace0,1\rbrace^n\to\lbrace0,1\rbrace}H^{\ast}(f). $$

The maximum uses the same infinity convention as Definition 1.5. The lower bound does not require a universal upper bound in advance.

There are exactly two functions in $\mathcal{F} _{n,0}$, the constants. For $H\geq1$, set $p=1+2H(n+1)$. Then

$$ \lvert\mathcal{F} _{n,H}\rvert\leq\begin{cases}\min\left\lbrace2^N,\left(\dfrac{4e(H+1)N}{p}\right)^p\right\rbrace,&p\leq N,\cr 2^N,&p\gt N.\end{cases} $$

In particular, throughout the range $1\leq H\leq2^n$,

$$ \lvert\mathcal{F} _{n,H}\rvert\leq2^{35n^2H}. $$

> **Interpretation.** The proof counts truth tables. Its corollary shows that a uniformly chosen Boolean function is very unlikely to admit a small classifier.

## Proof

### From heads to affine fractions

The zero-head case follows directly from [Theorem 1.4](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md). With no ratios, the score is constant. Its strictly positive and strictly negative choices give exactly the two constant Boolean functions.

Now let $H\geq1$ and suppose $f\in\mathcal{F} _{n,H}$. The same normal-form theorem gives a score with $K\leq H$ admissible ratios. Add $H-K$ copies of the zero ratio $0/1$. This ratio is [admissible (Definition 1.8)](../../definitions/08_admissible_ratios.md), and adding it leaves the score unchanged. We can therefore use one family with exactly $H$ ratio slots to count all functions computable with at most $H$ heads.

Each such score belongs to the larger family

$$ S(x)=c+\sum_{h=1}^{H}\frac{A_h(x)}{B_h(x)}, \qquad A_h(x)=a_{h,0}+\sum_{i=1}^{n}a_{h,i}x_i, \qquad B_h(x)=b_{h,0}+\sum_{i=1}^{n}b_{h,i}x_i, $$

where the numerator and denominator are real affine forms and $B_h(x)\gt0$ on the cube. We temporarily drop the other admissibility restrictions. This enlarges the family and therefore cannot decrease the count that bounds it.

There are $p=1+2H(n+1)$ real coefficients. These consist of the constant $c$ and $n+1$ coefficients for each numerator and denominator. Denote their vector by $\theta\in\mathbb{R}^p$.

### Polynomial signs in the parameters

Fix an input $x\in\lbrace0,1\rbrace^n$. Clearing denominators gives the polynomial

$$ P_x(\theta)=c\prod_{h=1}^{H}B_h(x)+\sum_{h=1}^{H}A_h(x)\prod_{\substack{1\leq j\leq H\cr j\neq h}}B_j(x). $$

For this fixed input, each affine value $A_h(x)$ or $B_h(x)$ is linear in the coefficient vector. The first summand has degree at most $H+1$ in $\theta$, and each remaining summand has degree at most $H$. Consequently $P_x$ has degree at most $H+1$ in the parameters.

At every parameter vector belonging to an actual score,

$$ P_x(\theta)=S(x)\prod_{h=1}^{H}B_h(x). $$

The product of denominators is positive. By [classification (Definition 1.3)](../../definitions/03_classification.md), the score is strictly positive on true inputs and strictly negative on false inputs. Hence the signs of the $N$ polynomials $P_x$ encode the truth table exactly, and none of their evaluated values is zero.

We may now allow $\theta$ to range over all of $\mathbb{R}^p$, even vectors that do not give positive denominators or admissible ratios. We count only polynomial sign patterns at vectors where every $P_x$ is nonzero. Every original truth table occurs among these patterns, although the enlarged family may produce additional patterns.

### Applying Warren's theorem

We use the following strict-sign form of Warren's theorem. If $N\geq p\geq1$ real polynomials in $p$ real variables have degree at most $d\geq1$, then the number of vectors of signs in $\lbrace-1,1\rbrace^N$ that they realize is at most

$$ \left(\frac{4edN}{p}\right)^p. $$

Only evaluations at which all the polynomials are nonzero are counted. The original reference is Warren's Theorem 3. An accessible statement is Theorem 23 in Alon, Moran, and Yehudayoff. Full references appear below.

Apply this with

$$ N=2^n, \qquad d=H+1, \qquad p=1+2H(n+1). $$

All degree, dimension, and strictness hypotheses were verified above. When $p\leq N$, Warren's theorem gives the stated factor. The total number of Boolean truth tables is $2^N$, so we may also take the minimum with this trivial bound.

When $p\gt N$, we do not apply Warren's theorem. The bound $2^N$ remains valid. This covers every $H\geq1$, including $H\gt2^n$.

### A uniform exponential estimate

Assume $1\leq H\leq2^n=N$. Since $n\geq1$,

$$ p=1+2H(n+1)\leq5nH, \qquad H+1\leq2N. $$

If $p\leq N$, use $4e\lt16$ and $p\geq1$ to obtain

$$ \log_2\left(\frac{4e(H+1)N}{p}\right)\leq2n+5\leq7n. $$

The logarithm of Warren's bound is therefore at most

$$ p\log_2\left(\frac{4e(H+1)N}{p}\right)\leq35n^2H. $$

If $p\gt N$, the trivial estimate instead gives

$$ \log_2\lvert\mathcal{F} _{n,H}\rvert\leq N\lt p\leq5nH\leq35n^2H. $$

Thus $\lvert\mathcal{F} _{n,H}\rvert\leq2^{35n^2H}$ in both regimes. $\blacksquare$

## Corollary. Typical and worst-case lower bounds

Choose $f$ uniformly from all $2^{2^n}$ Boolean truth tables. For $1\leq H\leq 2^n$,

$$ \mathbb{P}[H^{\ast}(f)\leq H]\leq\min\left\lbrace1,2^{35n^2H-2^n}\right\rbrace. $$

For the explicit threshold $h_n=\left\lfloor2^n/(70n^2)\right\rfloor$, including the cases where $h_n=0$, we have

$$ \mathbb{P}[H^{\ast}(f)\leq h_n]\leq2^{-2^{n-1}}, \qquad W(n)\gt h_n. $$

Thus almost all Boolean functions, and in particular the worst case, require $\Omega(2^n/n^2)$ heads. More generally, for every nonnegative integer sequence $H_n=o(2^n/n^2)$, the fraction of truth tables in $\mathcal{F} _{n,H_n}$ tends to zero as $n\to\infty$.

**Proof.** Divide the count by the total $2^N$ to obtain the probability bound for $1\leq H\leq N$. If $h_n\geq1$, then $h_n\leq N$ and

$$ 35n^2h_n\leq\frac{N}{2}, \qquad \mathbb{P}[H^{\ast}(f)\leq h_n]\leq2^{-N/2}=2^{-2^{n-1}}. $$

If $h_n=0$, use the exact zero-head count instead. Since $N\geq2$,

$$ \mathbb{P}[H^{\ast}(f)\leq h_n]=\frac{2}{2^N}=2^{1-N}\leq2^{-N/2}. $$

The stated probability estimate therefore holds for every $n\geq1$. Its right-hand side is strictly less than one, so at least one truth table has $H^{\ast}(f)\gt h_n$. Hence $W(n)\gt h_n$. Because head counts are integers or infinity, the event $H^{\ast}(f)\gt h_n$ also implies $H^{\ast}(f)\gt2^n/(70n^2)$. This proves the typical and worst-case asymptotic lower bounds.

Finally, let $H_n=o(2^n/n^2)$ be any sequence of nonnegative integers. Eventually $H_n\leq2^n$. Combining the positive-head estimate with the zero-head count yields

$$ \mathbb{P}[H^{\ast}(f)\leq H_n]\leq2^{1+35n^2H_n-2^n}=2^{-2^n+o(2^n)}, $$

which tends to zero. $\blacksquare$

## Why counting goes beyond threshold degree

Multilinear interpolation on the cube bounds every threshold degree by $n$. The argument here instead fixes each input and regards the cleared score as a polynomial in its coefficients. Bounding the number of simultaneous sign patterns shows that the whole family with few heads cannot cover all truth tables.

The degree bound $H+1$ in this proof is a degree in the parameters. It is distinct from the degree at most $H$ in the input variables used in the threshold-degree lower bound.

## Dependencies

- [Definition 1.3. Classification](../../definitions/03_classification.md), for strict signs.
- [Definition 1.5. Head complexity](../../definitions/05_head_complexity.md), including the zero-head and infinity conventions.
- [Definition 1.7. Real affine forms](../../definitions/07_real_affine_forms.md).
- [Definition 1.8. Admissible ratios](../../definitions/08_admissible_ratios.md), for positive denominators and zero-ratio padding.
- [Theorem 1.4. Exact linear-fractional normal form](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md).
- Warren's strict sign-pattern theorem, stated and specialized above.

## Formal correspondence

The [counting module](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/formalization/HeadComplexity/Results/CountingLowerBound.lean) proves the reduction to strict sign patterns. The finite count, density estimate and worst-case lower bound take `WarrenStrictSignPatternBound` as an explicit hypothesis. The asymptotic statements here follow from those finite inequalities. The module does not prove Warren's analytic theorem.

## References and source

- Hugh E. Warren, [Lower bounds for approximation by nonlinear manifolds](https://doi.org/10.1090/S0002-9947-1968-0226281-1), *Transactions of the American Mathematical Society* **133**(1), 167–178 (1968), Theorem 3.
- Noga Alon, Shay Moran, and Amir Yehudayoff, [Sign rank versus VC dimension](https://proceedings.mlr.press/v49/alon16.pdf), *Proceedings of the 29th Conference on Learning Theory*, PMLR **49**, 47–80 (2016), Appendix C.2, Theorem 23, for an accessible statement of Warren's inequality and its strict-sign convention.
- [Original counting lower bound note](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/01_foundations_and_normal_form/026_counting_lower_bound.md), reorganized here with explicit zero-ratio padding, the zero-head case, and a proof of the constant $35$.
