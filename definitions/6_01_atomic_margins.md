# Definition 6.1. Output-normalized atomic margins

Let $n\in\mathbb{Z}_{\geq1}$, write $\Omega_n=\lbrace0,1\rbrace^n$, and let $f:\Omega_n\to\lbrace0,1\rbrace$. Set $y_x=2f(x)-1$ for the target sign at $x$.

## Normalized atom outputs

Identify an [atom (Definition 1.6)](06_atoms.md) with its vector of values on $\Omega_n$. Its output norm is

$$ \lVert a\rVert_{\infty}=\max_{x\in\Omega_n}|a(x)|. $$

The **normalized atomic set** is

$$ \mathcal A_n=\lbrace a:\Omega_n\to\mathbb{R}:a\text{ is an atom and }\lVert a\rVert_{\infty}\leq1\rbrace. $$

Equivalently, use the [admissible ratios of Definition 1.8](08_admissible_ratios.md) for these functions. Multiplying an atom by a real scalar changes only its numerator parameters. In particular, the zero function is an atom and $\mathcal A_n$ is symmetric: $a\in\mathcal A_n$ implies $-a\in\mathcal A_n$.

The notation $\mathrm{conv}(\mathcal A_n)$ denotes the ordinary finite convex hull. Thus $u\in\mathrm{conv}(\mathcal A_n)$ means that there are a finite nonempty index set $J$, atoms $a_j\in\mathcal A_n$, and weights $p_j\geq0$ such that

$$ \sum_{j\in J}p_j=1,\qquad u(x)=\sum_{j\in J}p_j a_j(x)\quad(x\in\Omega_n). $$

This definition does not take a closure or allow an infinite mixture.

## Atomic-margin certificates

An **atomic-margin certificate** for $f$ consists of such a finite convex combination, a global bias $c\in\mathbb{R}$, a scale $\Lambda\gt0$, and a margin $\gamma\gt0$ satisfying

$$ y_x\bigl(c+\Lambda u(x)\bigr)\geq\gamma\qquad\text{for every }x\in\Omega_n. $$

Its **condition ratio** is $\Lambda/\gamma$. The normalization controls the values of individual atoms on the entire cube. The scale $\Lambda$ records the total weight of their normalized contributions, while $\gamma$ is a uniform signed margin.

The global bias is kept separate from the atomic scale. An additive constant in an individual one-head score can also be absorbed into its numerator: for an admissible ratio $N/D$, the score $b+N/D$ is $(N+bD)/D$, which remains admissible.

## Atomic condition number

The **output-normalized atomic condition number** is the infimum of all feasible condition ratios:

$$ \kappa_{\mathrm{atom}}(f)=\inf\left\lbrace\frac{\Lambda}{\gamma}:(c,\Lambda,\gamma,u)\text{ is an atomic-margin certificate for }f\right\rbrace. $$

Here the infimum of an empty feasible set is $\infty$. The infimum need not be attained. [Theorem 6.1](../theorems/06_atomic_margins_and_sparsification/01_atomic_margin_sparsification.md) proves that every nonconstant Boolean function has a finite certificate and that $1\leq\kappa_{\mathrm{atom}}(f)\lt\infty$. Constant functions have condition number zero.

Multiplying $c$, $\Lambda$, and $\gamma$ by the same positive scalar preserves the condition ratio. No norm on the attention parameters is part of this definition.
