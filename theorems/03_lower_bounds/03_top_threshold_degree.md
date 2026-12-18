# Proposition 3.3. Top threshold degree characterizes parity

## Statement

Let $n\in\mathbb{Z}_{\geq1}$ and let $f:\lbrace0,1\rbrace^n\to\lbrace0,1\rbrace$. Its [threshold degree (Definition 2.5)](../../definitions/14_threshold_degree.md) satisfies

$$ \deg_{\pm}(f)=n \quad\Longleftrightarrow\quad f=\mathrm{PARITY}_n\ \text{or}\ f=1-\mathrm{PARITY}_n, $$

where [parity (Definition 2.9)](../../definitions/20_parity.md) is one on inputs of odd Hamming weight. Every other Boolean function has threshold degree at most $n-1$.

## Proof

### Sign coordinates and parity

Change coordinates by $z_i=1-2x_i$ and write $[n]=\lbrace1,\ldots,n\rbrace$. The inverse substitution is $x_i=(1-z_i)/2$. Both substitutions are affine, so they preserve the minimum degree of a [strict sign representation (Definition 2.4)](../../definitions/13_strict_sign_representation.md).

Define the target sign on the sign cube by

$$ q(z)=2f\left(\frac{1-z_1}{2},\ldots,\frac{1-z_n}{2}\right)-1, \qquad z\in\lbrace-1,1\rbrace^n. $$

A polynomial $P$ represents these signs precisely when $q(z)P(z)\gt0$ at every point of the sign cube. Put

$$ \chi_S(z)=\prod_{i\in S}z_i \qquad (S\subseteq[n]), $$

with empty product one. Odd parity has target sign $-\chi _{[n]}$, and its complement has target sign $\chi _{[n]}$. By [Corollary 2.10](../02_elementary_exact_results/10_parity_complexity.md), parity has threshold degree $n$. Negating a sign polynomial exchanges the two labels without changing its degree, so the complement also has threshold degree $n$.

### Removing the top-degree term

Suppose now that $q$ is neither $\chi _{[n]}$ nor $-\chi _{[n]}$. Let $\mathbb{E}$ denote uniform averaging over the sign cube. The characters satisfy

$$ \mathbb{E}[\chi_S\chi_T]=\begin{cases}1,&S=T,\cr 0,&S\neq T.\end{cases} $$

Indeed, their product is the product of the coordinates belonging to exactly one of $S$ and $T$. If this set is nonempty, flipping any coordinate in it pairs each value with its negative. The characters are therefore orthonormal. There are $2^n$ of them, the dimension of the space of real functions on the cube, so they form a basis.

Consequently the multilinear polynomial

$$ Q(z)=\sum_{S\subseteq[n]}\widehat q(S)\chi_S(z), \qquad \widehat q(S)=\mathbb{E}[q\chi_S], $$

agrees with $q$ at every cube point. Its only possible term of degree $n$ is the full product. Write its coefficient as

$$ \rho=\widehat q([n])=\mathbb{E}[q\chi _{[n]}]. $$

The function $q\chi _{[n]}$ takes values in $\lbrace-1,1\rbrace$. It is not constant, since $q\neq\pm\chi _{[n]}$, so $\lvert\rho\rvert\lt1$. Remove this coefficient by defining

$$ P(z)=Q(z)-\rho\chi _{[n]}(z)=\sum_{S\subsetneq[n]}\widehat q(S)\chi_S(z). $$

This polynomial has degree at most $n-1$. On the cube, $Q=q$, and hence

$$ \begin{aligned} q(z)P(z)&=q(z)^2-\rho q(z)\chi _{[n]}(z)\cr &=1-\rho q(z)\chi _{[n]}(z)\cr &\geq1-\lvert\rho\rvert\cr &\gt0.\end{aligned} $$

Thus $P$ strictly represents the target signs. Substituting $z_i=1-2x_i$ gives a strict sign representation of $f$ of degree at most $n-1$. This proves the converse. The argument also covers $n=1$, when the two functions other than parity and its complement are constants. $\blacksquare$

## What this says about head lower bounds

[Theorem 2.7](../02_elementary_exact_results/07_threshold_degree_head_bound.md) gives $H^{\ast}(f)\geq\deg _{\pm}(f)$. The lower bound supplied by that theorem never exceeds $n$, and it reaches $n$ only for parity and its complement. This places a limit on this particular method, not on head complexity itself.

[Theorem 3.1](01_counting_lower_bound.md) counts all classifiers with a bounded head count. It shows that almost all Boolean functions need exponentially many heads, even though their threshold degree is at most $n$.

## Dependencies

- [Definition 2.4. Strict sign representation](../../definitions/13_strict_sign_representation.md).
- [Definition 2.5. Threshold degree](../../definitions/14_threshold_degree.md).
- [Definition 2.9. Parity](../../definitions/20_parity.md).
- [Corollary 2.10. Parity complexity](../02_elementary_exact_results/10_parity_complexity.md), for the degree of parity. The character-basis argument needed for the converse is proved above.
- [Theorem 2.7. Threshold-degree head bound](../02_elementary_exact_results/07_threshold_degree_head_bound.md), used only in the interpretation after the proof.

## Source

Reorganized from [Top threshold degree is only parity](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/01_foundations_and_normal_form/027_top_threshold_degree.md). The polynomial extension is explicit here so that subtracting the top character is an operation on a polynomial, with its agreement with the Boolean function stated separately.
