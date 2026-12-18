# Theorem 3.6. Partition sign rank bounds the head count

## Statement

Let a nonconstant Boolean function $f$ be computed by $H$ heads. For a partition into blocks $I,J$, write $u,v$ for assignments to the respective blocks and let $r$ be its [partition sign rank (Definition 3.2)](../../definitions/3_02_sign_rank.md). Put $B(k,H)=\sum_{i=0}^{\min(k,H)}\binom{k}{i}$. Then

$$ r\leq\min\lbrace 2^{H+1}-2,B(|I|,H),B(|J|,H)\rbrace,\qquad H^{\ast}(f)\geq\lceil\log_2(r+2)\rceil-1. $$

## Proof

We have $H\geq1$ by [Proposition 2.1](../02_elementary_exact_results/01_zero_head_constants.md). Use [Theorem 1.4](../01_foundations_and_normal_form/04_exact_linear_fractional_normal_form.md) and absorb the bias into the first numerator by adding the bias times its denominator. As in [Theorem 2.7](../02_elementary_exact_results/07_threshold_degree_head_bound.md), clearing the positive denominators produces a polynomial with the desired signs,

$$ P=\sum_{h=1}^H N_h\prod_{g\neq h}D_g. $$

Its evaluation matrix has rank at least $r$. Multilinearize on the cube. Grouping terms by their monomial on the first block expresses the matrix as at most $B(|I|,H)$ outer products. Grouping on the second block gives the other binomial bound.

For a sharper bound when the blocks are large, introduce a formal variable $z$. The coefficient of $z$ in $\prod_h(D_h+zN_h)$ is exactly $P$. Each factor splits as $a_h(u,z)+b_h(v,z)$ by assigning the constant terms to the first block. Expand the product according to which factors contribute their first block. For each subset $T$ of heads, the corresponding term is

$$ A_T(u,z)B_T(v,z)=\prod_{h\in T}a_h(u,z)\prod_{h\notin T}b_h(v,z). $$

The coefficient of $z$ is the sum of the linear coefficient of $A_T$ times the constant coefficient of $B_T$ and the reverse pairing. These are two outer products. For the empty and full subsets one factor is identically one, giving at most one outer product each. Summing ranks gives

$$ r\leq 2(2^H-2)+2=2^{H+1}-2. $$

Solving for the integer $H$ gives the stated lower bound for every feasible count and hence for the minimum. $\blacksquare$

## Limitation

For a positive integer $h$, the logarithmic bound can rule out $h$ heads only if $r\geq2^{h+1}-1$. Rank is bounded by the smaller matrix dimension, so both blocks must contain at least $h+1$ bits. In particular this argument requires $n\geq2h+2$. This restriction concerns the logarithmic bound alone.

## Dependencies

The normal form and denominator clearing are cited in the proof. The coefficient argument reorganizes [Result 028, Lemma 4](https://github.com/VerifiedMechanisms/xorformer/blob/f4781edee561d9a1d1d020cea43d4f81058f4a24/theorems/02_complexity_measure_upper_bounds/028_restrictions_and_sign_rank.md).
