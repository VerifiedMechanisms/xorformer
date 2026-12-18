# Definition 5.1. Calibrated threshold votes

Let $n\geq1$ and $s\geq0$ be integers. Choose Boolean features $T_j:\lbrace0,1\rbrace^n\to\lbrace0,1\rbrace$ for $1\leq j\leq s$ and real weights $c_0,c_1,\ldots,c_s$. Their **vote score** is

$$ V(x)=c_0+\sum_{j=1}^{s}c_jT_j(x), $$

and its **vote margin** is

$$ \mu=\min_{x\in\lbrace0,1\rbrace^n}\lvert V(x)\rvert. $$

The vote is **strict** when $\mu\gt0$. In that case it defines a Boolean function $f$ by $f(x)=1$ exactly when $V(x)\gt0$, and $V$ [classifies](03_classification.md) $f$ with strict signs.

A **calibrated certificate** for this strict vote consists of [atoms](06_atoms.md) $\phi_1,\ldots,\phi_s$ and nonnegative error allowances $\epsilon_1,\ldots,\epsilon_s$ such that

$$ \lvert\phi_j(x)-T_j(x)\rvert\leq\epsilon_j \qquad\text{for every }x\in\lbrace0,1\rbrace^n\text{ and }1\leq j\leq s, $$

and the **weighted error budget** satisfies

$$ E=\sum_{j=1}^{s}\lvert c_j\rvert\epsilon_j\lt\mu. $$

Calibration concerns the numerical indicator values zero and one. A score that merely classifies a feature supplies its signs; the uniform approximation bound above is a separate requirement.

The case $s=0$ is included. The vote is then the nonzero constant $c_0$, its margin is $\lvert c_0\rvert$, and its error budget is zero.
