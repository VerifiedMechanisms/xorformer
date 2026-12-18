# Definition 3.2. Partition sign rank

Split the coordinates of a Boolean function $f$ into disjoint blocks $I,J$ covering all inputs. Write $u$ for the bits in $I$ and $v$ for those in $J$. The **sign matrix** has entries $\Sigma(u,v)=2f(u,v)-1$.

The **partition sign rank** $\mathrm{srank}_{I,J}(f)$ is the minimum rank of a real matrix $M$ with $\Sigma(u,v)M(u,v)\gt0$ for every pair. The sign matrix itself is feasible. Allowing the magnitudes to vary can lower the rank.
