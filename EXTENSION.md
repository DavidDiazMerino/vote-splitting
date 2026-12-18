# A quota-dependent bound with arbitrarily many unit identities

David Díaz Merino · 18 December 2026 · [Band proof and code](README.md)

Consider one player of positive integer weight $a$ and $m$ other voters of weight one. A split may give rise to **any number of identities, provided at most five weigh more than one**. For every integer quota $1\le T\le m+a$, define

$$
C = \min(m+1,a,T,m+a+1-T).
$$

Write $\Phi$ for combined power after splitting and $\phi=C/(m+1)$ for power before splitting. We claim

$$
\boxed{\Phi\ge\frac{C}{m+C},\qquad \frac{\Phi}{\phi}\ge\frac{m+1}{m+C}\ge\frac{m+1}{2m+1}.}
$$

The first estimate is stronger than the last one whenever $C<m+1$. The last factor is best possible at every $m$, since $a=T=m+1$ split into ones attains it. The statement covers one original strategic voter. The number of strategic voters before the split in the full Gafni-Lavi-Tennenholtz conjecture is unrestricted.

## 1. Reduce to the power of one unit voter

Suppose $m>0$ (otherwise $\Phi=1$). Reclassify the $s$ strategic units as ordinary voters, leaving $M=m+s$ units and $r\le5$ nonunit weights $b_i$ with sum $B=a-s$. This does not change the game. By symmetry each of the $M$ units has the same power $v$. Define $c=\min(M+1,B,T,M+B+1-T)$.

It suffices to show $(M+c)v\le1$. Indeed $c\ge C-s$, so $(m+C)v\le1$ and the original strategic group has power $1-mv\ge C/(m+C)$. This implication is formalized in `Splitting.extraUnits`. If $r=0$, then $v=1/M$ immediately. For $r=1$, the single remaining identity has power $c/(M+1)\ge c/(M+c)$ since $c\ge1$. Henceforth take $2\le r\le5$.

By reversal take $T\le M+B+1-T$. If $T>M$, then $M+1\le T\le B$ and $c=M+1$. The [band certificate](README.md) gives the result for these $r$ identities and $M$ units. The two other cases follow below. `Splitting.regions` combines the three estimates conditional on their proofs and the reversal identity.

## 2. Low quotas

Suppose $t=T\le\min(M,B)$, so $c=t$. For $t\le r$, comparing each identity with a unit gives $v\le1/(M+r)\le1/(M+t)$. Otherwise put $n=M+1$, $w=n-t\ge1$ and $X=t-(r+1)\ge0$. Write $D_k(z)=z(z+1)\cdots(z+k-1)$ with $D_0=1$. For each nonempty proper subset $S$ of the identities put

$$
y_i=\min(b_i/t,1),\qquad h_S=\max(0,1-\sum_{i\in S} y_i).
$$

The number of units preceding a pivotal unit after $S$ is $t-1-b_S$. As in the band argument, the numerator for this event with denominator $D_r(n)$ is $D_k(t h_S)D_{r-k}(n-t h_S)$, where $k=|S|$. This vanishes if $b_S\ge t$. The empty subset now contributes $D_r(w)$ and the full subset contributes zero. Consequently $v\le1/(M+t)$ is equivalent to

$$
(n-1)D_r(n)-(n+t-1)\left[D_r(w)+\sum_S D_{|S|}(t h_S)D_{r-|S|}(n-t h_S)\right]\ge0.
$$

Here the sum ranges over nonempty proper subsets. Sort the $y_i$ and enlarge their domain to $0\le y_1\le\cdots\le y_r\le1$ with $\sum y_i\ge1$. Cut along the subset planes $\sum_{i\in S}y_i=1$. All $h_S$ are affine on each resulting cell.

Apply the same mixed-coefficient argument as in the band proof. Replace $h_S^j$ by the degree-$j$ elementary symmetric sum of its values on an $r$-tuple of vertices divided by $\binom rj$. Every coefficient of the resulting polynomial in $X,w$ is nonnegative, with a positive constant term. Taking independent samples with the barycentric weights recovers the polynomial at the point. In particular this case is strict when $t>r$.

| $r$ | Cells | Images | Distinct tuples |
|---:|---:|---:|---:|
| 2 | 1 | 3 | 6 |
| 3 | 4 | 7 | 50 |
| 4 | 16 | 16 | 551 |
| 5 | 91 | 43 | 11,547 |

`low.py` checks the table without subdivision. One calculation uses exact interpolation in $h$ (degree at most $r$), $X$ and $w$ (each at most $r+1$). The second multiplies the linear factors symbolically and compares every coefficient of the resulting tables, including omitted zero terms. Both tables have scale $(r+1)!^2 r!^2 60^r$ after clearing denominators in the polarized expression. The geometry is independently reconstructed by homogeneous ray intersections starting from the ordered cube simplex cut by $\sum y_i\ge1$. Its starting vertices consist of a suffix of ones or a suffix of $j$ entries $1/j$ after initial zeros.

## 3. Remaining quotas

If $B<T\le M$, the power of one unit at $T$ equals its power at $B$. This is a case of [Werby's plateau, Proposition 4.1](https://hexagonmath.org/pdf/2612.03214v1#page=7). For completeness, give every voter an independent uniform arrival time in $[0,1]$. Conditional on a fixed unit's time $p$, its predecessors have weight generating function

$$
(1-p+pz)^{M-1}\prod_i(1+p(z^{b_i}-1)).
$$

The coefficient of $z^{T-1}$ integrated over $p$ is the unit's power. Expand the product by subsets $S$ of size $j$. For $0\le l\le M-1$ the integrated coefficient of $z^l$ in $p^j(1-p+pz)^{M-1}$ is

$$
\binom{M-1}{l}\int_0^1 p^{l+j}(1-p)^{M-1-l}dp
=\frac{(M-1)!\,j!}{(M+j)!}\binom{l+j}{j}.
$$

Through degree $M-1$ these are the coefficients of a constant times $(1-z)^{-j-1}$. Multiplication by $\prod_{i\in S}(z^{b_i}-1)$ leaves a constant times $(1-z)^{-1}$ times a polynomial of degree at most $B-r$. The coefficients are therefore constant from degree $B-r$ through $M-1$. Both $B-1$ and $T-1$ lie there. Section 2 at $t=B$ now gives the desired bound since $c=B$.

## 4. Equality for the uniform retention factor

For $s=0$ the original [equality argument](README.md) applies. For $m,s>0$, equality requires $C=m+1$ and $c=C-s$. Since $T$ and its dual are both at least $m+1$, the minimum defining $c$ must be $B=m+1-s$. Thus $a=T=m+1$. If $r>0$, then $B\ge2r$ and $B<T\le M$. At quota $B$ Section 2 is strict for $r\ge2$, and the one-identity comparison is strict for $B\ge2$. The plateau transfers strictness to $T$. Hence $r=0$ and all identities are units.

In summary, for $m>0$ equality in the last retention bound occurs precisely for the all-unit split with $a=T=m+1$, or when $m=1$ and the two identities both weigh $T-1$. When $m=0$ equality always holds.

`extras.py` supplies a separate check on 690,046 parameter choices, including 474,255 with more than five identities. The exact coefficient tests and mathematical reductions establish the unrestricted parameter ranges. The proof is computer-assisted and only partially formalized in Lean.
