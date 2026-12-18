# Shapley-Shubik power under false-name splitting with at most five nonunit identities

David Díaz Merino · 18 December 2026 · Game theory · Computer-assisted proof with partial Lean formalization

**Main result.** A strategic voter may split into any number of identities, provided at most five have weight greater than one. Against $m$ other unit voters the group retains at least $(m+1)/(m+C)$ times its former power, where $C$ is the minimum of the quota, its dual, the original weight and $m+1$. The uniform guarantee $(m+1)/(2m+1)$ is sharp for every $m$.

**[Read the six-page paper](output/pdf/vote-splitting.pdf)** · [Proof snapshot](https://github.com/DavidDiazMerino/vote-splitting/tree/9e425cb4563a5b89a0437434b6c95733c530481d) · **[Full extension and equality cases](EXTENSION.md)** · [Interactive example in Spanish](simulador.html) · [Literature check](PRIOR.md) · [Replay output](replay.log)

The proof below addresses the base case of at most five identities in total and includes the band certificate used in the extension. The [extension](EXTENSION.md) adds a separate low-quota certificate. Both are required for the strongest claim.

**Provenance.** David Díaz Merino directed the project. OpenAI Codex (GPT-6) developed the arguments, implemented the proofs and computational checks, searched for related work and drafted the text. No external peer review or priority claim is implied. The written research note is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Base case with at most five identities

Take $m\ge0$ unit voters and one voter of integer weight $a\ge1$. The quota $T$ is an integer from $1$ to $m+a$. Replace the latter voter by $1\le r\le5$ distinct identities of positive integer weights $b_1,\ldots,b_r$ summing to $a$. Write $\phi$ for the original voter's Shapley–Shubik power and $\Phi$ for the combined power of its identities. Then

$$
\boxed{(2m+1)\Phi \ \ge\ (m+1)\phi.}
$$

This answers the stronger part of [Werby's Question 6.1](https://hexagonmath.org/pdf/2612.03214v1#page=10) for $r=4,5$. His Theorem 1.2 treats $r\le3$ with more refined guarantees. We include these smaller cases to make the computation self-contained. The original [Gafni–Lavi–Tennenholtz conjecture](https://arxiv.org/pdf/2108.09216#page=15) concerns any number of strategic voters and unrestricted splits. The present results leave the general case open.

For example, at $m=7$, $a=T=8$, a split into four twos gives $\Phi=91/165$ against a lower bound of $8/15$. Here $\phi=1$. At $m=3$, $a=T=4$, four ones give exactly $4/7$. The bound need not be optimal at fixed $m$ and $r$.

## 1. Counting pivots

In a uniform random ordering, exactly one voter first reaches or exceeds the quota. A voter's power is the probability of doing this. Before splitting, the number of preceding units is uniform on $0,\ldots,m$. Counting the integers in that range from $T-a$ to $T-1$ gives

$$
(m+1)\phi = C(m,a,T) = \min(m+1,T,a,m+a+1-T).
$$

Reversing the order keeps the same pivot at dual quota $m+a+1-T$. First work on the **band** $m+1\le T\le a$, where $\phi=1$. Put

$$
n=m+1,\quad d=T-n,\quad e=a-T,\quad n=a-d-e.
$$

Duality exchanges $d$ and $e$, so take $0\le d\le e$. Sort the weights in increasing order, allowing ties.

The cases $m=0$ and $r=1$ are immediate. For $r\ge n$, each identity has at least the power of a unit voter. Indeed, the difference between the powers of voters $i$ and $j$ in a game on $N$ voters equals

$$
\sum_{S\subseteq [N]\setminus\{i,j\}}
\frac{|S|!(N-2-|S|)!}{(N-1)!}
\big(v(S\cup\{i\})-v(S\cup\{j\})\big),
$$

where $v$ indicates a winning coalition. This follows by grouping predecessor sets according to whether the other voter precedes the pivot. Every difference is nonnegative when $i$ is at least as heavy as $j$. Thus the total power $u=1-\Phi$ of the units is at most $m/(m+r)\le m/(2m+1)$, as in Werby's Corollary 2.3. We can now assume $2\le r\le5$ and $n\ge r+1$.

For a nonempty proper subset $S$ of the identities put $k=|S|$, $b_S=\sum_{i\in S} b_i$ and

$$
x_S=\min(n,\max(0,b_S-d)),\qquad z_S=x_S/n,\qquad
D_j(y)=\prod_{\ell=0}^{j-1}(y+\ell).
$$

A pivotal unit with precisely $S$ before it among the identities must have $y=T-1-b_S=m-(b_S-d)$ preceding units. For $0\le y\le m-1$ the corresponding fraction of orders is

$$
\frac{m\binom{m-1}{y}(y+k)!(m-1-y+r-k)!}{(m+r)!}
=\frac{D_k(n-x_S)D_{r-k}(x_S)}{D_r(n)}.
$$

Choose the pivot, the preceding units, and the two orders on its sides. Outside the stated range one rising product vanishes at the clipped endpoint. The empty and full sets cannot precede a pivotal unit on the band. Summing the fractions gives $u$. Our objective is $u\le(n-1)/(2n-1)$, equivalently

$$
P(n,z)=(n-1)D_r(n)-
(2n-1)\sum_S D_{|S|}\big(n(1-z_S)\big)D_{r-|S|}(nz_S)\ \ge 0.
$$

The next two steps prove strict positivity in this remaining range.

## 2. A finite cover of all possible shapes

Scale $b,d,e$ by $1/a$ and write $B,\delta,\epsilon$ for the resulting coordinates. Write $\nu=1-\delta-\epsilon=n/a$. The variable $n$ in $P$ retains its original value. Enlarge the shape domain to the compact polytope

$$
0\le B_1\le\cdots\le B_r,\quad \sum B_i=1,\quad
0\le\delta\le\epsilon,\quad \nu\ge 0.
$$

Cut it along every $B_S=\delta$ and $B_S=\epsilon$ for nonempty proper $S$. On each closed cell, $X_S=\min(\nu,\max(0,B_S-\delta))$ is affine. Indeed the upper clipping plane is $B_{S^c}=\epsilon$. At any vertex with $\nu=0$ every $X_S$ is zero.

Write a point of positive $\nu$ as a convex combination of cell vertices $v$ with coefficients $\alpha_v$. Then simultaneously in every coordinate

$$
z_S=\frac{X_S}{\nu}
=\sum_{v:\nu(v)>0}\frac{\alpha_v\nu(v)}{\nu}\frac{X_S(v)}{\nu(v)}.
$$

The coefficients are nonnegative and sum to one. Thus it suffices to cover the convex hull of each cell's normalized vertex images. We can now vary $n\ge r+1$ independently, enlarging the domain again.

`chambers.py` carries out these cuts with exact rational polyhedra in PPL. `crosscheck.py` repeats the construction in homogeneous coordinates with integer rays. Initially the section is a product of the ordered weight simplex and the triangle with vertices $(0,0),(0,1),(1/2,1/2)$. The extreme weights are equal on a nonempty suffix and zero elsewhere. Across a cut the ray code intersects adjacent opposite-sign rays, identifying adjacency by rank of common tight constraints. Both implementations give the same lists of hulls including multiplicities.

## 3. Certifying each hull

Put $w=n-(r+1)$. The degree in $w$ is at most $r+1$ and each summand involves only one coordinate $z_S$, to degree at most $r$. Given $r$ vertices $v_1,\ldots,v_r$ of an image hull, with repetition allowed, replace each power $z_S^j$ by

$$
\binom rj^{-1}\sum_{A\subseteq [r],\ |A|=j}\prod_{i\in A}v_{i,S}.
$$

Keep constants unchanged. This gives a polynomial in $w$ for each vertex multiset. If all its coefficients are nonnegative and its constant coefficient is positive, it is positive for all $w\ge0$.

Why does this suffice? Express $z$ as a convex combination and sample $r$ vertices independently with those probabilities. Each product in the display has mean $z_S^j$ by independence. The mean of the checked polynomials at fixed $w$ is therefore $P(n,z)$. Positivity for every tuple proves positivity throughout the hull. The argument works with any finite generating list, including redundant vertices. `Splitting.mixture` in Lean proves the finite product-of-means step for any sum of products.

When the coefficient test is inconclusive, choose two vertices $p,q$. Form two new hulls by replacing $p$ or $q$ by their midpoint. Together they cover the parent. Subtract the smaller of the two convex weights from both and put twice that amount on the midpoint. One old weight has vanished. This also explains why the resulting certificate needs only the choices of pairs.

### Exact computation

| Identities | Initial cells | Initial images | Final hulls | Distinct tuples checked | Zero constant terms |
|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 3 | 4 | 6 | 0 |
| 3 | 20 | 9 | 36 | 269 | 0 |
| 4 | 148 | 33 | 350 | 15,143 | 0 |
| 5 | 2,149 | 203 | 3,748 | 1,730,853 | 0 |

All coefficients were nonnegative. `verify.py` recomputes the original hulls, replays the split schedules in `cert/`, enumerates every final multiset and checks each distinct one. The order of subsets is by size and then lexicographic. Vertex IDs start at zero. Each round gives a pair per current hull, or `-1 -1` to keep it. Midpoints are shared per pair within a round. Children are listed in order of the dropped endpoint.

The verifier uses the displayed rising products directly. Interpolation at $z=0,\ldots,r$ and $w=0,\ldots,r+1$ is exact by the degree bounds. These samples reconstruct polynomials, including at arguments outside the physical range. Each interpolation of degree $d$ returns coefficients scaled by $d!$. With image coordinates stored in units of $1/L$, $L=1920$, the additional factor for degree $j$ in $z$ is $j!(r-j)!L^{r-j}$. Thus the final common scale is $(r!)^2(r+1)!L^r$. The integer arrays for the elementary symmetric sums are bounded by $\max_j \binom rj^2 L^r<2^{63}$, also checked at runtime. The signed polynomial arithmetic uses Python integers.

`search.cpp` finds the splits via a different expansion in $z$ and $1-z$. Its decisions, arithmetic and stored input files are unnecessary for verification. A first scratch calculation incorrectly placed a scaling factor outside a rising product. The corrected search and checker both keep each additive offset inside its factor. All counts reported here come from rerunning the corrected code.

## 4. Every quota

We give a short variant of [Werby's Theorem 5.1 and Corollary 5.2](https://hexagonmath.org/pdf/2612.03214v1#page=9), using the last-voter recursion of Gafni, Lavi and Tennenholtz. We prove $(2m+1)\Phi\ge C(m,a,T)$ by induction on $m+r$. Allow the empty list of identities, whose power and target are zero. On the band the preceding sections suffice. Otherwise, reversing the ordering if necessary reduces to $1\le T\le m$.

Assume $r>0$ and set $x=\min(T,a)$. The last voter cannot be pivotal. Without a unit the remaining weight is $m-1+a\ge T$, and without an identity it is at least $m$. Conditioning on who is last gives

$$
(m+r)\Phi(m,b,T)=m\Phi(m-1,b,T)+\sum_i\Phi(m,b\setminus i,T).
$$

Here $b\setminus i$ deletes the indexed occurrence. For the first subgame $C=x$ and for the others $C=x_i=\min(T,a-b_i)$. Since $a x_i\ge(a-b_i)x$ in both branches of the minimum, summing gives $\sum_i x_i\ge(r-1)x$. By induction

$$
(2m+1)(m+r)\Phi\ge
\frac{m(2m+1)}{2m-1}x+(r-1)x
=(m+r)x+\frac{x}{2m-1}.
$$

This proves the claim and gives strictness outside the band whenever $a>0$. The part with $T>a$ needs no separate lower bound. On the band, even if the identities originally came from several strategic voters, their pre-split aggregate is at most one, so the same retention bound holds there.

## 5. Equality in the stated bound

If $m=0$, equality always holds. Suppose $m>0$. We have ruled out equality off the band and for $r<n$ on it (including the immediate case $r=1$). The comparison with a unit voter is strict in the bound when $r>n$. Hence equality requires $r=n$ on the band, with all voters having equal power.

For $m\ge2$ suppose an identity of maximal weight $B\ge2$ exists. Compare it with one specific unit. A coalition of the remaining voters with weight in $[T-B,T-2]$ makes the power difference strictly positive. If $T\le B$ take the empty coalition. Otherwise take a shortest prefix of the other identities reaching $T-B$, which exists because $a\ge T$. Its weight is at most $T-1$. If it is $T-1$, the previous weight was exactly $T-B-1$ and the last increment was $B$. Replace that increment by a spare unit to reach $T-B$. Thus equality requires all ones, forcing $r=a=T=m+1$. Conversely these voters are symmetric and attain equality.

For $m=1$, $r=2$, order the weights $b_1\le b_2$. If $T\le b_2$ the empty coalition distinguishes $b_2$ from the unit. If $T\ge b_1+2$ the coalition containing only $b_1$ distinguishes them, since $T\le a$. The remaining case is $b_1=b_2=T-1$, where every pair wins and each singleton loses, giving equality.

## Reproduction and limits

Run `bash reproduce.sh` from an environment with Python 3, uv and Lean via elan. The first Lean run may require `lake update` and `lake exe cache get` to provision mathlib. The project pins Lean and mathlib 4.37.0. Computations used Python 3.12.15, NumPy 2.5.5 and pplpy 0.9.0. Run without Python optimization so that assertions are enabled. The stages are independent.

```sh
uv run --with numpy==2.5.5 --with pplpy==0.9.0 python verify.py
uv run --with numpy==2.5.5 --with pplpy==0.9.0 python low.py
uv run --with pplpy==0.9.0 python crosscheck.py
python3 examples.py
python3 extras.py
lake build
lake env lean Check.lean
lake env leanchecker --verbose Splitting
```

`examples.py` counts orders by pivotal identity directly for every sorted split with $1\le a\le18$, $0\le m\le10$, $1\le r\le5$ and every valid quota. It checks the inequality, the equality description, the original power and the band formula where applicable. These 163,240 small cases are an additional diagnostic.

To regenerate the schedules in a scratch copy, use `uv run --with pplpy==0.9.0 python chambers.py cells` followed by `bash discover.sh` with g++ and OpenMP. This overwrites the local schedules.

Lean checks the deletion inequality, the conditional all-quota reduction and the general averaging lemma, plus the conditional quota and unit-relabeling steps in the extension. The voting interpretation, the instantiation of the averaging lemma, the geometric construction, the finite coefficient computation and the equality analysis still rely on the written argument and external code. No independent peer review or priority claim is implied.
