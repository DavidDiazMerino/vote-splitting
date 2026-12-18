#let ink = rgb("#172c40")
#let accent = rgb("#116356")
#set page(paper:"a4",margin:(x:20mm,top:22mm,bottom:22mm))
#set text(font:"Libertinus Serif",size:12.25pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.72em,spacing:0.95em)
#show heading.where(level:1): it => block(above:0pt,below:12pt)[#text(size:20pt,weight:"bold",fill:ink)[#it.body]]
#show heading.where(level:2): it => block(above:12pt,below:5pt)[#text(size:13.5pt,weight:"bold",fill:accent)[#it.body]]
#show raw: set text(font:"DejaVu Sans Mono",size:8.6pt)
#show link: set text(fill:accent)
#let boxnote(body)=block(fill:rgb("#edf5f3"),inset:11pt,width:100%,body)
#let refn(n)=text(fill:accent)[#raw("["+str(n)+"]")]
#let git="https://github.com/DavidDiazMerino/vote-splitting/tree/9e425cb4563a5b89a0437434b6c95733c530481d"
#block[
#set par(justify:false,leading:0.75em)
#text(size:23pt,weight:"bold")[Shapley-Shubik power under false-name \ splitting with at most five nonunit identities]]
#v(6pt)
#text(size:14pt)[David Díaz Merino] #h(1fr) #text(size:10.5pt)[18 December 2026]
#v(7pt)
#boxnote[
*Abstract.* In a weighted voting game, one voter of weight $a$ facing $m$ unit voters splits into arbitrarily many identities, at most five of which weigh more than one. At quota $T$, put $C=min(m+1,a,T,m+a+1-T)$. We prove that the identities retain at least $(m+1)/(m+C)$ of the original Shapley-Shubik power. The uniform factor $(m+1)/(2m+1)$ is sharp for every $m$. The proof uses exact polynomial certificates and a reduction by symmetry. It answers the stronger part of Werby’s Question 6.1 for four and five identities and covers further splits containing unit identities. Selected reductions are formalized in Lean 4.
]
== 1. The question
Suppose seven voters have one vote each and an eighth voter holds eight votes. The quota is eight. In every ordering, the eighth voter is pivotal. Split that voter into four identities of weight two and shuffle all eleven voters uniformly. Their combined probability of being pivotal falls to $91/165$. How far can it fall as we vary the weights, the quota and the number of unit voters?

The Shapley-Shubik power of a voter is the probability that its arrival first meets or exceeds the quota in a uniform random ordering #refn(1). Gafni, Lavi and Tennenholtz #refn(2) conjectured that the *aggregate* power of any number of strategic voters falls by at most a factor of two under splitting. Werby #refn(3) proves this for sufficiently heavy identities and, with one strategic voter, for splits into at most three identities. He asks for the stronger uniform factor above for one strategic voter. The general conjecture remains open in this work.

== Theorem 1
Let $m>=0$, $a>=1$ and $1<=T<=m+a$ be integers. Split the strategic weight $a$ into positive integer parts, with at most five parts greater than one. Let $phi$ denote the original voter’s power and $Phi$ the combined power of its identities. Then
$ phi=C/(m+1), quad Phi >= C/(m+C), quad Phi/phi >= (m+1)/(m+C) >= (m+1)/(2m+1). $
The last guarantee is attained by splitting $a=T=m+1$ into ones. Section 5 characterizes all equality cases for this guarantee. The #link(git)[proof archive] #refn(4) includes the certificates.

#pagebreak()
= 2. A unit voter as a probe
Before splitting, the number of units preceding the strategic voter is uniform on $0,dots,m$. Exactly $C$ integers in this range lie between $T-a$ and $T-1$, inclusive. This gives $phi$. If $m=0$ the identities always decide. Assume henceforth that $m>0$.

== Reclassifying strategic units
Of the strategic identities, let $s$ have weight one. Pool these with the ordinary voters and write $M=m+s$. Call the remaining $r<=5$ identities the nonunit voters. They have weights $b_1<=dots<=b_r$ and total weight $B=a-s$. Each unit has the same power $v$ and $Phi=1-m v$. Put
$ n=M+1, quad T'=M+B+1-T, quad c=min(n,B,T,T'). $
We prove $(M+c)v<=1$. Since $c>=C-s$, this implies $(m+C)v<=1$, proving Theorem 1. Reversing the ordering preserves the pivot at quota $T'$ instead of $T$, so we may assume $T<=T'$.

If $r=0$, then $v=1/M$. If $r=1$, the single voter has power $c/(M+1)>=c/(M+c)$ because $c>=1$. Take $2<=r<=5$. Each nonunit voter has at least the power of a unit voter. Indeed for voters $i,j$ among $N$ voters, subtract their predecessor-set formulas and group by the subset $S$ of the other $N-2$ voters. With $f$ the indicator of winning, the difference is
$ sum_S (abs(S)! (N-2-abs(S))!)/(N-1)! ( f(S union {i}) - f(S union {j}) ). $
The difference is nonnegative when $i$ is at least as heavy as $j$. Thus $v<=1/(M+r)$, sufficient whenever $c<=r$.

== Counting orders
Write $D_j (x)=product_(i=0)^(j-1)(x+i)$ and $D_0=1$. Suppose the set of preceding nonunit voters is $S$ with size $k$ and weight $b_S$. A pivotal unit needs $y=T-1-b_S$ preceding units. For $0<=y<=M-1$ the probability of this event with any unit as pivot is
$ (M binom(M-1,y) (y+k)! (M-1-y+r-k)!)/(M+r)! = frac(D_k (y+1) D_(r-k) (n-y-1), D_r (n)). $
Choose the unit, its predecessors and the two orders on its sides. Outside the stated range the event has probability zero. The sum of the probabilities is $M v$. For $0<k<r$ both rising products have positive length, so clipping $y+1$ to $[0,n]$ gives zero exactly at the infeasible ends.

We distinguish the band $n<=T<=B$, the low quotas $T<=min(M,B)$, and the remaining plateau $B<T<=M$. They exhaust the possibilities under $T<=T'$.

== Example with six identities
Let $m=12$, $T=13$ and split $a=21$ into $(1,4,4,4,4,4)$. Here $phi=1$. The theorem guarantees at least $13/25$ of the original power. Pooling the unit identity gives $M=13$, $B=20$ and $r=5$. The low-quota count in Section 3 gives $M v=3197/8568$. Restoring the unit identity yields $Phi=1-12v=6085/9282$.

#pagebreak()
= 3. Two finite polynomial problems
Below, sums run over nonempty proper subsets $S$ with $k=abs(S)$. We need only consider $c>r$. Each optimization separates the number of voters from the relative shape of the weights.

== 3.1. Band
Here $c=n$. Set $d=T-n$, $e=B-T$, so $0<=d<=e$ and $B-d-e=n$. Write $z_S=min(1,max(0,(b_S-d)/n))$. Neither the empty nor the full set can precede a pivotal unit. By Section 2, $(M+c)v<=1$ is equivalent to
$ P=(n-1)D_r (n)-(2n-1) sum_S D_k (n(1-z_S))D_(r-k) (n z_S) >= 0. $
Divide $b_i,d,e$ by $B$, obtaining $beta_i,delta,epsilon$ respectively. Put $nu=1-delta-epsilon$. Retain the original $n$ in $P$. Enlarge the shape domain to the compact polytope
$ 0<=beta_1<=dots<=beta_r, quad sum_i beta_i=1, quad 0<=delta<=epsilon, quad nu>=0. $
Cut along all planes $beta_S=delta$ and $beta_S=epsilon$, using subset sums. On each closed cell $Z_S=min(nu,max(0,beta_S-delta))$ is affine because its upper clipping plane is $beta_(S^c)=epsilon$. At vertices with $nu=0$, all $Z_S$ vanish.

For a point with $nu>0$ written as a convex combination of vertices $u$ with coefficients $alpha_u$, we have simultaneously
$ z_S = Z_S/nu = sum_(u:nu(u)>0) (alpha_u nu(u))/nu dot (Z_S(u))/(nu(u)). $
The new coefficients sum to one. Hence it suffices to check the hull of these normalized images for each cell and all $n=r+1+X$ with $X>=0$.

== 3.2. Low quotas
Here $t=T=c$, $w=n-t>=1$ and $t=r+1+X$ with $X>=0$. Put $u_i=min(b_i/t,1)$, $h_S=max(0,1-sum_(i in S) u_i)$. For a proper nonempty subset the clipped value of $y+1$ is $t h_S$. The empty subset contributes $frac(D_r (w), D_r (n))$, while the full subset is impossible. The required polynomial is
$ Q=(n-1)D_r (n)-(n+t-1)lr([D_r (w)+sum_S D_k (t h_S)D_(r-k) (n-t h_S)]) >= 0. $
Use the domain $0<=u_1<=dots<=u_r<=1$ with $sum_i u_i>=1$. On cutting along $sum_(i in S) u_i=1$ the coordinates $h_S$ are affine, so ordinary vertex images suffice. We check the larger domain $X,w>=0$ independently of the shape.

#pagebreak()
= 4. Checking the polynomial inequalities
Both polynomials have shape degree at most $r$. Each summand uses only one shape coordinate $z_S$ or $h_S$. For a hull with generating list $V$ and $r$ points $p_1,dots,p_r$ drawn from that list with repetition, replace each power $x_S^j$ of a shape coordinate by
$ binom(r,j)^(-1) sum_(A subset.eq {1,dots,r}, abs(A)=j) product_(i in A) p_(i,S). $
Constants are unchanged. The resulting polynomial is symmetric in the $r$ slots. Express a point of the hull as a convex combination and sample each slot independently from the corresponding distribution. Each product in the sum has expectation $x_S^j$. The original polynomial at the point is therefore the mean of the mixed polynomials.

For every multiset of $r$ points we check that each coefficient in $X$ for $P$, or $X,w$ for $Q$, is nonnegative, with positive constant coefficient. This proves strict positivity throughout the required domain. If this test is inconclusive, we can refine a hull by replacing either endpoint of a chosen pair by the midpoint to obtain two child hulls. They cover the parent. Subtract the smaller endpoint weight from both and put twice that amount on the midpoint. One old weight has become zero. Affine independence is unnecessary.

== Certificate counts
#block[
#set text(size:10.8pt)
#table(columns:(1.6fr,0.6fr,1fr,1fr,1.3fr,1.6fr),align:(left,center,right,right,right,right),stroke:none,inset:4.7pt,
fill:(x,y)=>if y==0 {rgb("#dcefe9")} else if calc.rem(y,2)==0 {rgb("#f3f6f7")},
table.header([*Region*],[$r$],[*Cells*],[*Images*],[*Final hulls*],[*Tuples*]),
[Band],[2],[4],[3],[4],[6],
[Band],[3],[20],[9],[36],[269],
[Band],[4],[148],[33],[350],[15,143],
[Band],[5],[2,149],[203],[3,748],[1,730,853],
[Low],[2],[1],[3],[1],[6],
[Low],[3],[4],[7],[4],[50],
[Low],[4],[16],[16],[16],[551],
[Low],[5],[91],[43],[91],[11,547])
]
“Images” counts distinct original vertex images across cells. “Tuples” counts distinct index multisets in the final cover. The low-quota checks need no subdivision. In the band, the certificate records the two vertex indices for every split and identifies hulls left unchanged. Every midpoint is checked for exact representability, and verification enumerates the final generating tuples afresh. All eight checks pass. Section 6 explains the integer arithmetic and how to reproduce the finite computation.

#pagebreak()
= 5. The plateau and the equality cases
== 5.1. From quota $B$ to $B<T<=M$
Here $c=B$. A fixed unit has constant power from quota $B$ through $M$, a special case of the plateau in #refn(3), Proposition 4.1. We include the argument. Give each voter an independent uniform arrival time in $[0,1]$. Conditional on a fixed unit’s time $p$, its predecessors have weight generating function
$ (1-p+p z)^(M-1) product_(i=1)^r (1+p(z^(b_i)-1)). $
The unit’s power is the coefficient of $z^(T-1)$ after integrating over $p$. Expand the product by subsets $S$ of size $j$. For $0<=l<=M-1$ the integrated coefficient of $z^l$ in $p^j (1-p+p z)^(M-1)$ is
$ binom(M-1,l) integral_0^1 p^(l+j) (1-p)^(M-1-l) dif p = ((M-1)! j!)/(M+j)! binom(l+j,j). $
Through degree $M-1$ these are the coefficients of a constant times $(1-z)^(-j-1)$. Now multiply by $product_(i in S)(z^(b_i)-1)$. This leaves a constant times $(1-z)^(-1)$ times a polynomial of degree at most $sum_(i in S)(b_i - 1)<=B-r$. The coefficients are constant from degree $B-r$ through $M-1$. This range contains both $B-1$ and $T-1$. Apply the low-quota result at quota $B$. This finishes the proof of Theorem 1.

== 5.2. Equality in the uniform guarantee
If $m=0$, equality always holds. Suppose $m>0$. Equality requires $C=m+1$ and $M+c=m+C$. If $s>0$, then $c=m+1-s$. Both quotas $T,T'$ are at least $m+1$, so $B=m+1-s$ and $a=T=m+1$. If $r>0$, then $B>=2r$ and $B<T<=M$. At quota $B$, the low-quota estimate is strict for $r>=2$, as is the direct comparison for $r=1$ since $B>=2$. The plateau transfers strictness to $T$. Thus $r=0$, and the split into $m+1$ ones gives equality.

If $s=0$, we are on the band. Strictness for $r<n$ and the comparison for $r>n$ leave $r=n$. For $m>=2$ compare a largest identity of weight $L>=2$ with one unit. Some coalition of the remaining voters has weight in $[T-L,T-2]$. If $T<=L$ use the empty set. Otherwise stop at the first prefix of the other identities reaching $T-L$. It weighs at most $T-1$. If it weighs $T-1$, replace its last weight $L$ by a spare unit to reach $T-L$. Thus the largest identity strictly outranks the unit. For $m=1$, $r=2$, the empty set or the smaller identity distinguishes the larger from the unit unless $b_1=b_2=T-1$. In that case precisely the coalitions of size at least two win, giving equality.

#pagebreak()
= 6. Reproducing the certificate
#boxnote[
#link(git)[github.com/DavidDiazMerino/vote-splitting] #h(1fr) #text(size:10pt)[Proof snapshot] \
`9e425cb4563a5b89a0437434b6c95733c530481d` \
Check out this commit. Run `sha256sum -c SHA256SUMS` and `bash reproduce.sh` with Python, uv and Lean available. The project pins mathlib and Lean 4.37.0. Use `lake exe cache get` to provision the mathlib cache if needed.
]
== Geometry and arithmetic
`chambers.py` uses exact rational polyhedra in PPL. `crosscheck.py` reconstructs the band cells by intersecting the cutting planes with adjacent rays of homogenized cones. Adjacency is detected by rank of the common tight constraints. `low.py` performs both constructions for the low region and also compares interpolation with direct multiplication of the linear factors.

`verify.py` recomputes the original band hulls. It replays the schedules in `cert/` and checks every distinct final tuple. The C++ search used to find the subdivisions is unnecessary for verification. One early exploratory calculation incorrectly moved a scale outside a rising product. The search and independent checker were rerun with the additive offsets inside each factor, as in Section 3.

Each shape power is recovered by integer interpolation at $0,dots,r$. For each of $X,w$ use $0,dots,r+1$, since each degree is at most $r+1$. Degree-$d$ interpolation returns coefficients scaled by $d!$. With image coordinates stored in units of $1/L$, the extra factor for shape degree $j$ is $j! (r-j)! L^(r-j)$. The final common scales are $(r!)^2 (r+1)! L^r$ in the band and $(r!)^2 ((r+1)!)^2 L^r$ at low quotas, with $L=1920$ and $60$ respectively. Fixed-width elementary sums are bounded by $max_j binom(r,j)^2 L^r < 2^63$. The signed coefficient arithmetic uses Python integers.

== Scope and provenance
Lean checks the general averaging argument, two conditional reductions, a deletion estimate and the relabeling implication. The interpretation of the model, geometry, coefficient computations and equality analysis rely on the written proof and external code. David Díaz Merino directed the project. OpenAI Codex (GPT-6) developed the mathematical arguments, implemented the checks, searched for related work and drafted the manuscript. No independent human review or claim of priority is implied.

== References
#block[
#set text(size:10.1pt)
#set par(leading:0.54em,spacing:0.6em,justify:false)
#refn(1) L. S. Shapley and M. Shubik. A method for evaluating the distribution of power in a committee system. American Political Science Review 48 (1954), 787-792.

#refn(2) Y. Gafni, R. Lavi and M. Tennenholtz. Worst-case bounds on power vs. proportion in weighted voting games with an application to false-name manipulation. JAIR 72 (2021), 99-135. #link("https://doi.org/10.1613/jair.1.13136")[doi:10.1613/jair.1.13136], Conjecture 6.1.

#refn(3) T. Werby. False-name splitting in weighted voting games: the Gafni-Lavi-Tennenholtz conjecture when every identity weighs at least half the number of unit voters. #link("https://hexagonmath.org/2612.03214v1")[Hexagon 2612.03214v1], 17 December 2026. #link("https://doi.org/10.5281/zenodo.25287158")[doi:10.5281/zenodo.25287158], Question 6.1.

#refn(4) D. Díaz Merino. #link(git)[Vote-splitting code, proofs and exact certificates]. GitHub, 18 December 2026.
]
