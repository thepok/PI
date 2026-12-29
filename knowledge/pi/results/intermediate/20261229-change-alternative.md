# A change-count alternative for π and its square

**Label** — `proof sketch`, conditional on [Anderson, *Digit Changes,
Binary Returns and Discrepancy of Radix Orbits*, v1.0, Theorem 4,
pp. 5–6](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=5)
([preprint record](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits)).
The proof uses the [two-scale selection](20261229-two-scale-markers.md)
with signed differences in place of isolated digits. It requires no
alphabet, adjacency, spacing or sum-multiplicity hypothesis.
An independent version using the integer Subspace Theorem is given
at the end.

Fix an integer base $b\ge2$. Write $d_n(z)$ for the fractional digits
of $z$ starting at one, and let
$$
 D_p(z,X)=\#\{1\le n\le X-p:d_n(z)\ne d_{n+p}(z)\}.
$$
Put $H=\lfloor\log_2 X\rfloor$ and $G=H^{3/2}/\log H$. There are
positive constants $c,c'$ such that at **every sufficiently large**
integer $X$ one has
$$
 D_1(\pi,X)>cH^{5/2}/(\log H)^2
 \qquad\text{or}\qquad
 D_1(\pi^2,X)\ge c'G^2.                                      \tag{1}
$$
In particular one of the two streams has $\gg(\log X)^{5/2}/(\log\log X)^2$
changes on each large prefix. If the first stream has just
$O(G)$ changes, the other has at least order $G^2$. The alternative
does not decide which of the streams has the larger count.

## Uniform version

Fix $0<\theta<1$ and put $T=\lfloor X^\theta\rfloor$. Allow the
constants to depend on $b,\theta$. Take
$$
  y=(a\pi+c_0)/d,\qquad
  Q(Z)=(A Z^2+B Z+C)/D ,
$$
with integer coefficients of absolute value at most $b^T$,
$aA\ne0$ and $d,D>0$. If **any** such $y$ and $1\le p\le T$
satisfy $D_p(y,X)\le cH^{5/2}/(\log H)^2$, then there are $\gg G^2$
disjoint intervals of $96T$ starts each, inside $[0,X-T-1)$,
with both properties below.

* For **every** such $Q$ and $1\le k\le T+1$, the length-$k$
  words in $Q(\pi)$ at the indicated starts span $\mathbb R^k$
  affinely on each interval.
* Consequently $D_r(Q(\pi),X)\gg G^2$ for all $1\le r\le T$.
  Even the starting intervals witnessing these failures of periodicity
  are common to all $Q,r$. Equality of the first and last digits
  throughout an interval contradicts the span for $k=r+1$.

A start $i$ means the word begins at position $i+1$. The intervals
can all be taken beyond $X^\theta$.

## Many changes with a clean left neighborhood

Fix a witnessing $y,p$. Let $u_n=d_{n+p}(y)-d_n(y)$ and
$\mathcal A=\{n\ge1:u_n\ne0\}$. In particular the number of these
positions up to $X-p$ is at most $cH^{5/2}/(\log H)^2$. Set
$\sigma=(1+\theta)/2$ and take the bands $[N,2N)$ with $N=2^j$,
$\lceil\sigma H\rceil\le j\le H-2$. Let $h$ be a power of two of
order $\kappa\sqrt H/\log H$, with $\kappa>0$ sufficiently small.

Apply Anderson's Theorem 4 to $x=\pi,\gamma=2\mathrm i$ and the
**single** integer multiplier $M=|a|(b^p-1)$. Here
$\exp(\gamma x)=1$. With parameter $h$ it covers
$$
 e>U_h(1+\log_b M),\qquad \|M b^e\pi\|\le b^{-e/h}
$$
by $O(h^2\log h)$ intervals $[z,R_h z)$ with
$\log R_h=O(\log h)$ and $\log U_h=O(h\log h)$, uniformly in $M$.
The cutoff is at most $2^{\theta H+o(H)}$, below the first band.
Delete the $O(h^2\log^2 h)$ bands meeting the cover. At least
$c_\theta H$ bands remain by choosing $\kappa$ small. The selected
input $y,p$ may vary with $X$ because only one cover is used per $X$.

On each remaining band let $U=N/h$. Every interval of $3U$ positions
$e+1,\ldots,e+3U$ with $N\le e$ and $e+3U\le 2N$ contains an element
of $\mathcal A$. Otherwise the two tails of $y$ agree for $3U$ digits,
so $\|M b^e\pi\|\le d b^{-3U}\le b^{-e/h}$ because $T=o(U)$.
Write $L=\lceil\log_2 H\rceil$. By choosing $c$ small we have
$$
     F=|\mathcal A\cap[1,X-p]|\le c_1 H^2h/L
$$
with $c_1$ as small as needed below. Split the band into $h/8$ tiles of length $8U$. Using the first and
last $3U$ positions in each tile (positions counted from its left
endpoint plus one), there are two changes at distance at least $2U$.
One of the successive gaps between them exceeds $N/H^4$ since
$2U/F>N/H^4$ for large $H$. Select its right endpoint.
This yields exactly $h/8$ sites per band, each with preceding
gap $>N/H^4$. For consistency these selected sites can be counted
in $(N,2N]$.

## What actually interferes at a sum

For paired sites $m,n$ in bands $J=2^i$, $N=2^j$ require
$J\le N/H^6$. Discarding nearer indices costs $O(h^2 H L)$ pairs.
Write $s=n+m$ and $W_J=\lfloor J/(2H^4)\rfloor$. Exclude only
the following events.
$$
 \begin{array}{ll}
 \mathrm{(i)} & v-n\in[J/H^5,4J]\quad\text{for some }v\in\mathcal A,\\
 \mathrm{(ii)} & |v+w-s|\le W_J\quad\text{for some }
                    v,w\in\mathcal A,\quad v,w<n .
 \end{array}                                                    \tag{2}
$$
These exclusions suffice for the signed expansion below with $W=W_J$. Indeed (i) excludes markers in
$[s-W,s+W]$. Any pair sum there with one summand $n+q\ge n$
must satisfy $0\le q<J/H^5$. The preceding gap at $m$ forces
the other summand to be $\ge m$. Event (ii) accounts for all
remaining interference. Now $W/T$ still grows at a power rate,
and distinct candidate sums are separated by $\gg2^{\sigma H}/H^4$.
For different large sites use the gap before the larger site
and $m\le 2N/H^6$, and for the same large site use the gap before
the larger small site.

For (i) each marker $v$ is near at most **one** selected large
site $n$. Otherwise the gap before the later such site exceeds
the upper bound $4N/H^6$ for the earlier site's displacement to
$v$. Each $v$ costs $O(L)$ smaller bands and $O(hL)$ pairs.
Thus (i) removes $O(hLF)$ pairs.

## A covering count for groups of adjacent scales

Partition all integer dyadic indices into successive blocks of
length $L$. For a block $I$ let $J_-$ and $J_+$ denote the smallest
and largest associated powers of two, even if some of the bands are
unused. Define
$$
             \delta_I=J_-/(100H^4),\qquad R_I=8J_+ .
$$
For any finite set $S$ of real numbers, make components by joining
successive points at gaps $\le R_I$. Call a component wide if its
diameter is at least $\delta_I$, and narrow otherwise. Cover the
points of all wide components by $K_I(S)$ intervals of length
$\delta_I$. The covers can be chosen to satisfy
$$
                       \sum_I K_I(S)\ll |S|.                  \tag{C}
$$
To prove this, cover greedily from the left in each wide component.
The number used is at most twice the sum of $\min(1,g/\delta_I)$
over its consecutive gaps $g$. Indeed between each two consecutive
greedy starting points the sum is at least one, and on the whole
wide component the sum is at least one. For each gap $g$ of $S$
sum this charge only for $R_I\ge g$. The ratio $R_I/\delta_I$
is $O(H^5)$, while both endpoints increase by the factor
$2^L\ge H$ per block. Thus only $O(1)$ terms have
$\delta_I\le g\le R_I$ and the remaining charges sum geometrically.
This proves (C). In particular all points in pairs at distance
in $[J_-/2,4J_+]$ lie in covered components.

## Counting (ii) over two groups of scales

Fix a block $B$ of large indices, with extreme scales $N_-,N_+$.
Use
$$
             S=\mathcal A\cap[\,N_-/H^4,\,2N_+\,]\cap[1,X-p].
$$
Both summands in (ii) belong to $S$, because the other summand
is below $n$ and the gap before $n$ is greater than $N/H^4$.
Over the large blocks we have $\sum_B |S|\ll F$ by the same ratio
argument as in (C). Fix a block $I$ of small indices. In (ii) one has
$$
             J_-/2\le v+w-n\le 4J_+ .
$$

**Both summands in wide components of $S$.** Each ordered pair
of covering intervals suffices for only $O(1)$ candidate pairs
$(n,m)$ over $B,I$ jointly. To see this, if two candidates use
the same interval pair and $J'$ is the larger of their small
scales, their sums differ by at most
$2\delta_I+J'/H^4$. For different large sites, the gap before the
later one is $>N'/H^4$ with $N'$ its scale, whereas both offsets
are $\le 2N'/H^6$, impossible. With the same $n$, if three or
more small sites satisfy the condition, let $m_*$ be the largest
and $J_*$ its scale. Every one lies within
$2\delta_I+J_*/H^4$ of $m_*$. Their scales are therefore
$\ge J_*/2$, and the gaps before them are $>J_*/(2H^4)$.
This gives an absolute bound on their number.

There are at most $O(hL)$ sites of each type in a block.
Consequently this case costs at most
$$
     O\!\left(\min((hL)^2,K_I(S)^2)\right)
            \ll hL\,K_I(S)
$$
pairs. Summing over $I$ costs $O(hL|S|)$ by (C).

**At least one summand in a narrow component of $S$.** By symmetry
say $v$ is narrow. Fix $n$ and use the cover for the enlarged set
$S_n=S\cup(n-S)$. Since $w$ and $n-v$ have distance in
$[J_-/2,4J_+]$, the point $w$ lies in one of the $K_I(S_n)$
intervals. For each such interval all compatible $v$ lie in
one component of the original set $S$, since their mutual
distances are at most $4J_++\delta_I<R_I$. The component is narrow,
so all these $v$ lie in one interval of length $\delta_I$.
The preceding interval-pair argument therefore bounds the number
of possible $m$ by an absolute constant. Sum (C) for $S_n$ over
$I$ to obtain $O(|S|)$ pairs per $n$. There are at most $O(hL)$
choices of $n$ in $B$. This case also costs $O(hL|S|)$.

In all, (ii) costs $O(hLF)$ pairs. The original candidate count
is $\gg h^2 H^2$, so the bound on $F$ with small enough $c_1$
leaves $\gg h^2 H^2\gg G^2$ pairs.

## Signed changes cannot cancel the main contribution

Write
$$
 Z=(b^p-1)y=z_0+\sum_{v\ge1}u_v b^{-v},\qquad z_0\in\mathbb Z,
 \qquad U_v=\sum_{q\ge0}u_{v+q} b^{-q}.
$$
At every $v\in\mathcal A$ one has
$$
                    b^{-p}\le |U_v|\le b.                   \tag{3}
$$
In fact $U_v=b(\{b^p t\}-t)$ for $t=\{b^{v-1}y\}$. The first
digits of these two tails differ, so some $j/b$, $1\le j<b$,
lies between them. The fixed point
$t_0=\lfloor b^p t\rfloor/(b^p-1)$ of this branch satisfies
$|t_0-j/b|\ge1/[b(b^p-1)]$. As
$\{b^p t\}-t_0=b^p(t-t_0)$, the boundary is at most
$b^p|t-t_0|$ away from $t_0$. Multiplying by $b(b^p-1)$ gives
(3). This step retains a quantitative margin even when a signed
change is followed by a near cancellation.

For each allowed $Q$ put
$$
 \Lambda=D a^2(b^p-1)^2\le b^{5T},\qquad
 Y=\Lambda Q(\pi)
    =A d^2Z^2+(B a-2A c_0)d(b^p-1)Z
                +(A c_0^2-Bac_0+C a^2)(b^p-1)^2.
$$
After substituting the expansion for $Z$, the coefficient of the
linear series is $O_b(b^{5T})$ since $|z_0|=O_b(b^{2T})$,
and $1\le |A d^2|\le b^{3T}$.

Let $W=W_J$. No marker occurs in
$[s-W,s+W]$ by (i). The only pair sums there have one summand
$n+q$ and the other $m+r$ with $q,r\ge0$. Indeed (ii) excludes
both summands below $n$, and both at least $n$ are too large.
By (i) we must have $q<J/H^5$. A smaller summand below $m$
would then miss the interval by the gap before $m$. Conversely
the two orders of all such sums with $q+r\le W$ occur in the
coefficient expansion, with their actual signed weights.

Set $l=s-16T$. Since $W/T\to\infty$ at a power rate, earlier
terms through $l$ are integral after scaling, there are no terms
at $l+1,\ldots,s-1$, and
$$
        b^l Y\equiv b^{-16T}
                  \big(2A d^2 U_mU_n+O_b(b^{-W/2})\big)
                         \pmod1 .                             \tag{4}
$$
For the error, beyond $s+W$ at most $s+j$ ordered representations
contribute at $s+j$, and in the product of the two tails there are
at most $j+1$ terms at offset $j$. Their total after the displayed
factor is removed is $O_b(b^{5T}(X+W+1)b^{-W})$.

By (3) the parenthesis in (4) has absolute value between
$b^{-2T}$ and $O_b(b^{3T})$. Multiplication by any integer
$1\le M'\le b^{8T}$ leaves the displayed representative inside
$(-1/2,1/2)$. Consequently
$$
   \|M' b^l Q(\pi)\|\ge \Lambda^{-1}\|M'b^l Y\|
           \ge b^{-23T}.                                     \tag{5}
$$
All these inequalities hold simultaneously for every allowed $Q$.

## Turning the separation into affine span

For completeness use the [short multiplier argument](20261227-common-multiplier.md#affine-span-and-word-counts).
If the $96T$ windows starting at $l,\ldots,l+96T-1$ fail to span
affinely for some $k\le T+1$, solve a nontrivial affine relation
for its last nonzero coordinate. Translating this relation shows
the matrix of the first $48T$ starts and $m_0=4T$ consecutive
digit columns has rank at most $k$. Each later column is a
combination of earlier ones and the constant vector.

Put $V=(2bm_0)^2$. Among vectors in $\{0,\ldots,V\}^{m_0}$ two
have the same matrix image since at most $(bm_0V+1)^k<(V+1)^{m_0}$
images occur on a basis of rows. Their difference gives a nonzero
integer polynomial $P$ of degree below $m_0$ with coefficients of
absolute value at most $V$, annihilating the digit stream by
forward shifts at these $48T$ starts. Strip all factors $Z-b$.
Indeed if $P=(Z-b)P_1$, division from the constant term keeps
the coefficients integral of absolute value $\le V$.
The shifted combinations for $P_1$ multiply by $b$ at each step,
and are bounded by $bm_0V<b^{48T}$ even at the last endpoint.
Thus they vanish throughout by integrality. Repeating leaves
$1\le M'=|P_*(b)|\le m_0V b^{m_0}\le b^{8T}$.
The first $48T$ digit columns cancel in the corresponding
combination of tails, so
$$
                  \|M'b^l Q(\pi)\|\le m_0 V b^{-48T}
                         < b^{-23T},
$$
contradicting (5). This proves the uniform version and (1).

The role of the exponential identity is to supply many separated
sites by Anderson's theorem, before taking their pair sums. The
argument does not force any prescribed digit of $\pi$. Its new
restriction is on simultaneous sparsity across degrees one and two.

## Independent bound from the integer Subspace Theorem

For this version suppose that the input count $F$ is
$O(H^2/\log H)$ with **any** fixed implied constant. The number
of output intervals and the change lower bound are $\omega(H^2)$
on these scales. In particular
$$
   \max\{D_1(\pi,X),D_1(\pi^2,X)\}=\omega(H^2/\log H)
$$
without any quantitative jet estimate. Indeed a bounded
ratio on a subsequence would activate the input hypothesis there
and contradict the output count.

Use the [integer Subspace Theorem for curve periods, lines 184–200](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200)
([external verification](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)).
Take any sufficiently large **fixed** dyadic $h$. In the band argument
no $e\in[N,2N)$ with $\|M b^e\pi\|\le b^{-e/h}$ can occur for large
$X$. Indeed set $q=M b^e$, take $v$ nearest to $q\pi$ and use
the two independent forms $q,\pi q-v$ at infinity and coordinate
forms at the primes dividing $b$. The coefficient $\pi$ is a curve
period from the arctangent integral. Since $\log_b M\le 2T=o(e)$,
the product is at most
$$
       M b^{-e/h}\le\|(q,v)\|_\infty^{-1/(2h)}
$$
eventually. The resulting finite union of proper rational subspaces
is impossible along an infinite sequence since $v/q\to\pi$.
This exclusion is uniform even with moving $y,p$.

Use all the bands. For any sufficiently large fixed $h$ depending
on the implied constant in the input bound one has
$F\le c_1 H^2 h/L$. The two exclusions still cost $O(hLF)$, and
the discarded nearby bands cost $O(h^2 H L)$, all with constants
independent of $h$. Thus the output count is at least
$c_\theta' h^2 H^2$ for every such $h$ once $X$ is large depending
on $h$. Take the lower limit then let $h$ grow.
