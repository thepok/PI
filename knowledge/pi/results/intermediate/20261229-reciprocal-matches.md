# Nine representations force a separation of the two marker sets

**Label — proof sketch.** Let $A,B$ denote either choice of marker
positions on simultaneous two-digit decimal tails of $\pi,1/\pi$,
after arbitrary fixed cuts, and $r_n$ their cross-sum counts.
Suppose eventually $r_n\le9$. Write $a=A(N), b=B(N)$.

* Uniformly over all displacements $h$, the number of pairs of
  markers through $N$ with $a'-b'=h$ is $O((N(a+b))^{1/4})=o(\sqrt N)$.
  On any sequence with $\min(a,b)/\sqrt{a+b}\to\infty$ the
  bound is $o(\min(a,b))$. In particular this applies if both
  counts grow faster than $N^{1/3}$. Thus even a fixed positive
  proportion of the smaller set cannot match the other within
  any bounded tolerance of a common shift at such scales.
  This includes the exceptional denominator 567, and needs
  no spacing or residue assumptions.
* Suppose both backgrounds are endpoints $0,9$ and both absolute
  digit jumps belong to $\{1,2,4,5,8\}$. If both backgrounds are
  **nine**, the hypothesis is impossible. If one background is
  nine and the other zero, the zero-background count must be
  $O(N^{1/3})$ and the nine-background count $\gg N^{2/3}$.
  In particular for comparable counts and at least one nine
  background, sums with ten representations occur arbitrarily late.
  In the mixed case the nine-background set must have many
  bounded positive differences as quantified below.
* With two zero backgrounds and the same jump restriction,
  if gaps tend to infinity separately in both sets, all
  displacements have $O(\log N)$ matches. The product of two
  explicit digit series has coefficient nine at all but
  $O(\log N)$ sites through $N$.

This uses the actual reciprocal relation and the proportional-interval
property of the two constants. It leaves general bounded
multiplicity open.

## A periodic output except near markers

A finite increase in the cutoffs is harmless, as all assertions
on individual counts and matches are stable up to $O(1)$.
Use the notation of [reciprocal differences](20261229-reciprocal-differences.md),
so
$$
 T_j=\sum_{i>j}10^{j-i}(r_i+c\mathbf1_A(i)+d\mathbf1_B(i)),
 \quad c=v/k,\quad d=u/h_0,
$$
where $h_0,k$ are the respective signed jumps and $u,v$ the rational
backgrounds (positive after increasing the cutoffs). The denominators
of all $T_j$ divide one fixed integer $Q$. On marker-free stretches
$T_{j+1}=10T_j-r_{j+1}$. In particular, after a fixed number $D$
of steps the reduced denominator divides the part $Q'$ of $Q$
prime to ten. Fix $P$ with $10^P\equiv1\pmod {Q'}$, taking $P=1$
when $Q'=1$.

On each sufficiently late gap from a union marker $s$ to the next
one $s+H$, with $H$ large, one has
$$
                  0<T_j\le1\quad(s+D\le j\le s+H-D)
$$
after increasing the fixed $D$. For the upper bound the convolution
contributes at most one, the linear terms $O(10^{-D})$, and the
denominator is bounded. For positivity, take a marker of the
opposite stream to the one at $s$ at an index in $[H/3,H/2]$
by the [proportional-interval property](20261229-reciprocal-markers.md#on-which-scales-must-the-reciprocal-contribute).
Thus $T_{s+D}>0$ as its contribution dominates the linear tails.
Every trimmed carry is nonnegative by the same denominator bound
and $T_j\ge-O(10^{-D})$. If any vanishes, its rational phase
is zero throughout the trimmed gap since multiplication by ten
is invertible on that grid. The trimmed carries would then lie in
$\{0,1\}$, but cannot change from one to zero since $r_{j+1}\le9$.
This proves positivity throughout.

Consequently $T_j$ is fixed by its phase and $r_j$ is $P$-periodic
on each trimmed gap. Thus
$$
      \sum_{j\le X}|r_j-r_{j-P}|^2\ll1+A(X)+B(X).              \tag{1}
$$
With endpoint backgrounds and the indicated jumps $Q'=1$, so
the trimmed carries are all one.

## Transfer from sums to differences

The [reciprocal marker bound](20261229-reciprocal-markers.md)
and bounded multiplicity give $N\ll ab\ll N$, the upper bound
by counting pairs of sum at most $2N$. Thus $A(2N)\ll a$ and
$B(2N)\ll b$. Both sets have zero uniform upper density. Indeed,
translating the points of one in any length-$L$ interval by any
fixed $K$ points of the other counts at most $9(L+O_K(1))+O(1)$
pairs. Let $L$ then $K$ tend to infinity.

Set $t=e^{-1/N}$ and
$$
 D_j=\sum_{a'\in A, b'\in B,\ a'-b'=j} t^{a'+b'}.
$$
On the unit circle the generating function of $D_j$ has the same
absolute value as that of $r_jt^j$, by conjugating the second
factor. Parseval with and without $1-z^P$ gives
$$
             \sum D_j^2\ll N,\qquad
             \sum |D_j-D_{j-P}|^2\ll a+b.
$$
Indeed use (1) on dyadic blocks with the exponential weights,
using doubling, and the extra derivative of the weights contributes
$O(1/N)$. Telescoping the squares along each residue and applying
Cauchy gives $D_j^2\ll\sqrt{N(a+b)}$ as claimed, since the pairs
through $N$ have weights at least $e^{-2}$.

For the other assertion, average $D_{j+iP}$ over $1\le i\le L$.
For arbitrarily small fixed $\delta>0$ this average is at most
$\delta\min(a,b)$ for sufficiently large fixed $L$, uniformly in
$j,N$ large. Indeed fix a marker from the smaller set and use
zero uniform upper density of the other on length $PL$, then sum
the weights of the smaller set using doubling. By the second
Parseval bound $D_j$ differs from this average by
$O_L(\sqrt{a+b})$. This proves the claimed little-oh estimate.

## The endpoint obstruction

A large gap ending with a negative linear contribution cannot
have the next positive linear contribution arbitrarily far away.
Indeed at $j=s+D$ the carry is exactly one, the convolution
contributes at most one, and that negative term would dominate
all later positive terms. If both backgrounds are nine, all
linear terms are negative, which is impossible since there are
arbitrarily long gaps.

In the mixed case the marker of the **zero-background** stream
has a negative coefficient, the other positive. Each linear
coefficient uses the jump of the opposite stream. Each negative
marker is within bounded distance of a positive one. To see this,
group consecutive union markers across gaps smaller than a fixed
threshold large enough for the preceding argument. These groups
have uniformly bounded diameter by zero uniform upper density.
The first marker of each late group is positive or has a positive
marker within bounded distance to its right, as just shown.

Write $a$ for the negative count. Thus $a\ll b$ and one of a
bounded number of displacements gives $\gg a$ matches, losing
only $O(1)$ at the cutoff. The second difference bound forces
$a=O(\sqrt b)$, since otherwise a subsequence contradicts it.
Together with $ab\asymp N$ this proves the endpoint claims.


## Absorbing isolated positive contributions

Keep the endpoint and jump hypotheses. In the mixed case relabel
$A$ as the zero-background set, $B$ as the nine-background set,
so $c<0<d$. Let $U,V$ be the indicator series of $A,B$.
In the two-zero case $c,d>0$ and use either order. For any positive
one of $c,d$ take a finite Laurent polynomial with coefficients in
$\{0,\ldots,9\}$ representing its terminating decimal expansion at
$1/10$, including integer digits when necessary. These exist since
the denominators have only prime divisors two and five. Let $P_*$
represent $d$ and $Q_*$ represent $c$, setting $Q_*=0$ if $c<0$.
Put
$$
          W=(U+P_*)(V+Q_*),\qquad E=W-9/(1-z).
$$
Here $P_*$ multiplies $V$ and $Q_*$ multiplies $U$ when expanded.
The coefficients of $E$ are uniformly bounded by hypothesis.

Group successive union markers across gaps below a sufficiently
large fixed threshold, with coincident markers in one group. All
groups have bounded diameter as above. Make the threshold large
enough to leave a cut in each separating gap where the carry is
one, at distances exceeding all decimal support radii and $D$
from the ends. For consecutive cuts $i<j$, the carry identity gives
$$
 \sum_{i<n\le j}(9-r_n)10^{-n}
    =\sum_{i<n\le j}(c\mathbf1_A(n)+d\mathbf1_B(n))10^{-n}.
$$
If the intervening group is a **single** marker with positive
linear coefficient, the left side has digits from zero to nine
far enough out. By uniqueness of finite decimal expansions it is
exactly the translated digit list of that coefficient. Away from
the initial polynomial $P_*Q_*$, this gives $[z^n]E=0$ throughout
that block. For a general group errors occur only within bounded
distance of its markers since $r_n=9$ inside trimmed gaps.

### Mixed backgrounds

Let $J(X)$ count pairs of distinct $B$ markers through $X$ at
positive distance at most a fixed sufficiently large $L$, taken
to exceed the grouping threshold. There is a constant $C$ such
that
$$
                  J(CN\log N)\gg A(N)^2.                       \tag{2}
$$
In particular gaps in the nine-background set cannot tend to
infinity. Each nonsingleton group either contains an $A$ marker
or contains a pair counted by $J$. Thus the number of error
sites through $X$ is $O(1+A(X)+J(X))$, absorbing boundary losses.
On the unit circle at $t=e^{-1/N}$ this gives
$$
       \|E(tz)\|_2^2\ll 1+a+J(CN\log N)
$$
by doubling for $A$ and the exponential weight on the bounded
coefficients beyond $CN\log N$. The absolute integral of
$9/(1-tz)$ is $O(\log N)$ since $|1-te^{2\pi ix}|\gg N^{-1}+\|x\|$
with $\|x\|$ distance to the nearest integer.
The Fourier coefficients of
$(U+P_*)(tz)\overline{(V+Q_*)(tz)}$ are nonnegative and dominate
the weighted matches. Its absolute value is $|W(tz)|$. Consequently
$$
      \sup_j D_j \ll \log N+\sqrt{1+a+J(CN\log N)}.
$$
Since $\sup_jD_j\gg a$, this proves (2) if $a/\log N\to\infty$.
This last growth follows by the proportional-interval property.
Subdivide every large dyadic band into arbitrarily many fixed
proportional intervals.

### Two zero backgrounds

Suppose now that both sets have gaps tending to infinity.
Every sufficiently late nonsingleton group consists of one
marker from each set at distance at most $L$. Put $M=\sup_jD_j$.
Each such group at position $n$ contributes $O(t^{2n})$ to
the squared error norm and is counted with comparable weight
in one of the $2L+1$ relevant $D_j$. Thus
$$
     \|E(tz)\|_2^2\ll 1+M,\qquad
     M\ll \int_0^1 |W(te^{2\pi i x})|\,dx
         \ll\log N+\sqrt{1+M}.
$$
This gives $M=O(\log N)$. The number of exceptional product
coefficients through $N$ has the same bound since each nonzero
error is an integer and $t^{2n}\ge e^{-2}$ there. This leaves
both the two-zero case and mixed backgrounds with frequent
close pairs open.
