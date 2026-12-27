# Two levels of affine span for occurrence masks

**Label** — `proof sketch`, using [Darling, Theorem B](https://hexagonmath.org/2612.03455v1).
Write $d_n$ for the fractional decimal digits of $\pi$, indexed from zero.
For a word $w$ let $e_w(n)$ be the indicator of its occurrence at $n$ and
$$
 Y_w(i)=\sum_{t\ge0}e_w(i+t)10^{-t-1}.
$$
All norms of scalars below denote distance to the nearest integer.
Fix $0<\rho\le1/8$ and let $c=\rho/1000$. For every sufficiently large
$i$, simultaneously for $1\le k\le ci$, put
$$
 a=\left\lfloor\max\{c\sqrt i,ci/10^k,k/2\}\right\rfloor,\qquad
 r=\lfloor a/100\rfloor,\qquad N=\lceil4\rho i\rceil .
$$
There is an affine basis of length-$k$ words $w$ with **all** the
following properties, for each of its $k+1$ members.

* Its mask satisfies
  $$
   \|hY_w(i)\|>10^{-3\rho i}\qquad (1\le h\le 10^a,\ h\in\mathbb Z).
   \tag{1}
  $$
* Over any interval of $M\ge10^{8\rho i}$ consecutive integer
  multipliers, the individual discrepancy of $mY_w(i)$ modulo one
  against arcs is $O(10^{-a})$.
* In the **original digits**, the binary vectors
  $(e_w(i+t+j))_{0\le j<r}$, $0\le t<N$, affinely span
  $\mathbb R^r$. Thus at least $r+1$ different length-$(k+r-1)$
  words arise there even after identifying those with identical
  occurrence patterns of $w$.

With $a=\lfloor k/2\rfloor$ the same tests hold for every word with
a start in $[i+\lceil\rho i\rceil,i+\lfloor2\rho i\rfloor]$.
For any fixed $\epsilon>0$, throughout $\epsilon i\le k\le ci$
one can use $a=\lfloor\rho i/2\rfloor$ for every such word. The first two
assertions concern individual coordinates simultaneously. They
give no joint uniform distribution. The basis may vary with $k,i$.

At fixed $k$ one may pass to an unbounded subsequence with the
same basis. For every word in this basis its own binary occurrence
sequence has at least $r+1$ recurrent patterns of every fixed length
$r$. Indeed project longer windows onto their first $r$ coordinates
at sufficiently late starts. A fixed length has only finitely many
nonrecurrent patterns, all absent beyond some common cutoff.
In particular, at $k=2$ this selects three noncollinear recurrent
pairs, each with a non-eventually-periodic occurrence sequence.

## A quantitative reconstruction lemma

Let $\mathcal G$ be any set of length-$k$ decimal words contained in
a proper affine hyperplane. For every fractional decimal digit stream
$z_t$ with value $x=\sum_{t\ge0} z_t10^{-t-1}$, let $Y_w$ be the
corresponding mask values starting at zero. There are integers
$1\le Q\le10^{50k}$, $|R(w)|\le10^{50k}$, depending only on the
hyperplane and $k$, such that
$$
 Qx\equiv\sum_{w\notin\mathcal G}R(w)Y_w\pmod1 .
 \tag{2}
$$
This keeps the height exponential in $k$ independently of the size
of the defining coefficients.

Trim the affine equation to its first and last nonzero digit coefficients,
at offsets $\ell$ and $\ell+s$. On length-$s$ states use the graph
with edges the length-$(s+1)$ words satisfying that trimmed equation,
from prefix to suffix. The first and last coefficients are nonzero, so
each state has at most one incoming and one outgoing edge. Its components
are paths and cycles. Label an edge by its first digit $d$. We construct
a nonzero integer $q$ and an integer function $f$ of the states with
$$
 qd=10f(u)-f(v)\qquad\text{for every graph edge }u\to v .
 \tag{3}
$$
If $s=0$, use $q=9$ and take $f$ on the empty state to be the unique
allowed digit, or zero when none exists.

For $s>0$ take $m=4k$. All strings of $m$ successive edge labels on
walks satisfy the affine recurrence at the first $m-s$ positions.
Their linear span has dimension at most $s+1\le k$, since the first
$s$ labels and the constant term determine the rest linearly. On a
basis of these strings evaluate the $(100k+1)^m$ coefficient lists in
$\{0,\ldots,100k\}^m$ by dot products. They have at most
$(3600k^2+1)^k$ possible images. A collision supplies a nonzero
$A\in\mathbb Z[X]$ of degree below $m$ and coefficients bounded by
$100k$, with $A(E)d=0$ at the start of every such walk, where $E$ is
the forward shift.

Divide out all factors $X-10$ to get $A_*$ with $A_*(10)\ne0$.
Each division reduces the coefficient bound by a factor at least nine,
by solving from the constant term. Thus there are at most
$\log_9(100k)\le3\sqrt k$ divisions. Each costs at most
$J=\lceil\log_{10}(3600k^2+1)\rceil\le5\sqrt k$ extra edges.
Indeed if $A=(X-10)C$ and the old identities hold at $J$ consecutive
starts, $C(E)d$ grows by a factor ten at each step. It is integral and
bounded by $3600k^2$, hence vanishes at the first start. Iterate on
the shortened range. Consequently $A_*(E)d=0$ at every start having
at least $20k$ edges ahead.

Write $A_*(X)=q+(X-10)B(X)$ with $q=A_*(10)$.
Define $f=B(E)d$ at states with at least $20k-1$ edges ahead, using
their unique outgoing walks. Then (3) holds on all edges with at
least $20k$ edges available including themselves. On the remaining
end of each path propagate $f(v)=10f(u)-qd$ forward. On a shorter
path start with zero if no state was assigned. There are fewer than
$20k$ propagation steps. Polynomial division gives $|q|$ and the
initial $|f|$ at most $10^{12k}$, so all $|f|\le10^{35k}$.

For every word $w$ use its subword at offsets $\ell,\ldots,\ell+s$
and put $R(w)=qd-10f(u)+f(v)$ for its label and two states, even if
this edge was absent. The residual vanishes on $\mathcal G$.
Summing against $10^{-t-1}$ telescopes the potential to an integer,
and the digit term gives $q10^\ell x$ modulo one. Adjust signs for
$Q=|q|10^\ell$. This proves (2).

## Selecting good words

For all sufficiently large $i$ we have
$$
 \|q10^i\pi\|>10^{-\rho i/2}\quad(1\le q\le10^{\rho i/4}).
 \tag{4}
$$
Indeed apply the single-coefficient case of the cited theorem with
$S=\{2,5\}$, coordinate $q10^i$, nearest integer numerator and
exponent $\rho/16$. The height is at most $10^{2i}$ and the part of $q10^i$ remaining after
removing factors 2 and 5 is at most $q$. See the
[repeated-coefficient formulation](20261227-shifted-blocks.md#separation). Irrationality excludes equality to the numerator.

First take $a=\lfloor c\max(\sqrt i,i/10^k)\rfloor$.
Let $\mathcal G$ consist of words satisfying (1). For each other word
choose one witnessing $h$. If the first occurrence relative to $i$
is at $t\ge a+1$, then $hY_w(i)\le 1/90$, so
$Y_w(i)\le10^{-3\rho i}$. The same bound holds for absent words.
Only the words at starts $0,\ldots,a$ can require denominators.
Let $L$ be the product of the witnesses for those bad words. Then
$$
 \log_{10}L\le a\min(10^k,a+1)\le 2ci
$$
for large $i$, using $10^k$ when $i/10^k\ge\sqrt i$.
For every bad word, $\|LY_w(i)\|\le L10^{-3\rho i}$.
If the good words have deficient affine span, apply (2) to the stream
starting at $i$. It gives
$$
 \|LQ10^i\pi\|\le10^{51k}L10^{-3\rho i},
 \qquad LQ\le10^{52ci}.
$$
This contradicts (4), proving the simultaneous span.

## Every word in a later interval

The words starting at $i+u$, $\lceil\rho i\rceil\le u\le\lfloor2\rho i\rfloor$,
themselves affinely span. Otherwise apply (2) at start
$i+\lceil\rho i\rceil$. For the words outside this collection
the total mask mass there is
$O(10^{-\rho i})$, since they miss the entire initial segment of the
indicated starts. This contradicts (4) with that starting index in
place of $i$, as $Q\le10^{50ci}$.

The two-coefficient case of Darling with coordinates $10^{i+u},-10^{i+v}$
shows that, for every fixed $\epsilon>0$, blocks of length at least
$\epsilon i$ at $0\le u<v\le\lfloor2\rho i\rfloor$ relative to $i$
are distinct. Equality would give norm at most $10^{-\epsilon i}$ for
the difference times $\pi$, whereas both cofactors are one, height is
at most $10^{2i}$ and exponent $\epsilon/4$ suffices. Thus for
$k\ge\epsilon i$ every word $w$ in the indicated late collection has
$10^{-2\rho i-1}\le Y_w(i)\le10^{-\rho i}/9$ and passes (1) with
$a=\lfloor\rho i/2\rfloor$.

For general $k$ use $a=\lfloor k/2\rfloor$. Suppose a word in the late
collection fails (1) with witness $h$. Fix its late occurrence at $i+v$.
For each $0\le u\le v$ we have
$$
 \|hY_w(i+u)\|\le10^{u-3\rho i}.
$$
If its next occurrence at or after $i+u$ is at distance at least $a$,
then $10^{u-v-1}\le hY_w(i+u)\le1/9$, contradicting this inequality.
Thus the first occurrence is before relative position $a$ and consecutive
gaps through $v$ are at most $a$, by taking $u$ just after a hit.
This already rules out $a=0$. Otherwise there are at least two hits.
Their first gap $p$ is a period of $w$, and successive copies overlap
in at least $k-a\ge p$ positions. Their union is therefore $p$-periodic,
since the overlaps fix every residue modulo $p$. This gives identical
blocks of length at least $\rho i/2$ at the first two hits, contrary
to the preceding two-coefficient estimate.

Taking the largest of the applicable frequency ranges proves the
assertions about (1), with a basis chosen for that range.

## Consequences

By (1) the geometric sum of any nonconstant mode of order at most
$10^a$ has normalized modulus at most $10^{3\rho i}/(2M)$.
Use the [arc smoothing estimate](20261227-mask-translations.md#why-arcs-are-allowed)
at degree $H=10^a$. Both the smoothing error and the sum of the
nonconstant terms are bounded in total by
$O(1/H+H10^{3\rho i}/M)=O(10^{-a})$, as $2a\le\rho i$.
This is uniform in the initial multiplier.

If the binary length-$r$ windows of one selected mask had deficient
affine span on the indicated starts, use (2) again, now on the mask
digits themselves with the family of windows observed there.
All excluded words together have mask mass at most $10^{-N}/9$.
This yields $\|QY_w(i)\|\le 10^{50r-N}/9$ with
$1\le Q\le10^{50r}\le10^a$, contradicting (1).

The [sparse integer-Subspace-Theorem control](20261227-sparse-subspace.md)
can satisfy these conclusions while retaining only three recurrent
decimal pairs, by the repeated-coefficient estimates used in (4)
and in the two-shift refinement. Thus the results do not prescribe a
specific word or force a fourth recurrent pair.
