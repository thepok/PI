# Three decimal pairs under the varying-cofactor bound

**Label** — `proof sketch`. Use the
[varying-cofactor test](20261228-mask-bases.md#exceptional-scales-with-independent-cofactors)
with integer $h\to\infty$. Count dyadic $P\ge1$ with
$P\le\log_b q\le4P$, where $q=c b^e\ge2$, $b\ge2$, $e\ge0$,
$c\ge1$ are integers. Taking the union over all $0\le\delta\le1$
makes the exception condition exactly
$$
          |x-p/q|\le 1/(c q^{1+1/h}),\qquad p\in\mathbb Z,       \tag{1}
$$
by choosing $\delta=(\log c)/\log q$. No reduction is required.

There are three decimal examples with integer part 3 and exactly
$00,01,10$ as recurrent adjacent pairs. For each, count the
**union** of exceptional bands over both $\delta$ and the indicated
bases. For all sufficiently large $h$ the counts are as follows.

| Construction | Bases | Number of exceptional bands |
|---|---|---|
| Fair bits at odd sites | All integers $b\ge2$ | $\Theta(\log h)$ |
| Additional prescribed zero runs | All integers $b\ge2$ | $\Theta(h^2\log^2 h)$ |
| One marker per tile with distinct positive differences | $2\le b\le\exp(h^2\log^2 h)$ | $\Theta(h^2\log^2 h)$ |

All lower bounds use $b=10$, $c=1$, $\delta=0$ alone.
All three retain the [band inequalities (1)](20261227-distinct-differences.md#the-band-inequalities-and-exceptional-intervals)
with any prescribed fixed range constant. The first two retain
them for unrestricted bases. The last retains all the sparse
support and lag counts of that note. The examples can jointly
satisfy the integer Subspace Theorem over the enlarged coefficient
field as specified below. Thus even the varying-cofactor estimate
does not by itself force a fourth recurrent pair.

## Two laws for the unrestricted base range

Write $g(z)=\sqrt{\log z}/\log\log z$ for large $z$. Fix any large
constant $B$. We exclude (1), simultaneously for all bases, for
all large $h$ when
$$
     \log_b q\ge A h\log h,\qquad h\le B g(\log_{10}q),           \tag{2}
$$
for a sufficiently large absolute $A$. For the first law the
second restriction is unnecessary.

Index decimal places from zero. At even sites put zero, at odd sites
independent fair bits. In the second law override both rules by zeros
on the first $\lfloor\kappa D/g(D)\rfloor$ sites of each sufficiently
late band $[D,2D)$, $D=2^j$, with fixed $\kappa>0$ sufficiently small
in terms of $B$. All three desired pairs recur almost surely.

Group denominators by $b,e$ and $2^a\le c<2^{a+1}$, $a\ge0$.
Put $Q=b^e2^a$, $z=\log_{10}Q$. Distinct centers $p/q$ in this
group have spacing at least $R=(4b^e 2^{2a})^{-1}$ by cancellation
of the common power. All radii are at most $4R10^{-z/h}$.
Condition on a decimal prefix of length $l=\lceil-\log_{10}R\rceil$.
The prefix cell has length at most $R$, so only $O(1)$ distinct
centers matter. For $z/h$ large, each interval meets at most three
cells a further $u=\lfloor z/(2h)\rfloor$ digits down, since
$4R10^{-z/h}<10^{-l-u}$.

In the second law (2) gives $h\le2B g(z)$ at large heights.
Since $z\le l\le2z+2$, the next $u$ positions meet at most a
bounded number of prescribed runs, each of length
$O(\kappa z/g(z))$. Their total length is at most $u/8$ by the
choice of $\kappa$. Thus at least $u/4$ bits remain free, also
true without any runs in the first law. The probability of a hit
in this group is $O(Q^{-\alpha/h})$ for some absolute $\alpha>0$.

For a relevant group $Q\ge b^{A h\log h}/2$. Bound half the exponent
by this cutoff and sum the other half geometrically over $e,a$.
The probability for the union at $h$ is at most
$$
 O\left(h^2\sum_{b\ge2} b^{-\alpha A\log h/2}\right).
$$
This is summable for large $A$. Borel–Cantelli proves (2).

The first law now costs $O(\log h)$ bands. In the second, failure
of the second constraint of (2) implies
$\log_{10}q\le\exp(C_B h^2\log^2 h)$ by eventual monotonicity.
This gives the claimed upper bound since $\log_b q\le\log_2 q$.
For any real number and $e\le h\log_{10}2$ the nearest integer to
$10^e x$ gives (1), proving the first lower bound. For the second,
take $D=2^j$ with
$$
              c_0 h^2\log^2 h\le j\le2c_0 h^2\log^2 h.
$$
For small enough fixed $c_0>0$ there are at least $D/h$ zeros
starting at $D$, so use $q=10^D$, $P=D$.

## The sparse tree

Start with the [tree and its rational exclusions](20261227-distinct-differences.md#a-tree-of-marker-choices).
Use its tile-count constant sufficiently large in terms of $B$.
For each tile $[t,t+V)$ add the following tests before keeping
two children. For every $2\le b\le V^2/(100t)$ group exponents
by $a\le e\log_{10}b<a+V$, where $a=0,V,2V,\ldots$ through $t$.
Consider all centers with
$$
        w=e\log_{10}b+2\log_{10}c\le t-2V.
$$
For each group discard marker candidates having any binary-digit
completion within $10^{-t-2V}$ of such a center. Distinct centers
are at distance at least
$$
 (b^{\max(e,e')}cc')^{-1}\ge 10^{-(a+V)-(t-2V-a)}=10^{-t+V}.
$$
Thus only one can matter in the common prefix cell. Completions
from different candidates are separated by at least
$(8/9)10^{-t-V}$, so only one candidate per group can be lost.
The cost is at most $(1+t/V)V^2/(100t)\le V/50$, in addition to
the original $o(V)$ exclusions among $V/3+O(1)$ candidates.

Put $z=\log_{10}q$, so $z\le w\le2z$. This construction excludes
(1) for large $z$ whenever
$$
           h\le B g(z),\qquad 2\le b\le c_1 z/g(z)^2             \tag{3}
$$
with fixed $c_1>0$. Indeed on the scale $[z,3z]$ the tile lengths
are comparable to $z/g(z)$ with fixed constants, and can be made
at most $z/(20B g(z))$ by the initial tile-count choice.
Take the first tile start $t\ge w+z/(4B g(z))$.
Then $2V\le t-w$ and $t+2V\le w+z/(B g(z))\le w+z/h$.
Also $b\le V^2/(100t)$ for small enough $c_1$. Thus (1) would
trigger the added test.

For $b\le\exp(h^2\log^2 h)$, both conditions of (3) hold as soon
as $z\ge\exp(C_B h^2\log^2 h)$ for sufficiently large $C_B$.
This proves the upper count. The first third of the first tile
in each band is zero, giving the same lower count as for the
second law. The restriction on $b$ in this sparse case is genuine
in the proof. Powers of a tested base are also covered when (3)
holds for their root, by absorbing the power into $e$.

One can additionally require the
[two-value power cutoff](20261228-power-cutoffs.md#retaining-the-extra-decimal-band-estimates)
through $c_0\log T$ for any fixed $0<c_0<1/2$. Impose its divisibility
restriction, and use only $b\le t^{1/4}$ for the added tests.
There remain $t^{1-c_0+o(1)}$ candidates before exclusions.
The new tests cost $t^{1/4+o(1)}$ while the old tests cost
$t^{1/2+o(1)}$. In (3) replace the base cutoff by $z^{1/4}$.
Taking $C_B>4$ sufficiently large still gives the stated range of bases.

## Joint arithmetic properties

For the first two laws consider a proposed failure
$\|c b^i x\|\le b^{-6U}$ with $1\le c\le b^{U/20}$ and
$8\le i/U\le B_0 g(i)$, for an arbitrary fixed $B_0$.
Take $q=cb^i$ and $h=\max(h_0,\lceil i/U\rceil)$, with $h_0$
the almost sure cutoff in (2). Then
$\log_b c+(\log_b q)/h<2U$, so (1) holds. But
$i\ge A h\log h$ for all large $i$ and $h\le B g(\log_{10}q)$
uniformly in $b$ by choosing $B>2B_0+2$. This contradicts (2).
For the sparse tree the earlier exclusions were retained.

Fix a countable real curve-period subfield $F$, adjoining all real
algebraic numbers first. Under the specialization input in the
[sparse Subspace Theorem note](20261227-sparse-subspace.md), the
three numbers can be algebraically independent over $F$ with the
integer theorem holding over the **joint** field they generate
over $F$, with $\mathrm i$ adjoined at infinity.
For the first two laws use the
[conditional prefix estimates](20261227-sparse-subspace.md#a-conditional-bound-on-a-finite-prefix)
with no conditioning, counting free bits in each prefix.
The maximum gap through $L=2^{k+O(1)}$ is
$O(2^k\log k/\sqrt k)$, so the two cylinder and interpolation
bounds apply with this maximum plus one in place of tile length.
Estimate (5) there is summable. For the sparse tree the tile lengths
and conditional masses are unchanged by the extra exclusions.
Each construction therefore works almost surely over a fixed
initial field satisfying the specialization requirement. Apply
the argument successively, since each step supplies the theorem
at every required algebraic specialization for the next, as in the
[joint construction](20261228-clustered-menus.md).
No exponential identity or curve-period representation is claimed.

## Counting distinct rational values at the endpoint

For the first law, almost surely the number of distinct reduced
rationals $p/q$, $q\ge2$, satisfying $|x-p/q|\le q^{-2-1/h}$
is $\Theta(h)$. This is the endpoint $\delta=1$.

For integers $k\ge0$, $r\ge1$ let $E_{k,r}$ mean that some rational
of denominator in $[2^k,2^{k+1})$ has error at most $2^{-2k-r}$.
Let $N_r(J)$ count successful $k\le J$. Almost surely, for all large
integers $J$ and all $r\ge1$,
$$
 N_r(J)\ll (J+1)\exp(-a r)+(r+3)\log J,
 \qquad N_r(J)=0\quad(r>A_0\log J)
$$
with fixed $a>0$, $A_0$ sufficiently large.

Indeed condition on the prefix of length
$l_k=\lceil(2k+2)\log_{10}2\rceil$. Enlarge the event by using
all cells of depth $l_{k,r}=\lceil(2k+2+r)\log_{10}2\rceil$
meeting a qualifying interval. By spacing at least $2^{-2k-2}$
only a bounded number of centers and then a bounded number of
finer cells per center matter. Thus the conditional probability
is at most $C\exp(-ar)$ by the free bits. This alone gives the
second assertion by a union bound at $r=\lceil A_0\log J\rceil$
and summability. For fixed $r\le J$, split $0\le k\le J$ modulo
$r+3$. Inside each class the earlier enlarged events are determined
by the next conditioning prefix. The exponential moment at 1 for
the count on $M$ indices is therefore at most
$\exp((\mathrm e-1)CM\exp(-ar))$ by successive conditioning.
Except with probability $J^{-5}$ the count is at most that exponent
plus $5\log J$. Sum the failure probabilities over the $O(J^2)$
classes and choices of $r$ and then over $J$. Summing the resulting
bounds over classes proves the estimate.

By (2) with $b=2,e=0$, only $k=O(h\log h)$ need be considered.
At most a bounded number of distinct qualifying rationals occur
at each $k$ by spacing. Count $k<h$ directly and group the others
by $r=\lfloor k/h\rfloor$. They contribute at most
$O(\sum_{1\le r\ll\log h} N_r((r+1)h))=O(h)$.

For the lower bound take $Q=2^m$, $1\le m\le h$. Bracket $x$ by
adjacent fractions with determinant one and denominators
$q,q'\le Q$, $q+q'>Q$. Start at consecutive integers and insert
the mediant while the denominator sum is at most $Q$, retaining
the bracket. One endpoint, say $p/q$, has error at most
$1/(2q^2)\le q^{-2-1/h}$, since the total gap $1/(qq')$ is
at most $1/(2q^2)+1/(2q'^2)$.
Write $k=\lfloor\log_2 q\rfloor$. If $m-k\ge2$ then $q'>Q/2$,
so the error is at most $2/(qQ)$ and $E_{k,m-k-1}$ holds.
Consequently the number of assignments with $m-k>A$ is bounded
by $\sum_{r\ge A}N_r(h)\ll h\exp(-a A)+(\log h)^3$ for an
integer $A\ge2$. Choose $A$ large so this is below $h/2$.
Each remaining $k$ accounts for at most $A+1$ choices of $m$.
Discarding $k=0$ still leaves $\gg h$ distinct rationals.
