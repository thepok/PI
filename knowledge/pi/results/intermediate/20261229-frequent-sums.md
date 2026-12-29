# How often nine representations are necessary

**Label** — proof sketch. Suppose both $\pi$ and $\pi^2$ have just
three recurrent adjacent decimal pairs. Assume the background and gap
matches (2) of [nine representations](20261229-nine-representations.md).
In particular $a$ is the loop in $\pi$, $a+h$ its isolated digit,
and $p<p+d$ are the digits of the square. The possible gap pairs
are $(|h|,d)=(1,2),(2,8),(5,5)$. The lower digit $p$ is zero for
$a=0,9$ and is one of $1,4,7$ for $a=3,6$. Either output digit
can be the loop. As before, let $A$ be the marker positions after
any fixed cutoff in the three-pair tail, $J(X)$ their count, $r_s$ the number of unordered
representations of $s$ by **distinct** members of $A$, and $D_s$
the separate indicator of a doubled marker. Put
$$
 E(X)=\#\{s\le X:r_s\ge9\},\qquad
 W(X)=\sum_{s\le X:\ r_s\ge9}\sqrt{\log r_s}.
$$
There is **no bound on the representation counts**, nor a spacing
hypothesis.

* For the terminating loops $a=0,9$, on every large prefix,
  $$
           W(2X)\gg J(X),\qquad
           E(2X)\gg J(X)/\sqrt{\log(2+J(X))}.                 \tag{1}
  $$
  In particular for bounded multiplicity, even with arbitrarily
  large fixed bound, $E(2X)\gg J(X)$.
* For **all** the matches, fix $0<\epsilon<1/2$. On any unbounded
  sequence of scales satisfying $J(X)\le X^{1/2-\epsilon}$,
  $$
                         E(X)=\omega(\log X).                \tag{2}
  $$
  With Anderson's input, the bound is
  $E(X)\gg (\log X)^{3/2}/\log\log X$.
  Thus in the matched cases the count of ninefold sums holds at
  polynomial sparsity, beyond the polylogarithmic selection range.
  The proof does not derive the background and gap matches at that
  larger range.
* At the other loops write $m=J(X)$. If $W(2X)=o(m)$ and
  $J(2X)=o(m^2)$ along a subsequence, then at $\gg m^2$ positions
  $s\le2X$ the counts $r_{s+j}$ throughout $|j|\le c m^2/J(2X)$
  all belong to $\{3,4\}$ or all belong to $\{6,7\}$. Here $c>0$
  is fixed and the choice of set may depend on $s$. In particular
  some dyadic band through $2X$ must contain
  $\gg m/\sqrt{J(2X)}$ markers. Thus if $J(2X)=O(m)$ and
  the largest band count is $o(\sqrt m)$, **(1) holds for all
  four loops** on those scales.

The rates in (1) and the last assertion only need elementary inputs
and the actual digit certificate in the nine-representations note.
For (2) the integer Subspace Theorem or Anderson enters as specified
below. No assertion here excludes three pairs in $\pi$ alone.

## A local allowance for arbitrarily large counts

Call a position $s$ exceptional when
$$
               \sum_{t\ge s}10^{s-t}(r_t-8)_+>\delta,         \tag{3}
$$
where $\delta>0$ is an absolute constant, for example $10^{-240010}$.
There are three consequences.

1. For a sufficiently large fixed $C$, every late marker with no
   other marker within distance $C$ is exceptional. In the local
   obstruction of [nine representations](20261229-nine-representations.md),
   replace each $R_i$ by $\min(R_i,8)$ in (4), keeping the full
   diagonal contribution. Here $R_i$ counts just the earlier
   distinct-summand pairs giving $n+i$, so clipping costs at most
   $\delta$ at a nonexceptional $n$. The omitted digit tail after
   240000 places costs at most $10^{-240000}$, and the isolation
   error can be taken below $10^{-240000}$ by choosing $C$ large.
   This stays within the certified tolerance. Both doubles would
   occur arbitrarily late in the square, impossible.
2. In the interior of a matched gap between two markers,
   $r_s\ge2$ implies $D_{s-1}=1$ or $s$ exceptional. In an
   unmatched gap, if $D_{s-1}=D_s=0$ and $s$ is nonexceptional,
   $r_s$ belongs to $\{3,4\}$ or $\{6,7\}$ according to the phase.
   Here interior means distance at least a fixed $R$ from both
   endpoints. Indeed clip $r_t$ to eight in (7) of that note, at
   an error at most $\delta/10$. Take the linear-term error smaller
   than $10^{-4}$ by increasing $R$. The same intervals and conclusions
   apply. A matched gap has phase $p/9$ from the background and
   previous linear terms, and the unmatched ones have phases differing
   from this by $1/3$ or $2/3$ modulo one.
3. Every sufficiently large exceptional $s$ belongs to an interval
   $[t-C_1\log r_t,t]$ with $r_t\ge9$, $t\le2s$, for some fixed
   $C_1$. Indeed some excess must be at least
   $(\delta/2)10^{(t-s)/2}$ by the geometric series. Hence
   $t-s\ll_\delta\log r_t$ and $t\le2s$ eventually since $r_t\le t$.

Here and below positions near the initial cutoff can be absorbed in
a constant. All intervals are read on the integers.

## Each long matched gap needs a nearby exception

There are fixed constants $T,B$ such that if $n\in A$ starts a
matched gap of length at least $T$, then there is an exceptional
position within $B$ of $n$ or $n/2$. We spell out the uniformity
in this localization because the number of exceptions is unknown.

We can assume $n$ is nonexceptional. Then $n-h_0\in A$ for some
$1\le h_0\le C$. Ignore differences $h_0$ occurring only finitely
often, and for each remaining one fix $M$ earlier examples
$v,v-h_0\in A$ with $v-h_0>R+10C$, where $M$ is an arbitrarily
large constant depending only on $C$. Choose $T$ so the sums
$s=n+v-h_0$ are all at distance $>R+4C$ inside $[n,n+T]$,
uniformly for the finite choices. If every position in $[n,n+T]$
and in $[n/2,(n+T)/2]$ is nonexceptional, the two representations
$n+(v-h_0)=(n-h_0)+v$ force $M$ markers in
$$
          I=\{x:n+R+2C\le 2x\le n+T-R-2C\}.
$$
Write $P=|A\cap I|$. Delete positions within $2C+2$ of the ends.
Among the remaining markers at least $\gg_C P$ have a common
nonzero signed mate offset $u$ with $|u|\le C$, and these can
be thinned to mutual distance $>2C$ with the same order of count.
Each unordered pair $x,y$ of the retained markers gives a repeated
sum $s=x+y+u$ via $x+(y+u)=(x+u)+y$. Hence $(s-1)/2\in A\cap I$.
For each such result there are at most eight pairs, as $x+y$ is
nonexceptional. Thus $P\gg_C P^2$, contradicting $P\ge M$ for
large enough fixed $M$. This proves the claim with $B=T$.

## Counting without assigning a full logarithm to each large sum

Let $U(X)$ be the set of markers through $X$ that are exceptional
or begin a matched gap of length at least $T$. Then
$$
                    |U(X)|\ll 1+W(2X).                       \tag{4}
$$
Indeed, the preceding claims cover those markers, apart from a
fixed initial set, by a bounded number of intervals per $t$ with
$r_t\ge9$ and $t\le2X$. The latter cutoff suffices because the
exceptional positions used are at most $X+B$ and $t-s=O(\log t)$.
Their lengths are $O(\log r_t)$, allowing the bounded enlargement
and the factor two for $n/2$. Intersect with $[1,X]$ and merge
touching or overlapping intervals. The resulting disjoint components
$I$ satisfy $\sum_I\sqrt{|I|}\ll W(2X)$ by subadditivity.

For **any** integer interval $I$ with $q$ markers let $E_I$ count
the indices with $r_s\ge9$ in the doubled interval
$[2\min I,2\max I]$. Then
$$
       \binom q2\le16|I|+(q/2)E_I,\qquad
                   q\ll\sqrt{|I|}+E_I.                        \tag{5}
$$
Indeed each exceptional multiplicity among the $q$ markers uses
at most $q/2$ disjoint pairs, regardless of its global size.
The doubled intervals of the disjoint components are disjoint.
Summing (5) proves (4).

When $a=0,9$, all sufficiently long gaps are matched. Partition
the markers through $X$ at gaps of length at least $T$.
There are $O(1+W(2X))$ groups by (4). In each group $q$ markers
span an interval of at most $Tq$ places. By (5) this gives
$q\ll_T 1+E_I$. Sum over their disjoint doubled intervals to
obtain (1), using $r_s\le J(X)$ for $s\le2X$.

## Polynomially sparse scales

The combined length of unmatched gaps through $X$, truncating the
last if needed, is $O(J(X)^2+1)$. Indeed fixed neighborhoods of
markers and doubled markers cost $O(J(X)+1)$. Nonexceptional
remaining positions in unmatched gaps have $r_s\ge3$ by the
interior test, costing $O(J(X)^2)$ positions by the pair count.
For the exceptional positions sum (3) over $s\le X$. The terms
$t\le X$ cost $O(J(X)^2)$, and for $t=X+j$ use $r_t\le J(X)+j$
and geometric decay.

Use the good dyadic bands $[N,2N)$ with
$X^{1-\epsilon}\le N$ and $2N\le X/4$, and put
$H=\lfloor\log_2 X\rfloor$. With the integer Subspace Theorem,
for any sufficiently large fixed dyadic $q$ every interval of
$4N/q$ positions in every band contains a marker, eventually.
With Anderson one may take $q\asymp_\epsilon\sqrt H/\log H$
in $\gg_\epsilon H$ bands. This is the band step of
[change alternative](20261229-change-alternative.md) for decimal
first differences, allowing an extra position to pass from a
change to an isolated marker.

In each band take disjoint tiles of length $16N/q$. Each tile
has markers in its first and last quarters. Between those markers
there must be a matched gap of length at least $T$. Indeed the
total length of short gaps and unmatched gaps is
$O_T(1+J(X)^2)=o(N/q)$. Each such gap yields $r_t\ge9$ with $t$
within $O(\log X)$ of its left end or half its left end, by
the local claim and (3). These $t$ are below $X$. Each $t$
can account for only a bounded number of tiles, since it and its
double have $O(\log X)$ neighborhoods meeting a bounded number of
tiles. This gives $\gg_\epsilon qH$ distinct sums. Taking the
fixed $q$ arbitrarily large in the first version proves (2).

## What a small exceptional count forces at loops three and six

Suppose $W(2X)=o(m)$ and $J(2X)=o(m^2)$. By (4) all but $o(m)$
of the $m$ markers have a mate at a distance of at most $C$.
The same signed mate offset $u$ works for $\gg_C m$ of them.
Discard $O(C)$ boundary points so both markers of each pair are
at most $X$, and thin to mutual distance $>2C$ as before.
Taking two of these sites $x,y$ gives $\gg_C m^2$ witnesses to
repetitions $x+(y+u)=(x+u)+y$.

The sites $s\le2X$ with $r_s\ge9$ account for at most
$mE(2X)=o(m^2)$ witnesses since $r_s\le m$ there. Each other
site accounts for at most eight by the representation
$x+(y+u)$ with $x<y$. Thus $\gg_C m^2$ distinct sums remain.

Take $k=\lfloor\gamma m^2/J(2X)\rfloor$ with $\gamma>0$
sufficiently small. Discard the first and last $2k+R+2$ positions
of $[1,2X]$ and $(k+R+2)$-neighborhoods of markers and doubled
markers. This costs $O(kJ(2X))$ sites, a sufficiently small
fraction. Also discard $k$-neighborhoods of exceptional positions.
For the latter apply part 3 following (3). For $t=2X+j$ use
$r_t\le m+j$. If this $t$ covers $s\le2X$, then
$j\le t-s\ll\log(2+m+j)$, hence $t-s\ll\log(2+m)$.
Thus these $t$ cost only a single short interval at the upper end.
For $t\le 2X$ the covering intervals have total length
$O(W(2X)\sqrt{\log(2+m)})$. Including the neighborhoods, the
resulting total cost is
$$
 O\left(k+\log(2+m)+kE(2X)+W(2X)\sqrt{\log(2+m)}\right)
      =o(m^2).
$$
Every remaining sum lies in an unmatched gap by the matched-gap
test. Thus every $r_{s+j}$ with $|j|\le k$ lies in one and the
same pair of values $\{3,4\}$ or $\{6,7\}$. This proves the
last assertion.

## A crowded band is necessary

Let $B$ be the largest count of markers in a dyadic band
$[2^i,2^{i+1})$ intersected with $[1,2X]$. Use the surviving
witnesses $s=x+y+u$ with $x<y$ of the preceding proof.
For some single $y$ at least $\gg_C m$ choices of $x$ survive.
We may discard $x<10(k+C)$ by taking $\gamma$ smaller if needed,
since $k\le\gamma m$. These $x$ occupy $\gg_C m/B$ dyadic bands.
Choose one from each of at least half the occupied bands of a
common parity of the dyadic index. The intervals $[s-k,s+k]$
are disjoint because such $x$ are separated by a factor of at
least two, and each requires $\gg k$ distinct pairs of markers.

In every such representation the larger summand belongs to
$[y/3,3y]\cap[1,2X]$, hence has $O(B)$ possibilities. The
smaller is at most $X$ and has at most $m$ possibilities.
Consequently
$$
                  k\,m/B\ll_C Bm ,
$$
so $B\gg\sqrt k\gg m/\sqrt{J(2X)}$. The assertion of (1)
under the stated band hypothesis follows by taking a subsequence
with $W(2X)/m\to0$ if the weighted lower bound fails.
