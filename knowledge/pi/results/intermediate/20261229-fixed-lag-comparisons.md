# Fixed lag comparisons or rigid periodic approximations

**Label — proof sketch.** Let $u$ be a binary word, for instance the indicator
of a specified digit of $\pi$. Call $r>0$ good if **no** nonconstant
Boolean function of $v_i=(u_i,u_{i+r})$ is eventually periodic. At each
good lag all four labels recur. At least one of the following holds.

* The good lags are syndetic, meaning they meet every sufficiently
  long interval of positive integers.
* The word differs from a fixed periodic word on a set of upper Banach
  density zero. On a tail all errors have the same direction,
  say $0$ changed to $1$ after a possible interchange of digits.
  Among multiples of the period, a lag is good **exactly** when
  it occurs infinitely often as a distance between errors.
* For every $k$, on a sufficiently late tail there is a periodic
  prescription of all digits except holes separated by more than $k$.
  All holes have the same prescribed $k$ digits on either side.
  Every recurrent finite word occurs on a whole infinite arithmetic
  progression. In this alternative **no** lag is good.

Upper Banach density zero means that the proportion tends to zero
uniformly over intervals as their lengths tend to infinity. In either
of the last two alternatives one can approximate $u$ with arbitrarily
small upper Banach density of errors by periodic words. Consequently
every word has a uniform frequency by counting errors at each offset.
Here uniform means convergence as the interval length increases,
uniformly over the initial position.

Thus for the digits of $\pi$ in any fixed base, if even one word lacks
a uniform frequency, **at least two** digit indicators each admit a
syndetic set of good fixed lags. Indeed if all indicators but one allow
such approximations then so does the last by complementation and taking
a common period, hence so does the full word. These are conditional
fixed-lag conclusions. The periodic alternatives have not been excluded
for $\pi$, even on an eventual two-digit alphabet.

## Consequences at a good lag

The comparisons of [lagged comparisons](20261229-lagged-comparisons.md)
hold for all sufficiently large prefixes on a common growing initial
segment of fixed good lags. Some $K(N)\to\infty$ works for all good
$r\le K(N)$ and any two distinct probability laws
on offsets $0,\ldots,K(N)$, even with different means.
For every nonconstant real payoff on the
four labels, the difference of the expected payoffs has both strict
signs at starts with all readings in $[K(N),N)$.

Here is a compactness proof. Fix a lag and a finite offset range.
Normalize the payoff to have minimum zero and maximum one,
and the nonzero difference polynomial $P$ of the two laws to
have coefficient absolute sum one. If the outputs $P(E)g(v_i)$,
with $E$ the unit forward shift, have one weak sign on a whole
tail, then $(P/(1-z))(E)g(v_i)$ is monotone there. It takes
only finitely many values so is eventually constant. Therefore
$P(E)g(v_i)=0$ eventually. This makes the finite-valued payoff
sequence eventually periodic, since its last term in the
recurrence is determined by finitely many predecessors. An
indicator of any payoff level is then a nonconstant Boolean
function periodic on the tail, a contradiction. This even
allows **unequal means**. The normalized zero-sum filters and
payoffs form a compact set, and each strict witness persists
on an open neighborhood. Thus finitely many witnesses of each
sign suffice after any given cutoff. Take finitely many lags
at a time and diagonalize to obtain $K(N)$.

For an eventual two-digit expansion of $\pi$, each individual good
lag even qualifies for equal-mean comparisons at width $c\log N$ on **infinitely many** prefixes
with readings in $[N^{1/8},N)$. Use the linked proof with $\delta=1/4$.
If this failed on all sufficiently large prefixes, on
$J_N=[\lceil N^{3/16}\rceil,\lfloor N/2\rfloor]$ there would always
be a nonconstant mask periodic with the indicated $M_N\le N^{1/10}$.
On $J_N\cap J_{N+1}$ neither coordinate nor exclusive-or can have
period $M_NM_{N+1}$, since this would give $u$ a period at most
$2rM_NM_{N+1}$ on the middle third by the telescoping argument
in that proof, contrary to [interval rank](20261227-interval-rank.md)
for the raw digits, affine in $u$ there. Thus up to complement both
masks are singletons and they coincide, since the union of two distinct
singletons is a coordinate or exclusive-or up to complement. Their
periodic extensions agree by Fine and Wilf on the overlap. This forces
a single eventually periodic mask, impossible. These infinitely many
prefixes can depend on the lag.

## Proof of the alternatives

Suppose $u$ is not eventually periodic and the good lags are not
syndetic. Every bad lag admits an eventually periodic singleton mask,
since periodicity of a coordinate or exclusive-or would give eventual
periodicity of $u$ by telescoping. An eventually periodic singleton
can equal one on a residue class only if both endpoint digits are
eventually fixed on their respective classes.

Use the profinite integers $G$, the compact space of compatible
residues modulo every positive integer. Its basic open sets are cosets
of $nG$. Let $F_j$ be the open set of phases lying in some class on
which $u$ is eventually fixed to $j$, for $j=0,1$. They are disjoint.
Put $D=G\setminus(F_0\cup F_1)$. Both digits occur arbitrarily late
in each neighborhood of any point of $D$. A compact subset of $F_j$
is covered by finitely many fixed classes, so the prescription on it
is uniform past a cutoff. In particular $D$ is nonempty.

For every $z\in G$, $D+z$ cannot meet both $F_0$ and $F_1$.
Otherwise the same is true on a whole progression of positive integer
shifts $r$ by openness. At a phase $x\in D$ with $x+r\in F_j$,
neither pair ending in $j$ can have periodic indicator, since the
second digit is fixed near $x$ and the first takes both values in
every neighborhood. Such shifts would therefore all be good.

For any finite family of sets of positive upper Banach density the
positive distances occurring infinitely often within **each** set
form a syndetic set. Indeed choose arbitrarily long, arbitrarily late
intervals of common length with each set occupying a fixed positive
proportion of its own interval. This is possible for every large length
by subdivision. In the product box the product set has density bounded
below. A sufficiently large fixed number of distinct diagonal translates
cannot be pairwise disjoint there, up to negligible boundary loss, and
one pair meets for arbitrarily late boxes. Thus a family of translates
with no such pair has bounded size. A maximal such family covers the
integers by translates of the common signed difference set together
with zero, proving the assertion.

On any class $C$ modulo $n$ meeting $D$ and having no point in
$F_1$, every singleton involving a 1 on that class fails periodicity
if it recurs there at a lag divisible by $n$. Indeed periodicity would
pin a 1 on a subclass. The compressed word on $C$ is not eventually
periodic, so both crossings recur for every such lag by eventual
monotonicity otherwise. We also use this with digits interchanged.

### Empty interior of $D$

If $D-D$ contains a nonzero integer $n$, take $n>0$. No coset
modulo $n$ can meet both $F_0$ and $F_1$. Indeed the translate
restriction above prevents either color from moving directly to the
other by $n$. Since $F_0\cup F_1$ is dense, each $\overline{F_j}$
is invariant under $\pm n$ by continuity, hence under $nG$ by
density of integer multiples. The closure of one color misses the
other open color.

Consider a coset meeting $D$, say with only color 0 pinned. The
pinned zero phases are open dense there. For each multiple $r$ of
$n$, simultaneous pinned zeros at distance $r$ are dense there too.
A periodic $00$ mask would therefore be identically one eventually
there, impossible. Every recurrent distance between ones on this class
is therefore good. If these ones had positive upper Banach density the
good lags would be syndetic. Thus the word differs from a fixed periodic
word by uniformly rare errors, taking a common refinement on cosets
disjoint from $D$.

Otherwise $D$ has no two points at a nonzero integer distance. For
each $k$ the translates $D+j$, $0<|j|\le k$, are each contained
in a single pinned color by the translate restriction. Compactness
therefore gives a clopen neighborhood of $D$ with the same property
and disjoint from its translates by these $j$. Outside it the
prescription is periodic past a cutoff. This gives the asserted
holes and common context.

For the progression assertion let
$B=\overline{F_0}\cap\overline{F_1}$. If $B$ is empty, the two
closures partition $G$ into clopen sets, prescribing a fixed periodic
word with possible errors only in the holes above for every $k$.
This gives the second alternative. Otherwise each $d\in D-D$
preserves both closures under translation, by the same dense-open
argument as for $n$. Hence $B+(D-D)\subset B$, and since
$\varnothing\ne B\subset D$, we get $D=B$. Take a recurrent word
and a limit phase of its arbitrarily late starts. At most one offset
lies in $D$. All the others are pinned to the required digits on a
neighborhood, and that last digit can also be pinned to the required
value in a smaller open set since $D=B$. This proves progression
occurrence.

### Nonempty interior of $D$

Fix a coset $C$ modulo $n$ contained in $D$. On it both crossings
recur at every positive multiple of $n$ and no recurrent pair there
can have periodic indicator. If both digits there have positive
upper Banach density, the common recurrent distances of the two
digits give syndetically many good lags. Thus, interchanging digits
if necessary, ones have upper Banach density zero there. At every
positive multiple of $n$, both crossings and $00$ recur there, so
only $11$ could be periodic.

No other coset modulo $n$ meeting $D$ can meet $F_1$. Otherwise
there is an entire progression of multiples $r$ of $n$ carrying a
fixed point of $D$ into $F_1$. This excludes periodic $11$, giving
syndetically many good lags. On each coset meeting $D$ the recurrent
distances of ones therefore give good lags, so ones have upper Banach
density zero there as well. The remaining cosets have a finite common
periodic refinement as before. This proves the second alternative.


## Sharpening the exceptions

Suppose good lags are not syndetic. In the case with separated
holes let $r>0$ be fixed and take $k\ge r$. An ordered pair at
lag $r$ meets at most one hole. If the left position is a hole,
the right digit is a fixed $j$ independent of the hole. If the
right position is a hole, the left digit is a fixed $i$. The
singleton $(1-i,1-j)$ can never occur on such pairs, so its
indicator is eventually periodic by the periodic prescription
outside the holes. If there are no holes the conclusion is
immediate. Thus every lag is bad in that case.

In the periodic approximation case write $u$ as a periodic
word $w$ of period $p$ changed on an error set $E$ of upper
Banach density zero. If $E$ is finite, all lags are bad and
the characterization holds. At any fixed multiple $r$ of $p$,
a singleton indicator is eventually periodic if and only if
it eventually agrees with that for $w$. Indeed any discrepancy
is supported on $E\cup(E-r)$, whereas two eventually periodic
sequences differing infinitely often differ with positive density.

For infinite $E$ take any class modulo $r$ containing infinitely
many errors. There are also infinitely many correct positions in
it. Thus both crossings occur infinitely often there, and both
crossing indicators fail periodicity. Each background digit
that suffers infinitely many errors also has a nonperiodic loop
indicator since an error destroys that loop. If both digits
suffer infinitely many errors, every positive multiple of $p$
is good, contrary to nonsyndeticity. Hence we have just one
direction on a tail, say $0$ to $1$. The last remaining singleton
$11$ differs from its periodic value precisely at simultaneous
errors at distance $r$ on that tail. As coordinates and exclusive-or
cannot be eventually periodic for nonperiodic $u$, this proves the
characterization.
