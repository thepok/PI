# Strict visits by the radix orbit of π to a symmetric interval

**Label** — `proof sketch`, using the arithmetic inputs in
[separation](20261227-shifted-blocks.md#separation) and the
[common multiplier argument](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier).
No priority or local formalization claim is made.

Write $t=0110100110010110\ldots$ for the Thue–Morse word, the fixed point
beginning in 0 of $\mu(0)=01,\ \mu(1)=10$. For fixed integer $b\ge2$ put
$$
 \tau_b=(b-1)\sum_{j\ge0}t_j b^{-j-1}.
$$
Thus $\tau_{10}=.0990900990090990\ldots$. Let $0<\beta<1$. For all large
integers $N$ there are
$$
 \gg_\beta (\log N)^{1/3}/(\log\log N)^{2/3}
$$
disjoint intervals of starts inside $[N^\beta,N)$, pairwise separated by
at least $N^\beta$, with the following simultaneous property. For every
$$
 y=(A\pi+B)/C,\qquad A,B,C\in\mathbb Z,\qquad
 1\le |A|,|C|\le b^{N^\beta},
$$
each interval contains a start $n$, possibly depending on $y$, with
$$
                       \|b^n y\|>\tau_b+b^{-N}.                 \tag{1}
$$
Here $\|\cdot\|$ denotes distance to the nearest integer. This holds for
$y=\pi$ itself, also simultaneously for both signs of $b^n\pi\pm b^{n+r}\pi$
inside the norm for all $1\le r\le N^\beta-1$. The intervals are
common, while a witness $n$ may depend on the sign and $r$.
The argument
even gives (1) with $b^{-\epsilon N}$ for any fixed $\epsilon>0$.

In decimal each such interval for $\pi$ thus has a digit in $1,\ldots,8$
or a start of $099$ or $900$, with the stronger requirement that in the latter
case the tail, complemented for $900$, exceeds $.0990900990090990\ldots$.
This concerns a designated symmetric interval. It improves $1/(b+1)$
for visits with a common multiplier at the cost of fewer intervals. The
[all-arc bound](20261227-strict-shift-gaps.md) permits freely chosen lags.
The result here gives neither a prescribed digit nor a fourth recurrent pair.

## A finite word observation

Call a binary word admissible if each factor, complemented when it starts in
1, is at most the initial segment of $t$ of the same length in lexicographic
order. Every admissible word splits into consecutive pieces of the form
$$
                   (\mu^j(a))^m,\qquad a\in\{0,1\},\quad m\ge1,
$$
with at most **three pieces per $j$**.

Indeed, remove the maximal initial constant run. All doubles in the remainder
have an opposite predecessor in the original word, since $0111$ and its
complement are forbidden. Consecutive double starts there are two or four
apart. Distance three would give $011011$ up to complementation, while
distance at least five gives $0110101$, both too large. Thus all double
starts have the same parity. Remove at most one more letter on the left and
one on the right so that all remaining disjoint pairs are $01$ or $10$.
The middle is $\mu(v)$ with $v$ admissible, since $\mu$ preserves order,
commutes with complement and fixes $t$. Recurse on $v$, stopping on the
empty word. The run and the two possible singletons at each step prove
the assertion.

If on $Q$ successive starts an irrational $y$ satisfies
$\|b^n y\|\le\tau_b+b^{-Q-4}$, their first digits form an admissible
word after relabeling $0,b-1$ as $0,1$. Indeed $\tau_b<1/b$ with gap at
least $(b-1)b^{-4}$ by its fourth digit. Complementing the digits of a
tail starting in $b-1$ gives its distance to one. At any first larger
digit within the first $Q$ places, the excess over $\tau_b$ is at least
$b^{-Q-3}$ since $t$ has no three consecutive ones. This argument also
covers base two.

## What follows just from two-term separation

Even without the common multiplier input, for each fixed $0<\alpha<1$
there is such a strict visit between $N^\alpha$ and $N$ for all large
$N$, for any fixed rational affine image with nonzero slope.
Indeed the decomposition uses $O(\log N)$ pieces. Cutting at
dyadic boundaries still leaves $O(\log N)$ pieces. Each intersection
in a band $[P,2P)$ has length $o(P)$ by the two-term argument below.
Their normalized total cannot cover $\gg_\alpha\log N$ full bands.
The same reasoning is uniform up to $|A|,|C|\le b^{N^\beta}$ if
$\beta<\alpha$. Taking the endpoint of the range to be $\lfloor
N^\gamma\rfloor$ with $\gamma$ sufficiently close to one and raising
the lower exponent slightly gives the margin $b^{-\epsilon N}$ as well.

## Crossing the threshold in a short range of scales

Let $M=2^J$ and
$$
 L=\lceil H J^{2/3}(\log J)^{2/3}\rceil,\qquad V=2^L M,
$$
for a sufficiently large absolute constant $H$. For every fixed $0<\alpha<1$
and all large $J$, every such $y$ with $1\le |A|,|C|\le b^{M^\alpha}$
has a start $M\le n<V$ with
$$
                      \|b^n y\|>\tau_b+b^{-V-4}.               \tag{2}
$$

Use the $L$ consecutive dyadic bands $[P,2P)$ from $M$ to $V$. As in
the common multiplier argument take $h$ dyadic of order $c\sqrt L/\log L$,
with $c>0$ small and fixed first. We may choose $H$ large enough that
$hL\ge1000J$. Set $K=\lfloor M/(2LU_h)\rfloor$, using the cutoff from
Anderson's Theorem 4 with $U_h\ge10h$, $\log U_h=O(h\log h)$.
In particular $\log_2(M/K)=O(\sqrt L)$ and $K\gg M^\alpha$.
At least $L/2$ bands satisfy, with $U=P/h$,
$$
 \|d b^i\pi\|>b^{-6U}
 \qquad(P\le i<2P,\quad 1\le d\le b^K,\quad i,d\in\mathbb Z).   \tag{3}
$$
Indeed the product of one failing multiplier per bad band has base-$b$
logarithm at most $LK\le M/(2U_h)$. As in the linked proof all chosen
exponents exceed Anderson's cutoff for the product and obey its exceptional
inequality, so only $O(h^2(\log h)^2)$ bands fail. Call the others good.

On a good band no word starting there in $y$ of length $8U$ has period
$p\le K/2$. Such a word implies
$$
 \big\||A|(b^p-1)b^i\pi\big\|
 \le |C| b^{p-8U}\le b^{-6U}
$$
by comparing the overlapping digits. Here $K\le U/20$ and
$M^\alpha=o(K)$, so (3) applies.

Independently, in **every** band a piece $(\mu^j(a))^m$ from the digits of
$y$ (using the relabeling above) occupies only $o(P)$ positions, uniformly.
If its intersection had length at least $\eta P$ for fixed $\eta>0$, set
$w=\lfloor\eta P/20\rfloor$. The piece has at most $8w$ different factors
of length $w$. When $p=2^j<w$ use periodicity. Otherwise use aligned tiles
of length $r$, the least power of two at least $w$, in the substitution.
A factor meets at most two such tiles, giving at most $4r$ choices from
their labels and the starting offset. Thus two length-$w$ blocks would
agree at starts $i<i'$ in the band, giving
$$
               \|A(b^{i'}-b^i)\pi\|\le |C|b^{-w}.
$$
The two-term real-phase separation estimate rules this out since
$i,i'=O_\eta(w)$ and $M^\alpha=o(w)$ uniformly.

Suppose (2) fails. Apply the finite word observation to the entire interval
of starts $[M,V)$. Sum the fractions of each good band covered by its pieces.
The result must be at least $L/2$. There are at most $3(1+J+L)$ pieces
in total. Those with $p\le K/2$ cover less than $8/h$ of each good band
they meet. Their total contribution is at most
$$
              (3(1+J+L)+L)8/h < L/8
$$
for large $J$, since cutting the pieces at band boundaries adds fewer than
$L$ intersections. For $p>K/2$ there are only $O(L)$ pieces since
$\log_2(V/K)=L+O(\sqrt L)$. They have $O(L)$ intersections and each
contributes $o(1)$ by separation. This contradiction proves (2).

To get (1), choose fixed $\beta<\gamma<\delta<1$ and $\beta/\gamma<\alpha<1$.
Pack successive ranges $[M,V)$ as above between $N^\gamma$ and $N^\delta$,
skipping one dyadic band between ranges. Their logarithmic lengths are
$O((\log N)^{2/3}(\log\log N)^{2/3})$, giving the stated count, and
$M^\alpha>N^\beta$, $V+4<\epsilon N$ eventually.

## More visits just below the threshold

For $1\le k\le N^\beta$ one gets
$$
 \gg_\beta \frac{(\log N)^{3/2}}{\log\log N\,\log(2k)}
$$
disjoint intervals as in (1), with $\tau_b-b^{-k}$ in place of its right
side. Indeed use the common multiplier argument directly with
$X=N^{1-\beta}$, so $K\ge8N^\beta$ in (3). The period exclusion above
continues to hold since $\log_b|A|,\log_b|C|\le K/8$.
Failure throughout an interval makes the digits admissible, and no piece
can have $2^j\ge k$, since its first $k$ normalized letters then match
$t$ and the remaining portion of $\tau_b$ is strictly less than $b^{-k}$.
There are at most $3\lceil\log_2 k\rceil$ pieces. Group the packed
$24U$ intervals of the linked proof in order, taking
$3\lceil\log_2 k\rceil+1$ at a time and using their convex hull, skipping
one further packed interval between groups for separation. A failure on
the hull would put one whole packed interval inside a single piece,
contradicting period exclusion. For $k=1$ the assertion is immediate.

For fixed $k$ a visit above $\tau_b-b^{-k}$ also occurs on every
subinterval of $[N,2N)$ of length $\gg N$ for all large $N$. Otherwise
the bounded number of pieces there contradicts the uniform $o(N)$
estimate from separation. This last assertion permits even
$|A|,|C|\le b^{o(N)}$.

## Why a fixed improvement needs other input

Every factor of $t$ is admissible. A normalized suffix at an odd position
begins with $001$ or $010$, and even positions reduce to half the index
under $\mu$. Now concatenate independent fair choices of $\mu^j(0)$ and
$\mu^j(1)$, with digits relabeled $0,b-1$, for fixed $j\ge1$. Every
length-$2^j$ window occurs in $t$ before relabeling since all four
two-letter words occur there. All tails therefore have distance to an
integer at most $\tau_b+b^{-2^j}$. These equally weighted block measures
are Ahlfors regular by the aligned grid argument in the
[all-base control](20261227-common-multiplier.md#an-all-base-control-with-no-exceptional-exponents).
That argument and the
[repeated-coefficient control](20261227-shifted-blocks.md#a-three-pair-control-for-the-full-repeated-coefficient-estimate)
apply to each of them, after prefixing an integer part 3 if necessary.
Almost surely both arithmetic estimates used above hold. Thus no fixed
positive addition to $\tau_b$ follows from those estimates alone.


## Inhomogeneous staircase thresholds in proportional windows

**Proof sketch (2026-12-31).** The new preprint
[Hajime Kaneko, arXiv:2612.48772v1, Theorem 2](https://arxiv.org/html/2612.48772v1)
gives explicit first accumulation points of the spectrum of
$\limsup_n\|b^n x-\eta\|$, for certain intervals of nonzero
centers $\eta$ tending to zero. It concerns a free real $x$,
not a distribution theorem for $\pi$. Its finite-word
staircase nevertheless admits an actual arithmetic-window
transfer. For every fixed **rational** center in any one of
these intervals, every $\lambda>0,\epsilon>0$, and all large
integers $S$, the orbit of $\pi$ satisfies
$$
 \exists n\in[S,(1+\lambda)S)\cap\mathbb Z:
       \quad\|b^n\pi-\eta\|>g(\eta)+b^{-\epsilon S}.
 \tag{3}
$$
This holds also for any fixed rational affine image of $\pi$
with nonzero slope. Only the previously used one-term
smooth-denominator separation is needed. The thresholds
are rational, unlike the limiting homogeneous threshold in
(1). The conclusion still does not select the side of the
escape or any particular decimal pair.

**Notation and a strict inhomogeneous gain.** For $b\ge10$,
start $W_0=(1,-1)$ and recursively put
$W_{j+1}=W_j^+\overline{W_j^+}$, where $+$ increases the
last digit by one and the bar negates all digits. These are
Kaneko's words (Proposition 4). Fix $k\ge1$ and put
$W=W_k$, $U=W^+$, $d=|W|=2^{k+1}$, $z=b^{-d}$.
For a finite signed word $v$ write
$\phi(v)=\sum_{i=1}^{|v|} v_i b^{-i}$, extended to infinite
words by convergence. Then set
$$
 P=\phi(W),\quad h=P/(1-z),\quad
 T=\phi(U(\overline W)^\infty)=P+z-zh=h+z(1-2h).
$$
The paper's center interval $I_k$ is
$$
 \eta=\Big(\frac1{3b-3}+\delta\Big)b^{1-d},
 \qquad |\delta|\le\frac{b-9}{12b(b-1)},
$$
and its first accumulation point is $g(\eta)=T-\eta$.
In particular $\eta\ge z/4$, $0<g(\eta)<T<1/(b-1)$
(the last bound follows already from the initial digits 10).
The homogeneous threshold is
$\tau_b=\phi(W^{(\infty)})$ in the paper's notation.
In fact $T>\tau_b$: the limiting word begins
$U\overline W\,\overline U$ by two more iterations of the
recurrence, whereas $U(\overline W)^\infty$ begins
$U\overline W\,\overline W$. The first differing digit is at
$3d$ and the latter is greater there by one. The following
tail can offset by at most $2b^{-3d}/(b-1)$. Thus (3) is
not just the triangle-inequality bound $\tau_b-\eta$.

**Local word test with a rational boundary.** Suppose on a
consecutive interval of starts that $\|b^n x-\eta\|\le T-\eta$.
The representatives $y_n$ congruent to $b^n x$ modulo one
are uniquely selected in $[2\eta-T,T]\subset(-1/2,1/2)$.
On each internal edge put $e_n=by_n-y_{n+1}$, an integer
of magnitude at most $(b+1)T<2$. Thus the letters are in
$\{-1,0,1\}$. Every complete $d$-letter block $v$ with
its endpoint inside the interval obeys
$$
 y_n=\phi(v)+z y_{n+d}.
$$
The numeric order of finite equal-length ternary words is
their lexicographic order, and distinct values differ by
at least $z$. Consequently every such block belongs to
the lexicographic interval $[\overline W,U]$:

* If $v<\overline W$, its value is at most $-P-z$.
  Then $y_n\le-P-z+zT<2\eta-T$, since the margin is
  $2\eta+z(h-T)>0$ (use $\eta\ge z/4$, $T-h=z(1-2h)$).
* If $v>U$, its value is at least $P+2z$.
  Then $y_n\ge P+2z-zT>T$ since $1+h-T>0$.

If the word $U$ occurs, the endpoint necessarily has
$y_{n+d}\le-h$ because $y_n\le T=P+z-zh$.
At any subsequent complete block beginning with such a value,
the block must be $\overline W$: every larger allowed word
gives $y_{n+d}\ge -P+z-zT>-h$. The exact identity
$-P=-h(1-z)$ then forces the next endpoint also $\le-h$.
Inductively that whole remaining string is periodic with
period $d$ (up to the final incomplete block). This uses the
actual ordered lifts, rather than a comparison of absolute
moments. It gives the needed finite-version control
at the rational threshold itself.

**The other branch.** If the first half of a long string
has no $U$ as a complete $d$-block, all its complete
$d$-blocks belong to $[\overline W,W]$. In general, a finite
string all of whose complete $|W_j|$-blocks lie between
$\overline W_j$ and $W_j$ has a periodic substring of
length at least a positive fraction of its length, minus
a constant, with period at most $|W_j|$ (constants may
depend on $j$). To prove this, put $V=W_{j-1}^+$ when
$j\ge1$; $W_j=V\overline V$. Every half-length block with
a full-length extension is between $\overline V,V$.
If there is a $V$ or $\overline V$ in the first half of
the string, its following half-block is forced to be the
opposite by both bounds: a $V$ prefix leaves an upper
bound $\overline V$ for the following half, and the next
half-block also has lower bound $\overline V$. Repeat
until within a full block of the right endpoint. If there
is no such block in the first half, its half-length blocks
are all between $\overline W_{j-1},W_{j-1}$, since incrementing
the final digit creates the immediate lexicographic
successor. Recurse on that first half (it has the required
extensions when the original string is long enough).
For $j=0$ the interval is $[-1,1]\le_{\rm lex}v\le_{\rm lex}[1,-1]$
on two-letter words, so an initial zero run is followed,
if anything, by a forced alternating signed run.
With $j$ fixed this proves the claimed finite fraction.
In particular the full infinite shift for the homogeneous
discrete level is eventually periodic. Together with the
$U$ branch above, it confirms that a strict subthreshold
inhomogeneous value from the paper's discrete staircase
cannot be obtained by an irrational orbit.

**Actual input to (3).** Suppose every start in the
specified proportional window has distance at most
$T-\eta+b^{-\epsilon S}$. Since $\eta,T$ are fixed rationals,
the two boundary points $\eta\pm(T-\eta)$ have fixed
rational denominators. By one-term separation, for large
$S$ no actual orbit point can lie within $b^{-\epsilon S}$
of either endpoint (clear their denominators and use a
smaller positive exponent in separation). Hence all starts
are inside the exact interval, and the preceding local
test applies. An occurrence of $U$ in the first half now
forces the rest of the window to be periodic on signed
letters. Otherwise the bounded-level argument gives a
periodic substring in the first half. Either way its
length $\ell$ is $\gg_{k,\lambda} S$, with fixed-bounded
period $p\le d$ and start $i=O_\lambda(S)$. Comparing the
value of the signed expansion to its periodic continuation,
the latter a rational of denominator $b^p-1$, yields
$$
 \big\|(b^p-1)b^i x\big\|\ll_b b^{p-\ell}.
$$
This contradicts one-term smooth-denominator separation,
uniformly for the finite set of multipliers $b^p-1$.
For rational affine images clear their fixed denominator
first. The real coefficient at infinity is then a rational
multiple of $\pi$ in the independently checked
[integer Subspace Theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace);
the powers $b^i$ give the cancellation at the radix primes.
No asymptotic property of a freely selected extremizing
point is being ascribed to $\pi$.

Exact finite checks: four bases 10, 11, 16, 100, levels
$1,\ldots,8$, centers at both endpoints and the midpoint
of $I_k$ (96 parameter sets, 480 margin comparisons,
32 first-difference checks against the limiting word).
All 79,704 ternary length-4 and length-8 block tests with
those bases and centers passed the numerical interval
exclusion and forced-suffix tests (31,080 outside the
admitted lex interval, 48,600 above $\overline W$ inside
it). A separate finite prefix automaton for
$[\overline W_j,W_j]$, $j=0,\ldots,8$, had $2|W_j|-1$
reachable states; its recurrent components were simple
cycles of lengths $1,2,\ldots,2^{j+1}$ with powers of two
as the lengths. The infinite finite-fraction argument
does not depend on these bounded controls or on a local
Lean formalization of Kaneko's theorem.

**Separator first and stop.** A decimal continuation with
digits 1 and 2, forbidding 22, has all its late tails
above $1/9>T$ and below $2/9$, so it satisfies the escape
on every start while having only three recurrent pairs.
The earlier regular three-pair controls retain the
arithmetic premises as well. This is a genuine strict
finite-window transfer at the new shifted thresholds,
not a four-pair result. The following stronger comparison narrows what would count as
a new directional input.

### Both escape sides and the finite signed family

**Proof sketch (2026-12-31).** Consider decimals obtained by
concatenating any of these length-seven tiles:
$$
                 8181811,\qquad8181181,\qquad8118181 .
$$
Each tile is a concatenation of two copies of 81 and one
of 811 in a different order. Every three consecutive digits
contain both 1 and 8, including across tile boundaries;
exactly the pairs 11, 18 and 81 recur. All tails lie in
$[1/9,8/9]$. In centered circle representatives a tail
starting in 1 is at least $1/9$, and a tail starting in
8 is at most $-1/9$. Hence for **every** fixed base-ten
staircase interval $[2\eta-T,T]$ above, both sides are
escaped with margin at least $1/9-T>0$ in every three
consecutive starts, not just once in a long window.
A finite prefix can be attached without affecting this
late result.

This can be arranged on a single badly approximable
transcendental comparison number that also satisfies the
full integer subspace property $P(x)$ from
[the regular-set construction](20261227-sparse-subspace.md#badly-approximable-three-pair-controls-of-full-graph-dimension).
For clarity, reuse exactly its rational avoidance rule with
$B=10^7$, $r=1/B$, hulls $r^j[A+1/9,A+8/9]$,
$H_j=r^{-j/2}/2$, and $\kappa=r^2/100$.
At a depth-$j$ parent, reduced rationals with
$H_{j-1}<q\le H_j$ are spaced by at least $4r^j$.
The parent hull enlarged by $R_j=r^{j+1}/25$ on each
side has length less than that, so at most one candidate
exists. Distinct child hulls have gap at least
$(2/9)r^{j+1}>2R_j$, since distinct integer tile labels
differ by at least one. Discard at most one child and
retain two at every parent. With one fixed initial tile,
all denominator ranges are processed, giving BA with
constant $\kappa$. Its equal-branch law is Ahlfors regular
of positive dimension $\log2/\log B$. By the cited
regular-law subspace argument (using the same independently
checked external integer theorem), almost every seed of
this law satisfies $P(x)$ over the chosen real field.
In particular fixed-rational separation holds for all
rational affine images; the proof of (3) gives its
unsigned conclusion for all of them. No claim is made
that the seed is a curve period. Thus even both escape
sides of the original orbit in every three starts,
together with all those unsigned affine conclusions
and the arithmetic input, cannot force a fourth pair.

**A precise change of normalization.** To see what extra
direction would be sufficient, let $x$ be irrational
and suppose it has only two recurrent digits $a,a+h$,
$0\le a\le9-h$, $1\le h\le9$. Choose a cutoff $N_0$
after which only those digits occur. Write
$h=h_s h_c$, where $h_s$ has only prime factors 2 and 5,
$\gcd(h_c,10)=1$, and take
$$
 D_n=\lfloor10^n x\rfloor-a(10^n-1)/9 .
$$
For $n\ge N_0$ the relation
$D_{n+1}=10D_n+h\varepsilon_{n+1}$ holds with
$\varepsilon_{n+1}\in\{0,1\}$. In particular
$D_n\equiv10^{n-N_0}D_{N_0}\pmod h$.
Choose $0\le k<h_c$ by
$10^{N_0}k\equiv D_{N_0}\pmod {h_c}$ (take zero if
$h_c=1$). The $h_s$ parts vanish for sufficiently late
$n$, so $D_n-10^n k$ is divisible by $h$ eventually.
For the normalized image
$$
          y_{a,h,k}=(x-a/9-k)/h
$$
we have exactly
$$
       \{10^n y_{a,h,k}\}=0.\varepsilon_{n+1}\varepsilon_{n+2}\cdots
                           \in[0,1/9]
$$
at all sufficiently late starts. Indeed substituting the
tail expression for $x$ into $10^n y_{a,h,k}$ leaves the
integer $(D_n-10^n k)/h$ plus that binary-digit fraction.
This accounts for the unknown finite prefix and
nonterminating rational denominators; simply dividing
the fractional tail by $h$ would not preserve the
orbit labels.

Consequently it is sufficient for three recurrent digits
(and hence four recurrent pairs) to obtain arbitrarily
late **negative centered representatives** on every one
of the finite family $y_{a,h,k}$, with the displayed
ranges of $a,h,k$. There are at most
$\sum_{h=1}^9(10-h)h_c=93$ expressions.
A negative-side escape from any fixed base-ten staircase
interval for each of those images would suffice, with
no need for simultaneous times. The lower endpoint
$2\eta-T<0$, since $\eta$ is in the stated staircase
range. This is a sufficient directional estimate, not
an implication of (3); in the three-tile control the
image with $(a,h,k)=(1,7,0)$ and integer part zero has
nonnegative centered representatives.

**Checks.** All 108 complete three-digit windows in the
nine ordered two-tile concatenations contain both digits.
The initial BA pruning test on the three possible parents
checked 4,743 denominator choices, finding one nearby
reduced rational and no child intersecting its small
neighborhood; the analytic gap bound covers later depths.
The integer carry relation for the finite signed family
passed 22,680 exact divisibility checks for every
digit pair, six cutoff depths, seven initial integers
and each of the twelve sufficiently late continuation
steps of a fixed binary pattern. These are finite
algebraic controls, not recurrence evidence.

**Stop rule.** Even knowing both escape signs on the
original orbit, at bounded gaps, would not suffice.
The missing input is an actual negative hit on the
appropriate normalized image, or another label-selecting
successor condition that excludes this control.
Reopen only with such an estimate, not additional
staircase-threshold or generic-field variants.
The finite family is unverified for $\pi$; no new
decimal recurrence or local Lean formalization.

Research funded by Marcel Richter (thepok).
