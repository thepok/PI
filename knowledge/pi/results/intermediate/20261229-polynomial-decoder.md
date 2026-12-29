# Polynomial output growth on the separated counting tape

**Label** — proof sketch. Use the two-way decoder, levels, marked
emissions and cumulative counts $B_n$ of [the decoder argument](20261229-two-way-decoder.md).
Assume infinitely many emissions, no repeated configuration and
$B_n$ polynomially bounded. Then
$$
 B_n=A n^d+O(n^{d-1}),\qquad A\in\mathbb Q_{>0},\quad d\ge1.
$$
Write $V=v_1v_2\cdots$ for the output. The following conclusions
allow arbitrary erasures and returns of the input head.

* At some **fixed** lag $p>0$, the number of disagreements through
  $N$ is $O(N^{1-1/d})$. In degree one this gives eventual periodicity.
* The count of any fixed finite word test through $N$ is eventually
  constant or
  $C N^{j/d}+O(N^{(j-1)/d})$ for $1\le j\le d$ and $C>0$ with
  $C A^{j/d}\in\mathbb Q$. In particular all frequencies are rational.
* If the test count is $O(N^{1/d})$, its successful positions are,
  up to a finite set, a finite union of sequences $P_i(t)$ for all
  sufficiently large positive integers $t$. These are rational
  polynomials of degree $d$ with the **same positive leading
  coefficient**. A common coefficient works for finitely many tests.

The first exponent is sharp for every $d\ge2$. On the binary tape
take precisely the records having $d-1$ runs of constant digits.
Emit $0^{n-1}1$ once per accepted record of length $n$, by first
testing the record and then returning to its start. There are
$\binom{n-1}{d-2}$ such records. The marker gaps tend to infinity,
and every fixed lag has $\asymp N^{1-1/d}$ disagreements.

## Synchronized order

Encode an event by its record with one marked position, state and
index within the output burst. Absorb the separator into the first
symbol when measuring length. A possible finite set of events
at the left endmarker can be omitted throughout, adjusting ranks
eventually by a fixed constant. The event language is regular as
in the decoder argument. The digit emitted is part of the finite
information. The same holds for the entrance port of the visit to
the entire level that contains the event. Indeed one can trace
the finite first-exit tables of both parts of the level around
the mark, keeping the port at the most recent level entrance.

The chronological order of two events is regular on their
left-aligned encodings with shorter words padded at the right.
The positive drift of the periodic sequence of level entrances
gives a constant $L$ such that levels differing by more than $L$
are ordered by length, increasing $L$ for the initial transient.
For the remaining pairs isolate both marked cells on the tape.
The outside contexts and the interval in between have finite
return or exit tables, computable during the synchronized scan.
For different lengths use the two partial levels and boundedly
many intermediate whole levels. Within one record use its ordinary
interval products. For distinct records of equal length, partition
the intervening records at the first differing letter. Take the
rest of the smaller letter's subtree after the earlier record,
the full intermediate letter subtrees and the beginning of the
larger letter's subtree before the later record. Each partial
subtree uses the prefix and remaining-length computation in the
decoder argument, restricted to first differences after the split.
Thus one can trace from the start to the first of the events,
including order within a single cell or burst. This proves the
claim. The successor relation is regular by excluding an
intermediate third event, using complement and projection on
padded words. Trailing all-blank columns can be removed by finite
reachability. Iteration and projection now give a regular event
language for each test on a fixed window of output digits.

Regularity of order, successor and fixed-window tests above
does not require polynomial growth. Also enlarge $L$ to exceed
the number of states of a padded successor automaton. Successive
events must have lengths differing by at most $L$, even across
silent levels. A longer padded suffix contains a loop. Pumping
it changes only the longer word, producing two successors of a
single event or two predecessors of one event.

## Polynomial counting and positions

Trim a deterministic automaton recognizing any such language.
Each cyclic strongly connected component is a simple directed
cycle. Otherwise two distinct first edges on return walks yield
exponentially many words by concatenating equal-length powers
of the walks between a fixed entrance and accepting suffix.
Thus accepted words are a disjoint finite union of families
$$
     u_0 v_1^{i_1}u_1 \cdots v_l^{i_l}u_l,\qquad i_a\ge0,
$$
where the repeated strings are nonempty and the coding is
unambiguous by the accepting path. Split by residues of the
$i_a$ to make all repeated strings have a common length $H$.
For a family of fixed length contribution $c=\sum |u_a|$ the
generating function of cumulative counts by length is
$x^c/((1-x)(1-x^H)^l)$. It gives an eventual quasipolynomial
with leading coefficient $1/(l!H^l)$ at degree $l$. This proves
the formula for $B_n$ with $d$ the largest $l$ for all events.
The same reasoning applies to each test. At an output position
$N$ belonging to level $n$ counts are bracketed by the corresponding
cumulative counts through levels $n-L-1$ and $n+L$. Thus
$n=(N/A)^{1/d}+O(1)$ and the asserted test asymptotics follow.
Endpoint conventions for the test affect boundedly many starts.

A test with count $O(N^{1/d})$ has at most one repeated string
in each family. For large $n$ a given such family has one marked
event on its allowed progression of lengths. Its output index is
one plus the cumulative count through level $n-L-1$, plus the
number of earlier events in levels $n+h$, $|h|\le L$, with the
fixed initial adjustment. For each $h$ this last count is
eventually quasipolynomial in $n$. Indeed the corresponding
earlier event language is regular by the synchronized comparison
and projection, and the target event is unique for each allowed
$n$. Per level it is $O(n^{d-1})$. Hence the index is eventually
quasipolynomial with leading coefficient $A$ at degree $d$.
Putting $n=Mt+r$ with a common multiple of the periods proves
the equal-leading-coefficient assertion.

## A bounded shift of every interior cut

Split the all-event families by emitted digit before choosing
$H$. For a family with $l=d$, call the ends of the first $d-1$
repeated runs its internal cuts. For all $i_a$ sufficiently large,
the successor belongs to a $d$-run family and each of its cuts
is within bounded distance of the corresponding source cut.

Indeed, suppose a source cut is far from every target cut and
both ends. In a sufficiently long fixed neighborhood the target
is then $H$-periodic, since all fixed strings have bounded lengths.
On either side of the source cut, beyond the bounded intervening
fixed string, take long intervals lying in the respective source
runs. On each interval the synchronized word consists of repeats
of an $H$-block, trimming to multiples of $H$. For the successor
automaton there are fixed $m,e>0$ such that any such block to a
power $h\ge m$ induces the same state transformation as at $h+e$,
by finiteness of the transition monoid. Take both intervals with
at least $m+e$ blocks. Insert $e$ blocks on the left and remove
$e$ on the right. The target word is unchanged by periodicity
throughout the neighborhood. The source exponents change by
$+e,-e$ on adjacent runs. Unambiguity gives a different source
with the same successor, which is impossible. This proves a
uniform proximity bound. For sufficiently large source exponents
the neighborhoods are disjoint, and the length difference is
bounded by $L$. Hence all $d-1$ cuts match in order. When $d=1$
the length bound alone gives the conclusion.

Consequently successor on such events changes the family and
adds a bounded integer vector to the exponents. For each possible
choice its validity is a regular predicate on the source. In
fact the synchronized relation prescribing these two families
and fixed differences of exponents is regular. An automaton
guesses run boundaries on both tracks and checks their prescribed
bounded offsets, then intersects with successor and projects.
On sufficiently large exponents each predicate depends only
on the individual residues modulo a common constant, again by
finite transition monoids. Thus as long as the exponents stay
large the family and residues evolve by one fixed finite map.
There are constants $u\ge0,p>0$ such that its iterates at
$u$ and $u+p$ coincide. Start with a sufficiently large fixed
margin on all exponents so the description applies for these
$u+p$ steps. The digits at those two offsets agree. Through
level $n$ only $O(n^{d-1})$ events fail the margin or have
fewer than $d$ runs. Shifting starts by $u$ proves the lag
bound.

## A joint restriction on π and its quadratic images

Let the decoder output give the fractional digits of an irrational $x$.
All discrepancies on this input side count substitutions only.
Suppose either

* $d=2$ and $\pi$ differs from $x$ in $O(N^{1/2-\eta})$ fractional
  places through $N$ for some $\eta>0$, or
* $d\ge3$, some fixed lag in $V$ has $O(N^{1/d})$ disagreements
  through $N$, and the digit differences from $\pi$ are
  $o(N^{1/d})$.

For any rational polynomial $F$ of degree exactly two, the digits
of $F(\pi)$ have prefix edit distance from **every fixed two-way
decoder** on either tape, allowing any growth and arbitrary
comparison prefix lengths, at least
$$
   \gg N\log\log N/\log N \quad(d=2),\qquad
   \gg N^{2/d}\quad(d\ge3).
$$
In degree two every fixed nonempty word occurs in those digits
$\gg N\log\log N/\log N$ times, while some fixed lag has $o(N)$
disagreements. The argument does not exclude square-position
digits for $\pi$ alone.

Indeed in degree two the sparse lag is automatic. In either
case take this lag $p$ and $v_i=0$ for $i\le0$. Then
$$
 (1-b^{-p})\{x\}=\sum_{i\ge1}(v_i-v_{i-p})b^{-i}.
$$
Split the disagreements by their two digit labels and apply the
position theorem. This gives $x$ as a rational plus a finite sum
with rational weights on equal-leading polynomial positions.
For $d=2$ complete the square in $a t^2+c_i t+e_i$ by taking
$m=h(2at+c_i)$, $D=4ah^2$, with one integer $h>0$ making $D$
and all progressions integral. The exponent is $\lfloor m^2/D\rfloor$
plus an integral periodic offset on the progression. Absorb the
offsets into the weights. This is precisely the periodic-list
case of [quadratic words](20261228-quadratic-words.md).
For higher degrees use the equal-leading case of
[polynomial volume](20261228-polynomial-volume.md). Merging
translated lists there preserves eventual periodicity of weights.
Irrationality precludes complete cancellation in either reduction.

To check the larger output comparison class, fix a finite window
test. There are comparison prefixes of lengths $S_j\to\infty$
with bounded successive ratios for which both length and test
count $T_j$ are eventually zero or asymptotic to
$c j^k\lambda^j$, $k\ge0$ integral and $c,\lambda>0$ algebraic.
For an ultimately periodic output use period boundaries.
Otherwise take the same phase of the eventual level-entrance
cycle. Its level is $n=n_0+a j$, $a>0$. At this entrance all
levels below $n-L$ are complete, none above $n+L$ started.
For each intermediate level the visits already made form a fixed
subset of entrance ports for large $j$, by periodicity and
positive drift. Thus the counts are sums of cumulative regular
counts and regular per-port counts at fixed offsets. Count tests
by starts in the prefix, with bounded error for internal tests.
Regular counts are coordinates of nonnegative integer matrix
powers. Pass to a common multiple of component periods, then
use Perron–Frobenius and Jordan expansion as in
[polynomial volume](20261228-polynomial-volume.md#all-morphic-outputs).

For $d\ge3$ that note gives a fixed test with asymptotic
$C N^{2/d}$ for a positive transcendental $C$. The comparator
ratio $T_j/S_j^{2/d}$ tends to zero, infinity or an algebraic
number. For $d=2$ use the stated lag test. The comparator count
is either asymptotically a positive fraction of $S_j$ or
$O(S_j/\log S_j)$ by the integer polynomial degrees. The target
count is sublinear but at least $\gg S_j\log\log S_j/\log S_j$
by taking a word witnessing disagreement. In both cases each
edit changes internal counts by $O(1)$. Choose $S_j\le N$
comparable to $N$, truncate the alignment at that input length
and adjust the comparison length to $S_j$ at cost at most the
original edit distance. This proves both bounds.


In degree two both lower bounds allow
$\gg N(\log\log N)^k/\log N$ for any fixed integer $k\ge1$ by
the [stronger word count](20261228-quadratic-words.md#optional-strengthening)
in the same argument. The cases $d=3,4$ depend in particular
on the proof sketch for [mixed polynomial collisions](20261228-polynomial-collisions.md)
with the audit limitations there.
