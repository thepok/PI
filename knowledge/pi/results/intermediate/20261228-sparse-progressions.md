# Sparse sets of digit positions and recurrent morphic languages

**Label** — `proof sketch`. Fix an integer base $b\ge2$ and use zero-based
fractional digits of $\pi$. The two parts use different inputs. The first
excludes explicit sparse words with minimal recurrent complexity and
superlinear ordinary complexity. The second describes what a morphic
presentation with small recurrent complexity would have to look like.
Neither excludes sparse digits or polynomially growing substitutions in general.

## Arithmetic progressions with arbitrary spacings

Put $J=\lfloor\log_2 N\rfloor$, $h=\lfloor c\sqrt J/\log J\rfloor$
with $c>0$ small. Under the [varying-cofactor estimate](20261228-mask-bases.md#a-short-digit-window),
on at least $0.9J$ of the dyadic bands $[P,2P)$ through $N$ the following
holds. The fraction $0.9$ can be increased to any fixed number below one
by taking $c$ small enough.

Try to reproduce the digits in the band as a real constant plus a
real linear combination of $t$ indicators of **arbitrary finite arithmetic
progressions**, allowing intersections and cancellations. If $D$ is the
number of errors, then
$$
                 (D+t+1)\,2^{100(t+1)}\ \gg\ h.                   \tag{1}
$$
This includes progressions with freely chosen endpoints, lengths, phases
and steps, all allowed to vary with the band.

* Every fixed budget costs $\gg \sqrt J/\log J$ errors per good
  band and $\gg (\log N)^{3/2}/\log\log N$ overall. This remains
  true for **any nonlinear function** of a fixed number of progression
  indicators. Multilinear interpolation on bits and intersection
  of finite progressions give at most $2^t-1$ nonconstant terms.
* Even allowing $J^{1/4}$ errors per band requires $\gg\log J$ additive
  terms, or $\gg\log\log J$ inputs for arbitrary nonlinear rules.
  In particular for **every** choice of one background digit,
  an exact disjoint decomposition of the other sites into monochromatic
  progressions takes $\gg\log J$ pieces.

Alternatively use the [Darling version](20261228-mask-bases.md#a-short-digit-window)
with $h$ of order $J^{1/4}/(\log J)^{3/4}$, replacing $J^{1/4}$
by $J^{1/8}$ in the second assertion.

### Finding a period scale that costs little on both sides

Use a band where every segment starting in the band of length
$2P/h\le M\le P$ excludes all nonzero raw linear recurrences
of degree $\le M/3$. The linked short-window argument with fixed
small parameter gives this outside $O(h^2\log^2 h)$ bands.
We may discard the initial $O(\log J)$ bands as well. Positive
steps $m_1,\dots,m_t$ may be assigned even to singletons.

Test $M=2^a\lceil2P/h\rceil$ for $a=0,\ldots,100(t+1)$.
Each step contributes at most four to the sum over all tests of
$\min(m_i/M,M/m_i)$, by the two geometric series. Thus some test
satisfies
$$
      \sum_{m_i\le M}m_i\le M/20,\qquad
      \sum_{m_i>M}1/m_i\le 1/(20M).
$$
Cut at the endpoints of the small-step progressions and remove
the errors and all occupied sites of the large-step progressions.
There are at most $D+t+P/(20M)$ removals and at most $2t$ cuts.
If $P\ge100M(D+t+1)$ there is a remaining consecutive piece of
length at least $M$, by division by the number of pieces. In
particular $2P/h\le M\le P$. On this piece the progression sum
is a constant plus periodic terms. The product of $X^{m_i}-1$
over the small steps, or $X-1$ for an empty product, kills the
entire sum and has degree at most $M/3$. This contradicts the
short-window exclusion at length $M$, proving (1).

### Higher-dimensional progressions

The same method gives an exclusion for progressions with several
independent indices. On any good band allow an arbitrary real constant
plus a fixed number of weighted marker arrays
$$
      a+\sum_{i=1}^{r} u_i m_i,\qquad 0\le u_i<L_i,
$$
contained in the band, with positive integer steps. Count multiplicity,
so a proper array is an ordinary set of markers. Suppose the total
number of indices over all arrays is at most a fixed $d\ge1$.
Then the number of discrepancies satisfies
$$
                       D+1\gg_d h^{1/2^{d-1}}                     \tag{2}
$$
where constants can also depend on the fixed number of arrays.
Thus even fitting a single rectangular array with arbitrary spacings
and side lengths costs $\gg h^{1/2}$ errors on every good band.

Sort all lengths $L_1\ge\cdots\ge L_d$, padding by ones.
Write $T_s=\prod_{i>s}L_i$. If $T_0+D+1$ is too small compared
with $h$, removing the markers and errors leaves a constant forbidden
segment. Otherwise start with $T_d=1$. At step $s\ge1$ if
$L_s>C_d(T_s+D+1)$ and $h>C_d(T_s+D+1)$, apply the filter
$\prod_{i\le s}(1-X^{m_i})$ to the digits, with $X$ the forward shift.
Its degree is at most $2dP/L_s$ since all boxes fit. It kills the
constant. Each differentiated index of its own array telescopes
to two endpoints, and each other factor at most doubles the support.
Thus at most $O_d(T_s+D+1)$ filtered sites in the valid interior
are nonzero, including the errors. A zero stretch of length
$\gg_d P/(T_s+D+1)$ remains, long enough for the short-window
contradiction including the degree, for sufficiently large $C_d$.
Consequently either $h\ll_d T_s+D+1$ already or
$T_{s-1}\ll_d T_s(T_s+D+1)$. Inductively $T_{d-j}\ll_d(D+1)^{2^{j-1}}$ for $j\ge1$
until the first stop. The constant-segment case handles the last
step, proving (2).


### An excluded word at the sparse scale

For large $j$ let
$$
 H_j=\left\lceil\frac{\sqrt j}{\log j}\right\rceil,\quad
 a_j=\left\lfloor\frac{2^j}{H_j}\right\rfloor,\quad
 c_j=\lfloor 0.22a_j\rfloor,\quad
 e_j=\lfloor 0.01a_j/H_j\rfloor .
$$
On $[2^j,2^{j+1})$ put a one at
$$
       2^j+i a_j,\qquad 2^j+c_j+i(a_j+e_j)
                     \qquad(0\le i<H_j),
$$
and zero elsewhere. Use zeros on the finite initial prefix.
There are $\asymp(\log N)^{3/2}/\log\log N$ ones through $N$.
This word has exactly $k+1$ recurrent words of every length $k$,
yet its first repeat position and total word complexity are both
$$
                 \asymp k\sqrt{\log k}/\log\log k .
$$
By (1) the digits of $\pi$ must disagree with this model at
least on the order of its **entire marker count**, even if both
progressions are optimized independently in every band.

Indeed the two progressions interleave. Within a band the successive
gaps are $c_j+i e_j$ and $a_j-c_j-i e_j$, with $2^j-H_j a_j$
added to the last complementary gap, which ends at $2^{j+1}$.
These are distinct for large $j$ since that correction is less than
$H_j<e_j$. After dividing by $a_j$, the two gap ranges lie inside
$[0.21,0.24]$ and $[0.76,0.79]$. Since $a_{j+1}/a_j\to2$,
these ranges are disjoint across all sufficiently late bands as
well (check ratios tending to $2,4$, then all ratios above $5$).
Thus the gaps diverge and are eventually unique, giving the
recurrent count. Through a small constant times the displayed
complexity scale every length-$k$ word sees at least two late
markers, so is unique by a consecutive gap and its offset.
Beyond a large constant times that scale every gap exceeds $k$.
Indeed $a_j\asymp 2^j\log j/\sqrt j$ and grows geometrically.
This gives both bounds. Simple first-repeat exclusion and the order
of the change count do not eliminate this word.


## A dichotomy for the recurrent language

Let $p(k),R(k)$ count all words and infinitely recurring words of length
$k$, respectively. Under the [two-term input for exponential
substitutions](20261228-morphic-powers.md#exponential-growth-and-the-digits-of-pi),
if the digits of $\pi$ are morphic the substitution must have polynomial
growth of some degree $d\ge2$ after normalization. For this presentation
the following alternatives hold.

1. $d\ge3$ and $R(k)\gg k^{1+1/(d-2)}$.
2. Otherwise $R(k)=a k+c$ eventually for integers $a\ge1,c$.
   Up to translation the two-sided recurrent shift has precisely
   $a$ nonperiodic points. Each has periodic left and right tails.
   After a finite prefix the actual digits are rows, indexed by
   successive integers $j$, of the form
   $$
       U_0 V_1^{P_1(j)}U_1\cdots V_l^{P_l(j)} U_l ,
   $$
   with fixed words and integer-valued rational polynomials of
   degree at most $d-1$. There is an integer $1\le r\le d-1$
   with $p(k)\asymp k^{1+1/r}$.

In particular a morphic expansion of $\pi$ cannot have ordinary
complexity $k^{1+o(1)}$. If **only** the recurrent complexity is
$k^{1+o(1)}$, its deviation from an integer multiple of $k$ must
eventually be constant. At degree three subquadratic recurrent
complexity already suffices. For arbitrary $d$ the small-recurrent
case also gives a concrete test on the actual digits. For some
fixed $m$, the positions $i$ where $x_i\ne x_{i+m}$ are eventually
a finite union of polynomial sequences of degree exactly $d$ with
a common positive leading coefficient. Their count through $N$
is $\asymp N^{1/d}$. When $R(k)=k+O(1)$ all discrepancy clusters
have the same local profile up to translation.

These are restrictions conditional on a morphic presentation.
For comparison [Devyatov, Theorem 1.1 and Propositions 1.2–1.5](https://users.mccme.ru/deviatov/publications/sequence-full/v10/sequence-full.v10.pdf#page=3)
treats ordinary morphic complexity. We give an independent argument
tracking the recurrent language and actual change positions together.
At degree two one must also apply the separate
[reflection obstruction](20261228-tiling-reflection.md) under its
additional input. We do not exclude the asymmetric half-theta cases.

### Passing to a lower-degree word

We prove the alternatives for every aperiodic polynomial-growth
morphic word by induction on $d$, also proving $p(k)\gg k^{1+1/(d-1)}$.
Use the [normalization of morphic powers](20261228-morphic-powers.md).
Write $x=\rho(a)\prod_{n\ge0}\rho\sigma^n(u)$ for $\sigma(a)=au$.
The substitution and output are nonerasing. Every cyclic component
is a single self-loop, and the length $S_n=|\rho\sigma^n(a)|$
is eventually a degree-$d$ polynomial. All letters reachable
from $u$ have growth degree at most $d-1$, by the first difference
$S_{n+1}-S_n$. Bounded iterated words stabilize, by the prefix
argument there. Degree at most one for the full presentation would
therefore give eventual periodicity.

Expand $u$ to the first self-loop letters on each path. The depth
is bounded by the alphabet size, since a path without a self-loop
cannot repeat a letter. Thus a large row is a fixed concatenation
of pieces $\rho\sigma^{n-h}(c)$ with fixed $h$ and $\sigma(c)=lcr$.
For $v=n-h$ this piece, around its middle $\rho(c)$, reads
$$
    \rho\sigma^{v-1}(l)\cdots\rho(l)\ \rho(c)\quad
                         \rho(r)\cdots\rho\sigma^{v-1}(r).
$$
Each nonempty side, read outwards, is a prefix of one fixed
one-sided word. The right infinite word is $\prod_{i\ge0}\rho\sigma^i(r)$,
and for the left use reversed output words and reversed images
of the letters in the substitution with seed suffix the reversal
of $l$. Both are morphic after adjoining a new seed with the
appropriate suffix and a fixed initial output. That output adds only
$O(1)$ factors of each length, which does not affect the lower
bound passed up by induction. Their polynomial
growth degree is at most $d-1$, since each prefix through level
$v$ fits in the piece. Every factor of a side occurs, reversed
if necessary, in all sufficiently late rows of $x$.

If a side is not eventually periodic its degree $e$ is between
$2$ and $d-1$. By induction it gives
$R(k)\gg k^{1+1/(e-1)}$, proving the first case and the ordinary
lower bound. At $d=2$ this cannot occur. Otherwise each side
is eventually periodic, truncated at a polynomial length.
An integer-valued polynomial modulo a fixed period is periodic
in the index, by clearing a common denominator. Group a fixed
number of consecutive rows so all terminal phases are fixed.
This gives the displayed polynomial rows, absorbing bounded
powers into the intervening words.

### Locating the changes and counting words

Take $m$ a common multiple of the tape lengths $|V_i|$ after
removing bounded powers. The discrepancy set
$A=\{i:x_i\ne x_{i+m}\}$ lies within bounded distance of the joins.
Each growing tape tends to infinite length, and its endpoint phases
are fixed. Thus the exact offsets at every join are fixed eventually,
including across row boundaries. In each row the discrepancy
positions are given by finitely many polynomials in the row index,
with the same degree-$d$ leading term from the row start. At least
one occurs since $x$ is not eventually periodic.

Consecutive gaps on this list, including to the next row, are
eventually constant or polynomial of degree between one and $d-1$.
At least one grows. Combine discrepancies joined by bounded gaps
into clusters of bounded size. Each cluster type has a fixed
finite profile between two fixed periodic tails when centered
at its first discrepancy. Different clusters separate without
bound. Every limit of windows centered farther and farther out
is therefore either periodic or a translate of a cluster with
both tails continued forever. Conversely every such cluster limit
occurs. Let $a$ count the distinct nonperiodic translation classes.

Here is the exact count. Center the cluster representatives so
their first discrepancy is at zero and the last is at $l_i\ge0$.
A length-$k$ word reading from a representative sees discrepancies
only on its first $k-m$ sites. When the entire cluster is visible
there are $k-m-l_i$ possible starts. Their words are distinct by
the first discrepancy. Across representatives the words are disjoint
for large $k$, since a full cluster with $m$ surrounding period
data determines both tails. More precisely, the visible discrepancies
and the actual word determine the continuation outwards on each
side by period $m$ where there are no further discrepancies.

There is one boundary detail if a partially visible cluster imitates
a smaller full cluster. To count without duplication, instead require
the first visible discrepancy to have at least $B$ places on both
sides within the $k-m$ sites, where $B>2\max l_i+2m$. This guarantees
full visibility and gives exactly $k-m-2B$ words per class for large
$k$. The remaining words with any visible discrepancy have it
within bounded distance of the left or right end. On either end
there are finitely many fixed starts or fixed ends in the list of
representatives. The distinct counts stabilize by nesting as $k$
grows, and the two ends are disjoint. With no visible discrepancy
a word is $m$-periodic and, for large $k$, contains a complete
period of one of the tails. Only a fixed finite set of periodic
phases occurs. This gives $R(k)=ak+c$.

Let $r$ be the smallest positive degree of a gap between consecutive
cluster starts. A long word meeting two clusters can start in only
$O(k^{1/r})$ rows up to a bounded initial adjustment, and within
$O(k)$ sites of a cluster. Indeed the intervening gap is at most
$k+O(1)$ and grows at least as the $r$th power of the row index.
Words away from such pairs are read from a periodic tape or a
single continued cluster, up to bounded end buffers. This gives
$p(k)=O(k^{1+1/r})$.

For the converse mark each first discrepancy of a cluster by a
one and all other sites by zero. This uses a fixed local rule
eventually, testing that the preceding bounded number of places
have no discrepancy. A degree-$r$ gap supplies $\gg k^{1/r}$
distinct gap lengths in $(k/2,3k/4)$ by polynomial growth and
eventual strict increase. Each gap can be placed at $\gg k$
offsets inside a length-$k$ marker word. The gap and offset are
recoverable since two gaps exceeding $k/2$ cannot both fit.
Return to the original word, paying only a fixed number of extra
letters for the local rule. This proves the matching lower bound,
completing the induction.

### Sharpness of the first alternative

For $d\ge3$ use the substitution $a_0\mapsto a_0$,
$a_i\mapsto a_i a_{i-1}$ for $1\le i\le d$ with seed $a_d$.
Code $a_{d-2}$ by one and every other letter by zero. The $n$th
iterate of $a_i$ has length $\sum_{j=0}^i\binom nj$ by Pascal's
identity, giving degree $d$.

The successive rows are increasing prefixes of the coded fixed
point from $a_{d-1}$. In that fixed point the ones start the
successive iterates of $a_{d-2}$ and have gaps
$\sum_{j=0}^{d-2}\binom nj$. This is an eventually increasing
polynomial of degree $d-2$. Its word count is
$\asymp k^{1+1/(d-2)}$ by the two-marker argument above. Every
such word recurs in the rows of the full expansion. Their terminal
zero runs diverge, so a recurrent length-$k$ word crossing a row
boundary can add at most one possibility per offset. Thus
$R(k)\asymp k^{1+1/(d-2)}$. This is a sharpness example for the
morphic classification alone.
