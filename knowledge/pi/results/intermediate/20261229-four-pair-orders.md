# Four strict orders on adjacent pairs without a pair hypothesis

**Label — proof sketch.** Let $w$ be a word of length $N$ over a
fixed ordered alphabet of size $b$. Write $L$ for the longest
stretch of period one or two and $Y_i=w_iw_{i+1}$ for two-letter
readings in lexicographic order. For some constant $C_b$, whenever
$N>C_bL$, at least **four different strict orders** occur on
$$
                         Y_i,Y_{i+d},Y_{i+2d}
$$
with $d\ge1$ and all letters inside the word. The orders need
not use the same step. More precisely, for the set of orders present,

* if $123$ is missing, then $132,213,231$ are present,
* if both peaks $132,231$ are missing, then both valleys $213,312$
  are present,

and likewise with all values complemented. If both monotone orders
are absent the first rule and its complement give all four others.
If exactly one is absent they give three others. If both are present,
the second rule and its complement give at least two others.

Thus for the actual digits of $\pi$ in **every fixed base** each
sufficiently large proportional window has at least four orders on
two-digit readings. The [one-term bound](20261229-change-alternative.md#independent-bound-from-the-integer-subspace-theorem)
excludes $L$ proportional to the window length at starts of at most
a fixed multiple of that length, as in
[four short orders](20261229-four-short-orders.md). If $N/L\to\infty$,
there are four orders each with $\gg_b N/L$ witnesses with pairwise
disjoint digit supports, by subdivision into blocks of length
$\lfloor C_bL\rfloor+1$ and pigeonholing a common set of four.
Assign one quarter of those blocks to each order.
In particular at least four orders occur arbitrarily late for $\pi$.
No specific quartet is asserted uniformly in the windows.

The earlier [ordered pairs](20261229-ordered-pairs.md) gives four
**prescribed** orders after relabeling on a three-pair tail, with
large steps in a wider window. [Four short orders](20261229-four-short-orders.md)
gives the four prescribed nonmonotone orders using three digits.
Here the reading length is two and the alphabet and pair set are
unrestricted. There is no lower bound on the step beyond one.

## Two inputs for the finite argument

We work by contradiction on a sequence of words with $N/L\to\infty$
and the indicated orders missing. We may choose a counterexample
sequence with as few different two-letter readings as possible,
passing to a subsequence so that their set is fixed. Then every
interval of length $\gg N$ contains every such reading for large $N$.
Otherwise the offending subwords give a smaller counterexample.
In particular every letter occurs with gaps $o(N)$ including
the initial and final gaps. All local calculations are made in
the interior, with room for each indicated reading. In following
a process forward from the first third one can stop upon entering
the last third. Every run and every gap just considered has length
$o(N)$, so a bounded number of such lengths is harmless.

**Binary intervals.** No interval of length $\gg N$ on letters
$x<H$ with $x$ isolated can lack $123$ or $312$. Indeed writing
$A=HH$, $B=Hx$, $C=xH$, these are $CBA$ and $ACB$ respectively.
Reversing the digits swaps these two tests. Here is why the
[local proof for ordered pairs](20261229-ordered-pairs.md#local-consequences-of-missing-one-order)
applies even in one such interval. Relabel $H,x$ as $0,1$ and
take $D=1$. Every fixed positive fraction of the interval contains
a marker and an $A$, since otherwise a constant or alternating
stretch has length $\gg N$. Hence in the middle half the local
proof excludes any stretch of $K$ digits containing a marker
in every eleven digits, for its fixed absolute $K$.

To produce such a stretch use the
[small-set construction](20261229-ordered-pairs.md#producing-a-region-of-bounded-marker-gaps).
It applies inside any fixed positive fraction for large $N$, as
the required marker test there is on a fixed fraction. Start with
a marker near the middle. At each step place the auxiliary set $X$
behind the midpoint of the current set $Y$, at distances between
$\eta n$ and $2\eta n$, where $n$ is the interval length. Each step
preserves gaps at most eleven and increases diameter from $W$ to
at least $2W+40$. Only a fixed number $t$ of steps is needed to
reach $K$, and the diameters up to stopping are bounded by $2K+203$.
Taking $\eta<1/(100(t+1))$ keeps all operations in the middle half,
since each midpoint moves by at most $2\eta n+2$. This gives the
contradiction. The many-band argument of the earlier result was
needed for a growing step threshold.

**Constant runs.** If $123$ is absent and every sufficiently long
factor contains an $h$-run for each fixed $h$, uniformly in the
sequence, the [finite grouped-alphabet lemma](20261229-six-finite-orders.md#a-finite-lemma-on-the-grouped-alphabet)
contradicts $N/L\to\infty$. We apply that lemma directly to the
original alphabet, without grouping.

## When 123 is missing

Every run of two or more equal letters exits downward, since the
last two copies and a higher exit give $123$.

### Forcing 213

Suppose also $213$ is missing. Take a greatest reading $M$ in the
middle third. Whenever $Y_k=M$, at least one of $Y_{k-2},Y_{k-1}$
equals $M$. Otherwise these two smaller readings must be equal to
avoid $123$ and $213$. Equality forces three equal letters, and
$Y_k$ being greater gives an upward exit. Following the copies
backward forces period at most two on a proportional interval.
Indeed identical letters in $M$ fill the whole interval constantly,
and distinct letters in $M$ force spacing exactly two.

### Forcing 132

Suppose instead $132$ is missing. Start with a least reading $xt$
in the middle third. We must have $x<t$. A smaller $t$ would give
a smaller reading immediately, and $xx$ could neither exit downward
by minimality nor upward by the run rule. At a copy of $xt$ starting
at $i$, let the following run of $t$ have length $r$, with its exit
at $k=i+r+1$. If $r=1$, the readings at $i+1,i+2$ differ and the
first exceeds $xt$, so $Y_{i+2}=xt$ to avoid $123$ and $132$.
For $r\ge2$ the exit is lower. Even $r$ gives $132$ using $i$ and
$i+r$ as endpoints, since their midpoint reads $tt$. For odd
$r\ge3$ use $i,k$ instead. Their midpoint reads $tt$, so $Y_k=xt$
or again $132$ occurs. Iterating gives a proportional binary interval
with $x$ isolated, a contradiction.

### Forcing 231

Suppose now $231$ is missing. For any progression a strict rise on
the first two readings forces the third reading into the closed
interval between them. We first show what happens once $HxH$,
$x<H$, occurs. Use starts $n-2,n-1,n$ for its three letters.
Let the run of $H$ beginning at $n$ have length $r$ and next
letter $d$. Then $d<H$ by the run rule for $r\ge2$ and by absence
of $123$ on $x,H,d$ for $r=1$.

* For $r\ge2$, even $r$ is impossible. The readings from $n-2$
  to $n+r$ with their midpoint begin $Hx,HH$ and end below $Hx$.
  For odd $r\ge3$, use $n-2$ with each endpoint $n+r-1,n+r+1$.
  Both midpoints read $HH$. Thus both endpoint readings are in
  $[Hx,HH]$. This gives $d\ge x$ and the new pattern $HdH$.
* For $r=1$, the rise from $xH$ to $Hd$ forces $d\ge x$.
  If $d>x$, use the rise $Hx,Hd$ at step two. The reading at
  $n+2$ is in $[Hx,Hd]$, giving $HdH$.
  If $d=x$, the rise $xH,Hx$ forces $w_{n+2}=h\ge H$.
  Equality gives the original pattern again. For $h>H$, the
  step-two rise $xH,xh$ and the step-one rise from $xh$ to the
  reading beginning with $h$ force $Y_{n+3}=xh$. This gives
  the new pattern $hxh$.

Thus the two levels never decrease. There are at most $2b$ changes
of levels. Each transition advances by at most $L+3$, and an
unchanged transition simply appends copies of $H$ separated by
isolated $x$'s. If a pattern $HxH$ occurs in the first third, the
iteration therefore produces a proportional binary interval of the
forbidden kind.

It remains to consider first thirds with no $HxH$. On them the
constant-run hypothesis above must hold. Otherwise take a uniformly
recurrent limit of arbitrarily long factors without an $h$-run,
as in [reversing comparisons](20261229-six-tail-orders.md#reversing-comparisons-in-recurrent-words).
On two-letter readings this limit avoids both monotone orders and
both peaks, by the same van der Waerden transfer of a finite witness.
A nonconstant uniformly recurrent limit has no equal neighboring
letters, since their exit would give a monotone triple. At an interior
occurrence of its greatest letter $H$ both neighboring readings
are smaller. Equality of those readings, forced by absence of peaks,
gives $HxH$ starting at this maximum, impossible. A constant limit
contradicts the missing $h$-run. The finite grouped-alphabet lemma
on these first thirds now finishes the proof.

## When both peaks are missing

Take $H$ the greatest letter. At an isolated $H$ both neighboring
readings are smaller, so they agree. The two surrounding letters
are equal and another $H$ follows two sites later.

For a run $[s,s+r)$ of $H$ with $r\ge2$, write $e=s+r-1$ and let
$x,y<H$ be the letters at $s-1,e+1$. Even $r$ gives a peak at the
midpoint of $s-1,e$, since it reads $HH$ and the endpoints read
$xH,Hy$. For odd $r\ge3$ take endpoints $s-2,e$. Their midpoint
again reads $HH$, and the endpoint readings are both smaller.
Thus $w_{s-2}=H$ and $x=y$. In particular $s-2,s-1,s$ gives
$213$. If $213$ is missing, every interior maximum is isolated
and the preceding paragraph forces a proportional alternating
stretch, impossible.

Finally suppose $312$ is missing. If a gap of $g\ge2$ lower letters
separates two interior $H$-runs, the earlier run must have length
at least three and the later run must be a singleton, by the two
preceding paragraphs. Write $e$ for the last $H$ of the earlier run
and $k=e+g+1$ for the next $H$. Take $i=e-1$ or $e-2$ of the parity
of $k$. Its reading is $HH$, the midpoint lies in the lower gap
and the endpoint $k$ reads $H$ followed by a lower letter. This is
$312$. Consequently all interior gaps consist of a single lower
letter, and this letter is unchanged across each $H$-run. This
again gives a proportional binary interval with an isolated lower
letter, contradicting the binary input.

## Sharpness

The [two-digit example](20261229-four-short-orders.md#two-digits-can-fail)
misses both peaks with bounded stretches of period at most two.
For another example in any base $b\ge3$ concatenate $01$ and $02$
according to any nonperiodic binary sequence with bounded runs.
At odd steps the two outer readings belong to one digit band and
the middle reading to the other, so it is an extremum. At even
steps only two readings are possible. Thus both monotone orders
are missing, again with bounded stretches of period at most two.
These examples concern the finite combinatorial hypothesis. They
do not decide any individual missing order for $\pi$.
