# A sharp window for a strict monotone progression

**Label — proof sketch.** Let $V_i$ be the lexicographic reading
of $D$ consecutive letters at $i$ in a word on $b\ge2$ ordered
letters. Test $V_i,V_{i+d},V_{i+2d}$ with $d>0$. Put
$m=b-2$, $P=2^m$. Monotonicity here requires strict comparisons.

* With **$D=P+1$**, absence of both monotone orders forces
  eventual period dividing $2P$. On a uniformly recurrent word,
  missing even one direction forces periodicity with period
  dividing $2P$. The width is sharp, including for aperiodic
  uniformly recurrent examples.
* There is a finite version. In a word of length $N\ge100P$
  missing both orders, some interval of length at least $N/4$
  has period at most $2P$.
* For **each direction separately**, $D=6P$ suffices arbitrarily
  late in every non-eventually periodic word.

Thus **257 digits** suffice for a monotone triple in every
sufficiently large proportional window of the decimals of $\pi$.
Indeed a stretch of period $p\le2P$ at start $s$ and length $H$
gives $\|(10^p-1)10^s\pi\|\le(10^p-1)10^{-H}$, so for each
of these finitely many $p$ the [one-term estimate](20261229-change-alternative.md#independent-bound-from-the-integer-subspace-theorem)
rules out $H$ proportional to unbounded $s$. This argument works
in any base with its corresponding $P$.

For decimal $\pi$, **1536 digits** suffice for both directions
arbitrarily late and hence, by [four short orders](20261229-four-short-orders.md),
for all six orders. This second bound may be far from optimal.
On $a+g\mathbb N_0$ group from $a$ in base $b^g$ and multiply
the resulting lengths by $g$ to recover original digits. Compare
[the earlier existence statement](20261229-six-tail-orders.md).
No lower bound on steps is asserted at these widths.

## Periodicity at the next digit

Now set $D=P+1$ and suppose both orders are absent. In the
uniformly recurrent case the absence of one order already
implies this by [reversal in time](20261229-six-tail-orders.md#reversing-comparisons-in-recurrent-words).

Suppose first $V_i=V_{i+d}$ for some $1\le d\le P$. The right tail
is then $d$-periodic. Otherwise let $v$ be the first subsequent index
with digit different from that $d$ earlier, so $v\ge i+D+d$.
The three readings at $v-2d,v-d,v$ are strictly monotone. The first
comparison differs first at offset $d$ and the second at offset zero,
with the same sign. Under uniform recurrence the period extends to the
entire word. Otherwise work on the periodic tail. If its least period $a$ had an odd factor greater than one,
take $q$ the largest power of two dividing $a$. All comparisons at
distance $q<a$ are strict by the same argument. Their signs alternate
on stepping by $q$, impossible around an odd cycle of length $a/q$.

Now assume comparisons at every distance $1\le d\le P$ are strict.
Write $s_i(d)=\operatorname{sign}(V_{i+d}-V_i)$. They alternate on
stepping by $d$. For every odd $k$ with $kq\le P$,
$$
                     s_i(kq)=s_i(q).
$$
Here is the [short sign argument](20261229-three-ranks.md#a-sign-rule-when-there-is-no-monotone-triple)
with the needed distance check. In units of $q$, start at zero and
induct on $k$. A first failure with $s_0(1)=+$, reversing comparisons
if needed, makes $k$ a valley between $0,2k$ and by induction a peak
between $2,2k-2$. Thus $s_0(2)=-$ and $s_{2k-2}(2)=+$, impossible
by alternation. Only comparisons at distances at most $k$ in those
units were used.

Choose $i$ with $s_i(P)\ne s_{i+1}(P)$, which exists by alternation.
Compare the two lists of readings with starts $i+j$ and $i+j+1$,
$0\le j\le P$. Within each list sort the indices $j$ by reading.
For each $q=1,2,4,\ldots,P$, split the classes modulo $q$ into
classes modulo $2q$. The two nonempty children of any node occur in
separate contiguous groups. Indeed all cross distances are odd
multiples of $q$, so the sign rule and alternation order the children
consistently, starting at the root and proceeding down. The orientation
in the first list at residue $0\le r<q$ is $s_{i+r}(q)$, and in
the second it is $s_{i+r+1}(q)$.

For $q<P$ every residue has both children present. At least one node
reverses, since $s_i(q)$ and $s_{i+q}(q)$ are opposite. For $q=P$
the node containing $0,P$ reverses by the choice of $i$. In the
sorted first list each reversing node costs a **different** strict
increase of first digit at the boundary between the children. Equal
first digits would preserve that comparison on shifting both starts
by one. Distinct boundaries correspond to distinct first splits of
adjacent entries.

There are $m+1=b-1$ levels, exhausting all possible strict increases.
Thus the sorted first digits are determined uniquely by these signs.
They start at the least digit, rise by one at every required boundary
and never rise elsewhere. Every sign used is unchanged under translation
by $2P$ since each $2q$ divides $2P$. Consequently the entire digit
word on $[i,i+P]$ agrees with its translate by $2P$. Moreover $i+P$
is also a valid origin because both signs there reverse together.
Iterating covers the right tail. Under uniform recurrence every
prefix recurs in this tail, so the period extends to the whole word.

## A finite interval

Number positions from zero and take $N\ge100P$. If two readings
at distance $d\le P$ agree, the same mismatch argument gives
period $d$ from the earlier start through position $N-P-1$.
This suffices if the earlier start is before $N/2$. In the
remaining case all signs with start before $N/2$ and step at
most $P$ are strict and alternate for starts in this range.

For any $0\le i\le N/3$ the odd-multiple induction for distances
at most $P$ uses only positions through $i+2P$. The first
change $s_i(P)\ne s_{i+1}(P)$ occurs with $0\le i<P$.
Repeat the sorted-list argument at origins $i+jP$, $j\ge0$,
through $N/3$. Comparing each list with its translate by $2P$
uses positions at most $N/3+5P+1<N/2$. Thus the letters agree
with their translates by $2P$ from $i$ through $\lfloor N/3\rfloor$,
giving the claimed stretch.

## Both directions separately

Suppose 123 is absent on some tail at width $6P$. Every uniformly
recurrent limit of translates has period dividing $2P$, by the
first part. Group into letters of length $2P$, keeping the
lexicographic order. Then 123 is absent on three grouped letters,
and for each $h$ there is $K(h)$ such that every interval of
$K(h)$ grouped letters contains $h$ consecutive equal ones.
Indeed, otherwise [take a uniformly recurrent limit](20261229-six-tail-orders.md#reversing-comparisons-in-recurrent-words)
avoiding such a run and ungroup it. Its period divides $2P$, so the
grouped limit is constant, a contradiction.

Write $w_j$ for the grouped letters and assume the word is not
eventually periodic. Every run of length at least two exits
downward. An upward exit would give 123 at the last two copies
and the exit. Trim the prefix to leave only recurrent letters
and let $m_0$ be the least of them. It cannot repeat consecutively.
Let $A$ be the greatest letter with unbounded runs, so $A>m_0$.
Fix $h\ge2$ exceeding all run lengths of higher letters and fix
$z$ with $w_z=m_0$.

Use maximal intervals of letters **at least** $A$ for records.
These are finite and unbounded in length. Truncate a record
starting at $s$ to length $H$, one more than the maximum length
of any earlier such interval. Along these records $H\to\infty$
and $s-H\to\infty$, since the prefix contains the previous record
and unboundedly many copies of $m_0$.

For the $K(h)$ consecutive positions $j$ beginning at
$\lceil(s+z)/2\rceil$, the reflected positions $2j-z$ all belong
to $[s,s+H)$ and $z<j<s$, for a sufficiently late record.
There is no letter strictly between $m_0$ and $A$ at these $j$ by
123 avoidance. Hence the guaranteed $h$-run has letter $A$.
Extend it rightward to its final position $J<s$, using $w_{s-1}<A$.
The next letter is lower.

For $u=1,2$ compare $j=J-u+1$ with $s\le k\le s+H-u-1$.
The former starts with $u$ copies of $A$ and then a smaller
letter, the latter with $u+1$ letters at least $A$. So $2j-k$
must carry a letter at least $A$ whenever nonnegative, by the
absence of 123 on three grouped letters. The two reflected
intervals overlap and cover
$$
                       [2J-s-H+1,\ 2J-s].
$$
The right endpoint is at least $z$ and less than $s$. The left
endpoint must exceed $z$ since $w_z<A$. Thus there are $H$
earlier consecutive letters at least $A$, contradicting the
record. Complementation gives 321.

## The construction at width P

Use zero-based indices $n$ and assign digit $v_2(n+1)$ when $P$ does
not divide $n+1$. At $n=P(j+1)-1$ assign digit $m+z_j$, where $z_j$
is any bit. Thus in base four the blocks are $0102$ and $0103$.

If $P\nmid d$, put $s=v_2(d)<m$. In the three readings, all digits
agree until the first offset $r\ge0$ at which $2^s\mid i+r+1$.
This occurs within $P$ digits. At that offset the valuations alternate
between exactly $s$ and strictly larger, so the center is a strict
extremum. If $P\mid d$, there are at most two readings on that phase,
since each window contains only one varying digit. This rules out
both strict monotone orders for every bit stream. Shortening a reading
cannot create a strict order.

### Uniform recurrence

The recurrence and distinct-window arguments work for every $b\ge2$.
For $j\ge0$ put $r_j=2^j$ and $Q_j=2^{r_j+6}$.
Force the first $r_j$ bits to repeat at every positive multiple of
$Q_j$. Fill all other sites by independent fair bits. The copying is
consistent since $Q_j\mid Q_{j+1}$. When a site is covered by two
instructions, its source under the larger period is either the
smaller source or itself a copy of that smaller source. Every finite
factor is in a prefix repeated with bounded gaps. This gives uniform
recurrence also after digit coding, with a two-sided extension obtained
by taking a limit at arbitrarily late copies of increasing prefixes.
Every finite factor of that extension belongs to the original language,
so its recurrence bounds and order avoidance persist.

For an interval of $l$ bit sites in $[0,Y)$, $Y\ge2$, the number of
forced sites is at most
$$
      l\sum_{j\ge0}r_j/Q_j+\sum_{Q_j\le Y}r_j
                     \le l/16+2\log_2 Y.
$$
Indeed each copy train covers at most $r_j$ sites per full period
and at most $r_j$ in the remainder. For two distinct starts the
probability of matching length-$l$ bit windows is at most
$2^{-15l/16+2\log_2 Y}$, by exposing the later window in increasing
order. Each fresh bit must equal one already exposed, even for
overlapping windows. Taking $Y$ dyadic and $l=\lceil10\log_2 Y\rceil$
gives a summable union bound over all pairs. Distinct digit phases
disagree within $P$ digits by the valuation rule, so almost surely
all digit windows in $[0,N)$ are distinct at length $O_b(\log N)$.

### Separation without a recurrence assumption

For a separate arithmetic control in decimal, take independent
fair bits with no copying. This gives a fixed rational plus an
expansion in base $10^P$ with independent bits. The [small-ball
and union bound argument](20261229-carried-series.md#actual-word-indicators)
works with exponent $\log 2/\log(10^P)$, since the translation
only moves the tested arc. Thus even the fixed-term sparse
multiplier separation there holds almost surely. It cannot
force a monotone triple on 256 digits, nor can it force all
six orders on three digits.

## Small alphabets

For binary digits of $\pi$ the two monotone orders already follow on
two-digit readings arbitrarily late. Indeed an occurrence of $00$
exiting to $1$ gives $00,01,1*$ at step one. If $00$ disappears
eventually, the [three-pair result](20261229-ordered-pairs.md) gives
the order instead. Complementation handles the other direction.
For ternary, the periodicity test above gives period dividing four
on every uniformly recurrent limit of a tail omitting one order on
three-digit readings. It does not settle that case for $\pi$.
