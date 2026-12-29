# Orders of three tails on exact arithmetic progressions

**Label** — proof sketch. Put $x_i=\{b^ix\}$ for an irrational
$x$ and an integer base $b\ge2$. A pattern such as $231$ gives
the ranks of $x_i,x_{i+d},x_{i+2d}$ in index order, so $231$
means $x_{i+2d}<x_i<x_{i+d}$.

* In **every** infinite arithmetic progression of nonnegative
  indices one can find three equally spaced indices in each
  of the orders $123,321,231,213$, and in at least one of
  $132,312$. Thus at least **five** orders always occur.
  This is sharp.
* Missing $132$ or $312$ forces asymptotically long constant
  runs in grouped digits as specified below. In particular,
  for **$\pi$ all six orders occur in every such progression**,
  by the [one-term estimate from the integer Subspace Theorem](20261229-change-alternative.md#independent-bound-from-the-integer-subspace-theorem).
  No hypothesis on the number of recurrent pairs is made.
  For any fixed residue class, step divisor and lower bound,
  all the indices can be required to lie in that class, with
  the step divisible by the prescribed integer and both start
  and step above the bound. Just pass to a suitable subprogression.

Distinct tails can be ordered using finite blocks from the same
starts. In fact for $\pi$ there is **one fixed reading length for
each fixed progression** at which all six orders occur arbitrarily
late. We give no explicit length, uniformity across progressions
or unbounded-step conclusion for that same length. In particular
the divisibility assertion above may use a longer reading.
All digit positions are zero-based. Compare
[three ranks at proportional steps](20261229-three-ranks.md) and
[all six orders on three-digit readings under a pair restriction](20261229-six-orders.md).

## Reversing comparisons in recurrent words

It suffices to study the full sequence. For indices $a+dj$ use
$\{b^a x\}$ in base $b^d$. Replacing $x$ by $-x$ reverses the value
order and complements each digit. Thus it suffices to consider
the three patterns $123,231,132$ individually. Order the suffixes
lexicographically, which gives the same comparisons on shifts of
an irrational expansion.

Suppose one of those three orders is absent. It stays absent in
every limit of translates in the topology of agreement on finite
prefixes, since the strict order would have finite witnesses.
In every uniformly recurrent limit (each factor occurs with
bounded gaps) the reverse **in time** is absent too. Indeed if
that reverse order occurs at $i,i+d,i+2d$, take a finite factor
starting at $i$ long enough to certify the comparisons. Its starts
have bounded gaps. There are three such starts $u,u+t,u+2t$
with $t>d$. To see this, color each multiple of $d+1$ by its
bounded forward distance to the next start, and apply van der
Waerden's theorem to those colors. The positions
$$
                 u+2d,\qquad u+t+d,\qquad u+2t
$$
give the forbidden order with step $t-d$.

For $123$, a uniformly recurrent limit can therefore have no
strictly monotone progression. By the [finite monotone test](20261229-three-ranks.md#why-the-first-digit-cannot-realize-all-the-reversals)
there is a length $C_b$ such that a stretch of $C_b$ distinct
suffixes contains a monotone triple. Its proof works verbatim on
distinct strings in lexicographic order. It uses only distinctness
on the test interval and the preservation of comparisons on
shifting two equal initial letters. Thus the first $C_b$ suffixes
of a uniformly recurrent limit include two that agree. The limit
is eventually periodic with period smaller than $C_b$, and hence
periodic by uniform recurrence. Indeed every prefix recurs in its
periodic part.

For either $132$ or $231$, a uniformly recurrent limit cannot
have a peak on three distinct suffixes. A nonperiodic one has
distinct suffixes and bounded constant runs, since a constant
point in its orbit closure would omit some recurrent letter.
This contradicts the [peak argument](20261229-three-ranks.md#peaks-and-valleys)
which only uses absence of proportional constant runs. A periodic
point of least period at least three has a peak centered on its
largest suffix with step one. Thus only periods one and two
remain in these cases.

Take $P=C_b!$ for $123$ and $P=2$ for the other cases. Group the original expansion into base $B=b^P$
letters $w_j$. Let $y_j=x_{Pj}$. There is still no progression
of the missing type. For every $h\ge1$ there is $K(h)$ such that every
interval of $K(h)$ grouped letters contains $h$ consecutive
equal letters.

Otherwise arbitrarily long intervals without such a run yield
a limit of translates in the grouped alphabet with no such run.
The shift orbit closure of this limit contains a uniformly
recurrent point. Indeed take a minimal nonempty compact forward
invariant subset by nested intersection. Every orbit in it is
dense, so finitely many inverse shifts of the cylinder of any
factor cover the subset. This gives bounded gaps. Ungrouping
this point gives a uniformly recurrent limit of translates of
the original string, since any ungrouped factor lies in a fixed
finite block of grouped letters that recurs with bounded gaps.
Its period divides $P$. The grouped point is constant, a
contradiction.

## Order 123

Assume there is no increasing triple.

Any run of at least two copies of a grouped letter exits to a
smaller letter. There is an exit by irrationality. An upward exit
would give three increasing tails starting at the last two copies
and the exit. In particular the least letter $m$ anywhere in the
grouped word cannot repeat consecutively. Fix a position $z$ of
$m$. Let $A$ be the greatest letter having runs of unbounded length.
Such a letter exists by the preceding argument, and $m<A$.

Fix $h\ge2$ exceeding the lengths of all runs of letters greater
than $A$, and put $K=K(h)\ge h$. Every interval of letters at least $A$
is entirely $A$ after discarding its first $K$ places. Indeed its
first $K$ places, if present, must contain $AA$ and the only possible
exit is downward. Put $L=K+3$ and $W=K(L)$.

Take a new record run starting at $s$ and truncate its length to
$H$, one more than the maximum length of an earlier $A$-run. We
can take both $s,H$ arbitrarily large, with $s-H$ tending to
infinity. Indeed the prefix before $s$ contains the preceding
record of length $H-1$ and unboundedly many letters other than $A$.
For the $W$ consecutive positions $j$ starting at
$\lceil(s+z)/2\rceil$, the reflected positions $2j-z$ all belong
to $[s,s+H)$ and $z<j<s$, for a sufficiently late record.
There is no letter strictly between $m$ and $A$ at these $j$,
since that would give an increasing triple. Thus the guaranteed
constant $L$-run there has letter $A$. Let $J<s$ be its last
position after extending it maximally to the right. It is
followed by a smaller letter.

For $1\le u\le L$ the tail at $j=J-u+1$ starts with $u$
letters $A$ followed by a smaller letter. It is below every
tail starting at $k\in[s,s+H-u-1]$. Thus $2j-k$ must carry
a letter at least $A$ whenever it is nonnegative, or the three
tails would strictly increase. For large $H$ these reflected
intervals overlap and cover
$$
          [2J-s-H-L+3,\ 2J-s].
$$
The right endpoint is at least $z$ and less than $s$.
The left endpoint must be greater than $z$, since the letter
at $z$ is $m<A$. Thus the whole interval of length
$H+L-2$ is available and consists of letters at least $A$.
Removing the first $K$ places gives at least $H+1$ consecutive
copies of $A$ before $s$. This contradicts the preceding record.

## Order 231

Assume this order is absent, so $y_k<y_i<y_j$ is forbidden
for $i<j<k$ in progression. First, if five consecutive letters
$c$ end immediately before a larger letter at $s$, there is
**no later run of three** $c$'s.

To see this, work up to the first later position $k$ carrying
a letter below $c$, or indefinitely if none exists. A $ccc$
there, taking its run start $t>s$, is preceded by a nonempty
string of higher letters. Take $i$ the last $c$ before that
string. Of $t,t+1$ take the endpoint matching the parity of $i$.
The midpoint is in the higher string. The endpoint starts with
$cc$ while $i$ starts with $c$ and then a higher letter.
This gives $231$. Thus no such run occurs before $k$.

If $k$ exists and $k-s\le5$, reflect $k$ about $s$ for $231$.
Otherwise, for finite $k$ take $i=s-4$ or $s-5$ matching its
parity. The midpoint starts with three letters at least $c$
including one higher, since these positions are in $[s,k)$.
Thus it is higher than $y_i$, whereas $y_k<y_i$, again
impossible. This proves the claim.

Let $c$ be the largest letter having unbounded runs. Every
run of at least five $c$'s exits downward by the claim.
By the grouped constant-run property and bounded lengths of
higher runs, every sufficiently long maximal interval $[u,v)$
with letters at least $c$ contains five consecutive $c$'s.
Hence it ends in at least five $c$'s and $w_v<c$.
Such intervals are finite, since otherwise the five $c$'s
would have no exit. They have unbounded lengths.

Take two such long intervals in order. Write $s$ for the
earlier one's excluded right endpoint and $[u,v)$ for the
second. Then
$$
                     [2u-s+2,\ 2v-s-4)
$$
contains no digit below $c$. If $k$ carried one, take $i=s-1$
or $s-2$ with matching parity. The midpoint lies in $[u,v-3]$,
so its first three letters are at least $c$. The tail at $i$
begins with $c$ or $cc$ and then a smaller letter. Once again
$y_k<y_i<y_{(i+k)/2}$.

Iterate, denoting the maximal intervals by $[u_j,v_j)$ with
length $L_j$. Use $s=v_{j-1}$ at the next step. The new
interval of letters at least $c$ has length $2L_j-6$ and ends
strictly beyond $v_j$. Since $w_{v_j}<c$, the maximal interval
containing it starts strictly beyond $v_j$ as well. Starting
with lengths sufficiently large, this gives
$$
 L_{j+1}\ge 2L_j-6,\qquad
 u_{j+1}-u_j\le (u_j-u_{j-1})-L_{j-1}+2.
$$
The positive start differences must eventually become negative.
This contradiction proves $231$, and complementation gives $213$.

## Order 132 and the cost of omitting it

Now forbid $y_i<y_k<y_j$ for $i<j<k$ in progression.
Every sufficiently late run of length at least two exits **upward**.
Otherwise let $c$ be its letter and $i$ the last earlier position
below $c$. Such a position exists for all sufficiently late
downward exits, since the finite alphabet has only finitely many
first occurrences. Choose $k$ of the same parity as $i$ among
the last two copies of $c$. At $j=(i+k)/2$, either a larger
letter intervenes from $j$ through $k$, or the copies of $c$
continue to the downward exit. In both cases $y_i<y_k<y_j$.
By complementation, missing $312$ would require every sufficiently
late long run to exit downward, with the **same grouping** $P=2$.
Since there are arbitrarily late long runs, the two patterns
cannot both be missing.

Let $A$ be the least letter with unbounded runs. Fix $h\ge2$
exceeding all lengths of smaller-letter runs and put $K=K(h)$.
Take a sufficiently late $A$-run of length $F\ge4K$ ending just
before $e$. Let the next $A$-run of length at least $h$ start
at $e+z$ and have length $G$. Both exit upward. The positions
$j$ carrying letters above $A$ in $[e,e+z)$ include $e$ and have
successive gaps at most $K$, since each $K$ consecutive positions
in the gap contain an $h$-run. Their last one $v$ satisfies
$v\ge e+z-K$.

The endpoint $t=e+z+G-1$ cannot lie in any of the intervals
$$
                      [2j-e+2,\ 2j-e+F] .
$$
Otherwise its reflection about $j$ starts with at least two
copies of $A$ while $t$ starts with $A$ then a higher letter,
giving $132$. These intervals cover $[e+2,2v-e+F]$. Hence
$t>2v-e+F$.

Now $k=2v-e+F\ge e+z$ lies in the second run. Reflecting $e-F$
about $v$ gives $y_k<y_{e-F}$, since otherwise we have $132$.
Thus at least $F$ copies of $A$ remain at $k$, or its upward
exit would give the larger tail. Consequently
$$
                  G\ge 2F+z-2K .
$$
Iteration gives lengths $F_n$ growing at least geometrically,
at starts $s_n$ with $F_{n+1}-s_{n+1}\ge F_n-s_n-2K$.
It follows that $\liminf F_n/s_n\ge1$.

For $\pi$ this is impossible, even after passing to any of the
fixed arithmetic progressions in the statement. A constant run
of length $F$ in base $b^{2d}$ at grouped start $s$ gives
$$
           \|(b^{2d}-1)b^{a+2ds}\pi\|
                 \le (b^{2d}-1)b^{-2dF}.
$$
Here $a$ is the initial offset, $d$ the prescribed stride and
$\|\cdot\|$ denotes distance to the nearest integer. The cited
one-term estimate excludes this for $F\ge s/2$ at unbounded
$s$, since $b^{2d}-1$ is fixed. Complementation gives exactly
the same estimate. This proves both remaining orders for $\pi$.

## A fixed reading length, even for the last two orders

Here is a stronger conclusion for $\pi$. For each **fixed**
infinite progression $a+d\mathbb N_0$ there is a finite $D$ such
that every one of the six orders occurs arbitrarily late in
that progression on the **first $D$ digits** of the tails.
The read length can depend on the progression. We give no bound
on it. This does not follow formally from strict tail comparisons
at unbounded positions.

Group first into base $b^d$. If the assertion fails, some one order
is eventually absent at **each fixed reading length**, with a
cutoff that can depend on the length. Otherwise take the largest
of the six lengths. By complementation it suffices to treat the
same three cases as before. All limits taken along positions
tending to infinity avoid the strict order. Thus the grouping
argument still applies, since counterintervals to the constant-run
property can always be taken arbitrarily late. For every fixed
number of grouped letters the corresponding order of their
integer readings is eventually absent as well.

For $123$, the upward-exit test needs only two letters. Take $m$
to be the least **recurrent** letter and ignore a finite prefix.
The constants $h,K,L,W$ depend only on the grouped word. Take
$z$ beyond the cutoff for $L+1$ letters and choose the records
on this tail. The midpoint contradiction needs only one letter.
In the last reflection each prohibited earlier letter below $A$
gives a comparison using at most $u+1\le L+1$ letters. In
particular, when the reflected interval contains $z$ one can
use $z$ itself. Thus the argument goes through. For $231$ the
comparisons use at most four letters throughout, giving the same
conclusion.

### How the lengths increase

For $132$ the proof of upward exits uses at most three letters.
One can take the earlier lower position beyond the cutoff, since
only recurrent exit letters need be considered sufficiently late.
Keep $A,h,K$ from that proof. List consecutive maximal $A$-runs
of length at least $h$, writing their starts as $s_n$, lengths
as $F_n$, and gaps as
$$
          e_n=s_n+F_n,\quad
          z_n=s_{n+1}-e_n,\quad
          I_n=[e_n,s_{n+1}).
$$
The letters at $e_n$ are above $A$.

We have
$$
                     F_{n+1}-F_n-z_n\longrightarrow+\infty .
                     \tag{1}
$$
Indeed, in the earlier two-run argument set $F=F_n$, $G=F_{n+1}$,
$z=z_n$. The exclusion for $t$ needs only two letters. Fix any
$R>2K$, use a sufficiently late run with $F\ge R+1$, and take
$k=2v-e+F$ as before. If at most $R$ copies of $A$ remain at
$k$, the upward exit gives $132$ in at most $R+1$ letters, since
the reflected start $e-F$ still has at least $R+1$ copies.
Thus $G\ge F+z+R-2K$. This can be iterated starting with one
sufficiently long run for each fixed $R$. This proves (1).

It follows that the successive differences of $s_n$ have
increments tending to infinity. Indeed
$$
 (s_{n+2}-s_{n+1})-(s_{n+1}-s_n)
             =F_{n+1}-F_n-z_n+z_{n+1}.
$$

### An interval of comparable run lengths

Take $W$ large enough for a three-term progression in any
$B$-coloring of $W$ consecutive integers, and put
$\epsilon=1/(20(W+3))$. There are arbitrarily large $n$ with
$$
     F_{n+W+3}\le(1+\epsilon)F_n .
$$
Otherwise the lengths grow at least geometrically every $W+3$
indices. By (1), $z_j\le F_{j+1}$ eventually, so summing by
geometric groups would give $s_n=O_W(F_n)$, contrary to the
one-term estimate for $\pi$. Write $F=F_n$. In this interval
the lengths lie in $[F,(1+\epsilon)F]$ and each intervening gap
has $z_j\le\epsilon F$.

For $n+1\le j\le n+W$, each $z_{j-1}$ in fact tends to infinity
as these intervals go to infinity. Reflect $e_{j+1}-1$ about $e_j$.
The resulting position is
$$
       i=s_j-(F_{j+1}-F_j+z_j-1).
$$
It precedes $s_j$ by a distance tending to infinity by (1), but
by at most $2\epsilon F$. If $i\le e_{j-1}-2$ it starts with
two $A$'s in the preceding run. The center has letter above $A$
and the endpoint starts with $A$ followed by a higher letter,
giving the forbidden order. Thus $i\ge e_{j-1}-1$, which proves
the gap assertion.

### Coloring the gaps

For $n\le j<n+W$ choose the last maximal constant run of length
at least $h$ inside $I_j$. It exists for large $n$ by the gap
assertion and the choice of $K$. Its letter $c_j$ is above $A$
by the definition of the gaps and of $h$. If $t_j$ is its last
position, then $u_j=t_j+1$ has a higher letter by the upward-exit
rule, and $s_{j+1}-K\le u_j<s_{j+1}$ by the choice of the last run.

In fact no letter above $c_j$ occurs in $[s_j,u_j)$. Otherwise
take the first such position $p$. It lies in the gap before
the selected run. Hence $t_j-p\ge h\ge2$ and $2p-t_j\ge s_j$,
since the preceding run is longer than the entire gap.
The reflected start has its first two letters at most $c_j$.
The endpoint $t_j$ starts with $c_j$ followed by a higher letter.
The center $p$ starts higher still than $c_j$, giving $132$.

Choose $a'<b'<c'$ in progression among the gap indices with the
same color $C=c_{a'}=c_{b'}=c_{c'}$. The difference
$$
          \Delta=s_{c'+1}-2s_{b'+1}+s_{a'+1}
$$
tends to positive infinity by (1), uniformly over these choices.
It is at most $2W\epsilon F$ since each successive spacing lies
in $[F,(1+2\epsilon)F]$. Thus
$$
        i=2u_{b'}-t_{c'}=s_{a'+1}-\Delta+O(K)
$$
lies in $[s_{a'},u_{a'}-2]$ for all sufficiently late such
intervals. Its first two letters are at most $C$. The center
$u_{b'}$ starts above $C$, and the endpoint $t_{c'}$ starts
with $C$ followed by a higher letter. This is $132$ again,
contradicting eventual absence even at two letters. The argument
proves the fixed reading claim.

## A consequence for constant words

For each fixed progression there is a $D$ such that all six
orders occur arbitrarily late on blocks of that length for $\pi$.
If, for even one order on one progression, no fixed positive
lower bound on **all three** tail distances is possible arbitrarily
late, then **every constant word on zero and every constant word
on $b-1$ occurs**. Indeed take witnesses of that order on length
$D$ blocks at starts tending to infinity. Some two tails with
different length-$D$ prefixes come arbitrarily close along a
subsequence. Once the distance is smaller than $b^{-D-m}$, their
cells are adjacent and on opposite sides of the common endpoint.
The next $m$ digits of the lower tail after its prefix are all
$b-1$, and those of the upper tail are zero. This works for
arbitrary $m$. In decimal these are the two constant-word
benchmarks of the [frontier](../../../../FRONTIER.md).

This implication does not show that either constant word occurs
at unbounded lengths. A three-pair expansion can instead realize
all six orders with distances bounded below on each progression.

## Sharpness and scope

In any base put ones exactly at zero-based positions $2^r-1$ for integers
$r\ge0$, with zeros elsewhere. This irrational avoids $132$
everywhere. For $i<j<k$ in progression let $p$ be the next
one at or after $j$. If $k\le p$ then $x_k>x_j$ by the shorter
delay to the next one. Otherwise $k\le2p$ and the next one
after $p$ is at $2p+1$. The delay at $k$ is then at least
$i+1$, whereas the delay at $i$ is at most $i$. Thus $x_k<x_i$.
The long zero runs also attain the limiting ratio one, including
after grouping into pairs.

Conversely in decimal the irrational with ones exactly at
positive square positions has all six orders on every infinite
progression. Indeed in any fixed grouping its constant runs have
length sublinear in their starts, so the same proof applies.
There are only three recurrent pairs $00,01,10$. The same reasoning
works after relabeling these two digits to avoid the first digit of
any specified nonempty word. Thus the orders
alone cannot force a fourth pair or a prescribed word in $\pi$.
