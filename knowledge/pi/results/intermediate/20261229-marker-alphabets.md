# Distinct marker differences force at least seven digits in the square

**Label** — proof sketch with an exact finite check. Keep the hypotheses
and notation of [the six-digit result](20261229-sidon-square.md).
If the markers of a three-pair decimal $\pi$ have distinct positive
differences after a finite prefix, **at least seven decimal digits
recur in $\pi^2$**. The previously given four-digit control separates
this assertion too. The argument does not force four pairs in $\pi$.

## Fewer phases

Let $a$ be the loop digit and $h$ the difference between the isolated
digit and $a$. The six cases $3\nmid a$ already have nine digits
by the square pattern estimate and the subsequence argument in the
six-digit result. For $a=0,9$ the background $u$ terminates, so the
phase $j_n/81$ in (1) there is zero for all sufficiently late markers.

For $a=3,6$, write $u=v/(3\cdot10^L)$ with $3\nmid v$. For the
$i$th marker $n$ we have eventually, modulo one,
$$
               j_n/81=v^2/9+2hv(i-1)/3.
$$
Indeed $10\equiv1\bmod9$ and the preceding marker gaps eventually
exceed $L$. Thus the phase is either fixed in $\{1,4,7\}/9$ when
$3\mid h$, or cycles through these three values otherwise. Here
$|h|\le6$. Write $p=1$ or $3$ for the number of phases. Each occurs
$J/p+O(1)$ times among the first $J$ markers.

Assume that a fixed six-element set $Y$ contains every recurrent
digit of the square. For each phase $\theta$ the marker limit (2) gives
$$
          2h\pi+\theta\equiv
          \sum_{i\ge1}(y_i-h^2s_i)10^{-i}\pmod1
$$
where $y_i\in Y$, $s_i\in\{0,1,2\}$, and at most one $s_i$ equals
1. Every subsequence of markers having this phase has a further
subsequence with such limits of the corresponding digits and counts.
Hence any condition on finitely many $s_i$ that holds for every
such limit holds eventually for the actual counts $s_{n,i}$ at
that phase.

## Finite forcing

Let $d_i$ be the fractional digits of $2h\pi+\theta$. The floors
$e_i$ of the tails $\sum_{j>i}(y_j-h^2s_j)10^{i-j}$ satisfy
$$
 \lfloor-2h^2/9\rfloor\le e_i\le0,\qquad
             10e_{i-1}=e_i+y_i-d_i-h^2s_i.
$$
The upper bound uses irrationality. In each of 420 disjoint blocks
of 20 digits, first allow only $s_i=0,2$. Work backwards from
every possible terminal carry. For a given choice of $s_i$ the
digit $y_i$ is determined modulo ten. Record the offsets where
**every** path forces $s_i=2$. An empty path set forces every
offset vacuously. Two empty blocks for the same phase rule it out,
since at most one block can contain the exception $s_i=1$.

Otherwise seek $2p+1$ blocks, each with a single offset forced
at a strict majority of the $p$ phases. Select one such offset
in each block. Across phases the total number of forced offsets
is at least $(2p+1)(p+1)/2$. Lose at most one of them per phase
because of the possible exceptional block. Thus the average
number of events $s_{n,i}=2$ on the selected offsets among the
first $J$ markers is at least
$$
             (2p+1)(p+1)/(2p)-1-o(1)>(2p+1)/2
$$
for large $J$. This contradicts the half bound at each offset from
the six-digit argument. In detail, at a fixed offset $i$, any
earlier marker $b$ used in a representation $a+b=n+i$, $a,b<n$,
determines $n,a$ by $n-a=b-i>0$ and distinct differences. Each
off-diagonal event consumes two different earlier markers.

The companion script checks both signs, all eligible phase lists
and all six-element alphabets. Of 7980 cases, 4064 stop by two
empty blocks, 3908 by forced majority, and eight remain. These
all have $|h|=3$, one phase and $Y=\{0,1,4,5,8,9\}$.

## Equality in the charging bound

In all eight cases $168$ occurs among the first 8400 digits of
$2h\pi+\theta$, say starting at position $k$. Now allow the
exceptional count too. The carries are in $\{-2,-1,0\}$. If
$s_{k+2}\le1$, the digit 8 gives $e_{k+1}\in\{-1,0\}$.
At 6 the count $s_{k+1}=0$ is impossible since neither 6 nor
7 belongs to $Y$. For $s_{k+1}=2$ we have $e_k=-2$, so at 1
the candidate digit is $3-s_k$, forcing $s_k=2$. For
$s_{k+1}=1$ we have $e_k=-1$. The candidate digit is $2-s_k$,
again forcing $s_k=2$ because 2 is absent and a second count 1
is impossible.
Hence every sufficiently late marker has an off-diagonal event
at offset $k$ or $k+2$.

Assign each marker two slots, one for each offset. At every late
marker $n$ select one of these events and use the corresponding
slot at each of its two earlier summands. No slot is used twice
by the distinct-difference argument above. Each new marker adds
two slots and consumes two, so the number of unused slots among
the markers through any cutoff is bounded. But every marker in
$(X,1.9X]$ for large $X$ must consume a slot still unused at $X$,
since the smaller summand is at most $(1.9X+k+2)/2<X$.
This bounds the marker count in that interval by a constant.
It contradicts the [proportional-interval property](20261229-reciprocal-markers.md#on-which-scales-must-the-reciprocal-contribute)
for $\pi$, by subdividing the interval into any fixed number
of disjoint proportional subintervals.

## Allowing repeated differences

This extension uses
the notation and marker expansion of [the Sidon square argument](20261229-sidon-square.md#looking-from-a-marker).
Assume the decimal expansion of $\pi$ has exactly three recurrent
adjacent pairs. After a fixed prefix, let $A$ be the positions of
the isolated digit. Put
$$
       r^*(t)=\#\{(a,b)\in A^2:a<b,\ a+b=t\}.
$$
Suppose $r^*(t)\le M$ for all sufficiently large $t$. The following
bounds allow a further representation $t=2a$.

| $M$ | Additional hypothesis | Recurrent digits of $\pi^2$ |
|---|---|---|
| 1 | None | At least 6 |
| 2 | Consecutive marker gaps tend to infinity | At least 4 |
| 3 | Consecutive marker gaps tend to infinity | At least 3 |

For $M=1$ the nine-digit result for loop digits $1,2,4,5,7,8$
also holds. These are conditional statements about the square.

### Repeated differences

For $M=1$ discard enough initial markers that the remaining set is
weak Sidon, meaning sums of two distinct members are unique. We
use the observation of [Balogh, Füredi and Roy, §5.1, pp. 8–9](https://arxiv.org/pdf/2103.15850#page=8).
Two different pairs at distance $d>0$ must share an endpoint.
Otherwise $x,x+d,y,y+d$ would give equal sums
$x+(y+d)=(x+d)+y$ of distinct summands. Thus a repeated distance
gives a three-term progression. No third pair at distance $d$
can meet both adjacent pairs. Each midpoint supports at most
one such progression, by uniqueness of the sum of its endpoints.
Hence every distance occurs at most twice and among markers through
$N$ at most $a(N)=|A\cap[1,N]|$ distances repeat.

This proves divergence of consecutive gaps. It also proves
$\liminf a(X)/\sqrt X=0$ by the interval count in
[Nine digits for six backgrounds](20261229-sidon-square.md#nine-digits-for-six-backgrounds).
In that proof one uses $a(X)\le3\sqrt X$ for large $X$ by counting
pairs, chooses $3/\sqrt g<c/2$, and bounds the total number of
counted pairs by $2H$. Each selected interval still contributes
at least $c^2H/16-3\sqrt X/2\ge c^2H/32$ for small enough $\rho$.
The [square pattern estimate](20261229-square-patterns.md) applies.

### Allowing an extra diagonal

In the marker limit (2) of the Sidon square argument, the ordered
counts $s_k$ are even in $[0,2M]$ except possibly once, when an
odd value up to $2M+1$ is allowed. Indeed two diagonals at fixed
distinct offsets would give a bounded gap near half the marker
position. The bound $2M+1$ still gives convergence of the tails.

To test both signs of $h$ with positive $h$ after multiplying
by 81, reflect $y\mapsto 9-y$ and $s\mapsto 2M-s$ as before.
This can send $2M+1$ to $-1$. Accordingly allow one odd count in
$[-1,2M+1]$ and initialize the integer carries in
$$
         [9(\min Y-(2M+1)h^2),\,9(\max Y+h^2)).
$$
The upper endpoint is excluded by irrationality. The backward
digit rule is unchanged. For $(M,|Y|)=(3,2),(2,3),(1,4),(1,5)$
the maximum steps until empty are respectively $69,116,67,920$,
with the same 405, 1080, 1890 and 2236 cases and terminal indices
as before. The last test omits exactly the exceptional alphabets
at $|h|=5$.

The local consequence for two, three or four recurrent digits also
holds with the required four, three or two representations all
using **distinct summands**. Assume divergent gaps. Otherwise, along
a sequence of markers $n$, the first offset violating the respective
off-diagonal bound exceeds $\log_{10}a(n)$ by a quantity tending
to infinity. The tail starting there tends to zero since the ordered
counts are at most $a(n)$. This gives the same limiting test.

### Charging the five-digit exception

Take $M=1$ and return to the original sign of $h$. In the seven-place
test for the remaining five-digit alphabets, $z_k=s_k/2$ can now be
$3/2$ once. Even then $-7.5\le D_i=y_i-5z_{i+1}\le9$, so the tail
floor still lies in $\{-1,0\}$. An earlier half-integral term
becomes integral after multiplication by ten. Thus the same masks
apply on every block avoiding the one odd count.

For each fixed sign, alphabet and $j\bmod9$, choose **four**
occurrences of each of the nine distinct rotations of a mask of
weight at least five. The minimum available repetition count across
the 576 tests is five. The selected 36 disjoint blocks give 36
fixed offsets $K$. Every phase forces at least 20 events before
discarding the possible exceptional block. By subsequence extraction
every sufficiently late marker $n$ therefore has at least 19 offsets
$k\in K$ with $s_{n,k}=2$.

Each event charges both distinct earlier summands. For a fixed $k$
and a charged marker $b$, its other summand $a$ satisfies
$n-a=b-k=d>0$. Thus the first charge for each $(k,b)$ costs
at most $36a(N)$ in total through $N$. An extra charge requires a
repeated distance $d$ and there is at most one extra for that
$(k,b)$. For all sufficiently large $d$ there is at most one
$k\in K$ with $d+k\in A$, since the marker gaps eventually exceed
the diameter of $K$. The remaining bounded distances contribute
only $O(1)$ charges. The progression count therefore bounds the
extra charges by $a(N)+O(1)$. This contradicts
$$
                   38a(N)-O(1)\le37a(N)+O(1).
$$

## Reproduction

Run `python workflows/experiments/pi_marker_alphabets.py` from the repository root with
assertions enabled. It reuses the certified Machin enclosure in
`workflows/experiments/pi_sidon_square.py`. For each carry, the
intersection of bit masks of all paths leading to it gives exactly
the forced offsets so far. Extending by a common step adds that
step's bit before intersecting at the new carry.
