# Isolating two-digit expansions of a number and its reciprocal near π

**Label** — `proof sketch`. Put
$$
 C=3141592653589793238462643,\qquad
 I=10^{-24}[C,C+1].
$$
This interval contains $\pi$. Number fractional decimal digits from one
and take terminating zeros at decimal endpoints. Fix $1\le K\le T$,
prescribe the first $K-1$ digits of each of $x$ and $1/x$, and choose
two sets $A,B$ of two decimal digits each. Consider all $x\in I$
whose digits at positions $K,\ldots,T$ lie in $A$ and whose reciprocal
has digits in $B$ there.

**All candidates agree through position $T-24$ in both expansions.**
No spacing or adjacency condition is required. In particular there is
at most one infinite continuation for each choice of the prefixes and
alphabets. The numbers in $I$ for which both expansions eventually
use at most two digits form a countable set. They have probability
zero under every nonatomic law on $I$, including any such law on
sparse decimal expansions. This still permits $\pi$ itself to be an
exception, even if its isolated digits have gaps tending to infinity.

There is a finite test for the forced next digit at $n\ge K$. Extend
the prescribed information through $n+24$ on both sides, retaining any
previously determined digits. For each pair of finite decimal words,
intersect the interval for the first word with $I$ and the reciprocal
of the interval for the second word, respecting endpoint conventions.
Among nonempty intersections at most one digit pair at position $n$
survives. Checking one position at a time leaves at most $4^{24}$
prefix pairs at each level, since only the last 24 positions can
vary. This does not guarantee that any extension survives.

## Comparing first differences

Suppose two candidates $x>x'$ first differ at $n\le T-24$. Let $g,h$
be the positive differences of the two digits in $A,B$ respectively.
Then $X=10^n(x-x')/g$ satisfies
$$
 X=1+\sum_{j=1}^{T-n}a_j10^{-j}+\epsilon_X,\qquad
 a_j\in\{-1,0,1\},\qquad |\epsilon_X|\le10^{n-T}.
$$
In particular $8/9-10^{-24}\le X\le10/9+10^{-24}$. Since
$3<x',x<4$,
$$
      0.05\cdot10^{-n}<1/x'-1/x<1.12\cdot10^{-n}.
$$
Thus the reciprocal digits first differ at some $m\le n+2$.
Set $Y=10^m(1/x'-1/x)/h$. The same expansion holds with digits
$b_j\in\{-1,0,1\}$ through $T-m$ and error at most $10^{-22}$.
If $m<n$, the bound $Y\ge8/9-10^{-22}$ contradicts the preceding
upper bound. Hence $d=m-n\in\{0,1,2\}$.

Write
$$
 p=g10^{48+d},\qquad q=h C^2,\qquad q'=h10^{48}xx'.
$$
The reciprocal identity gives $pX=q'Y$, with
$0\le q'-q\le q(2C+1)/C^2<10^{-24}q$. Starting at $r_0=p-q$, put
$$
                    r_i=10r_{i-1}+pa_i-qb_i .
$$
For $0\le i\le20$, each signed digit expansion truncated after
$i$ terms has error at most $10^{-i}/9+10^{-22}$. Consequently
$$
 |r_i|\le (p+q)(1/9+10^{i-22})+2q10^{i-24}
                     <(p+q)/8 .
$$
Here the last term uses $|Y|<2$. The finite check below rules out all
paths of this length. Thus the original prefixes agree through
$T-24$. For $T>24$ this makes the reciprocal difference at most
$10^{24-T}/9$. A first reciprocal difference at $m\le T-24$ would
give at least $(8/9-10^{-24})10^{-m}$, a contradiction.

## Robustness to exceptional digits

Allow the prescribed two-element sets to vary with the position,
keeping their respective digit differences $g,h$ fixed. The same
proof works if each set is common to all candidates at that
position. One can even prescribe singletons at arbitrary positions,
since these contribute zero to differences. For any one fixed
schedule this still gives uniqueness for every fixed pair of
prefixes. Countability extends to a countable collection of
schedules. There is no such conclusion for unrestricted choices
of a separate schedule for each real.

For $T\ge24$ let $E(x,T)$ be the sum, over $x$ and $1/x$, of the
numbers of positions through $T$ **outside the two most frequent
digits of the respective stream**. Ties give the same count.
The two pairs may be chosen afresh at every $T$. Then for $u\ge0$
the set of $x\in I$ with $E(x,T)\le u$ is covered by at most
$$
                 45^2\sum_{j=0}^{\lfloor u\rfloor}
                          \binom{2T}{j}8^j                       \tag{1}
$$
decimal intervals of length $10^{24-T}$, using zero binomial
coefficients above $2T$. Indeed choose the two pairs, the
exceptional slots in the two streams and the offending digits.
Every exceptional slot becomes a singleton. Take $K=1$ above.
The surviving candidates for each choice share one prefix of
length $T-24$. Thus (1) counts only exception data, with no
exponential factor for the choices between two regular digits.

With $H(v)=-v\log v-(1-v)\log(1-v)$, continuously extended at zero,
for $0\le\eta\le1$ it follows that
$$
 \dim_H\{x\in I:\liminf_{T\to\infty} E(x,T)/T\le\eta\}
       \ \le\ \frac{2H(\eta/2)+\eta\log8}{\log10}.              \tag{2}
$$
For $\eta<1$ apply (1) with $u=\eta'T$, $\eta<\eta'<1$.
Use $\binom{2T}j\le\exp(2T H(j/(2T)))$ from the binomial theorem.
At every exponent above the displayed bound with $\eta'$ in place
of $\eta$, the sum of the corresponding powers of the interval
lengths over all large $T$ converges. The limsup cover gives (2)
on decreasing $\eta'$ to $\eta$. At $\eta=1$ the bound is trivial.
In particular the simultaneous near-two-digit set with lower
error proportion zero has Hausdorff dimension zero.

## A reciprocal test on sparse marker trees

The following version sees a third digit even for some zero-dimensional
families, where (2) alone gives no information. Start with integer part three
and the first 24 decimal places of $\pi$, followed by any fixed continuation through
the start of the construction. At each sufficiently late dyadic band
of fractional positions $[2^j,2^{j+1})$, take
$h_j\asymp\sqrt j/\log j$ consecutive tiles of comparable lengths.
As in the [tree of marker choices](20261227-distinct-differences.md#a-tree-of-marker-choices),
each tile has one marker in its middle third and all its other digits
zero. Give each node two distinct possible marker positions, chosen
with equal conditional probabilities. These positions can depend on
the entire earlier history. Use digit one for the marker.
All branches represent numbers $x\in I$.

Almost surely, on **every sufficiently late band**, the third largest
digit count of $1/x$ is $\gg h_j$. In particular through $T$ it is
$\gg(\log T)^{3/2}/\log\log T$. This conclusion is for random
branches, without identifying $\pi$ as a branch of such a tree.

To prove this fix a pair $B$ of reciprocal digits and group the tiles
in successive disjoint blocks of four, ignoring at most three tiles.
Suppose one block spans positions $K,\ldots,T'$ and fix the entire
history before it. The reciprocal interval of the corresponding
prefix cell has length at most $10^{1-K}/9$, so there are at most
two possible prefixes of $1/x$ through $K-1$. For each of these,
at most one four-bit extension can possibly have all the reciprocal
digits of the block in $B$. Indeed apply isolation through
$T'-24$ with $A=\{0,1\}$. This includes the positions of all four
marker choices for large $j$. Two different extensions would
differ at their first divergent marker choice.

Thus at any node at most two of the sixteen children at block depth
can admit a completion clean for $B$ on this block. For any specified
subset of $q$ blocks the probability they are all clean is at most
$8^{-q}$ by counting paths, whether or not cleanliness depends on
later digits. Among $m=\lfloor h_j/4\rfloor$ blocks the probability
that half or more are clean is at most $2^m8^{-m/2}$. These bounds
are summable over $j$, even after multiplying by 45 for all pairs.
Almost surely each pair therefore misses at least $m/2$ digits in
every sufficiently late band. Outside the most frequent pair one
of the remaining eight digits supplies at least $m/16$ occurrences.
For the prefix bound sum the misses **for each pair** over complete
bands before choosing the most frequent pair of the prefix.

## Reproducible finite check

Run `python workflows/experiments/pi_reciprocal_isolation.py` from the repository root.
The script uses integer and rational arithmetic throughout. For each of the $243$
triples $(g,h,d)$ take the initial set $\{p-q\}$. At each level
$0,\ldots,20$ discard every $r$ with $8|r|>p+q$. To advance one
level take all $10r+pa-qb$ with $a,b\in\{-1,0,1\}$. The first
empty levels exhaust the triples.

| First empty level | 0 | 1 | 2 | 4 | 8 | 9 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Triples | 219 | 7 | 3 | 1 | 1 | 3 | 9 |

For the enclosure of $\pi$, the double-angle formula twice and the
subtraction formula give tangent one for
$4\arctan(1/5)-\arctan(1/239)$. This angle is between zero and
$4/5<\pi/2$, so it equals $\pi/4$. The alternating series with
24 and 25 terms bracket each arctangent. The resulting rational
bounds for $\pi$ both lie strictly inside $I$.
