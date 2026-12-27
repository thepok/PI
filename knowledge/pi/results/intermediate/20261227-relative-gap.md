# Relative errors for one pair at many ternary scales

**Label** — `proof sketch`. Write $x_i=\{10^i x\}$ and let $K$ be
the set of accumulation points on the circle. Fix $\eta>0$. For
integers $a>\eta$ set $M_a=\lceil\sqrt{a3^a/\eta}\rceil$. Count a hit
at $a$ if two different starts $M_a\le i,j<2M_a$ satisfy
$$
                  |3^a\|x_i-x_j\|-1|<\eta/a.                \tag{1}
$$
This uses only the numerator one. The additive accuracy is comparable
to $1/M_a^2$, even though only $O(\log a)$ places beyond the size
of the gap itself are being checked. There is no need to follow the
rational orbit for a long time.

Let $\alpha=\log_{10}3$ and take $Q\to\infty$ through denominators
with $|\alpha-p/Q|<Q^{-2}$, $(p,Q)=1$. These exist by irrationality
and Dirichlet approximation. Let $S_Q$ count the hit exponents in
$[Q,2Q)$, and put
$$
          \sigma=\limsup_Q \frac{\log(1+S_Q)}{\log Q}.
$$

* If $\sigma=1$ then $K-K$ is the whole circle. In particular at
  least four digits recur and the base-ten recurrent word entropy is
  at least $1/2$. Every smaller threshold on $\sigma$ is insufficient
  for the circle conclusion at any fixed $\eta>0$.
* If only two digits recur then $\sigma\le\log_{10}3$. If only
  three recur then $\sigma\le\log_{10}7$. Both exponents are
  attainable at $\eta=8$.
* Positive upper density of the hit exponents suffices for the
  circle conclusion even with arbitrary relative errors tending to
  zero, and no choice of convergent scales. The sufficiency and upper bounds hold for any windows in which
  both starts tend to infinity.

**Label** — `conjecture`. For $x=\pi$ and $\eta=1$, the hit exponents
have positive upper density. No estimate supplying this for $\pi$
is proved here.

## The rescaling argument

Put $u=\lfloor a\alpha\rfloor$ and $y_a=10^{-\{a\alpha\}}$.
After ordering the two starts suitably and advancing both by $u$,
(1) places their circle difference within $\eta/a$ of $y_a$.
The phases $\{a\alpha\}$ for $Q\le a<2Q$ are within $1/Q$ of
a translated uniform grid, using $a=Q+j$ and replacing $j\alpha$
by $jp/Q$. Hence each interval of length $O(1/Q)$ contains only
$O(1)$ of the $y_a$, since the map on $[0,1]$ is bi-Lipschitz.

If $K-K$ misses an open interval, some closed decimal cell of
length $10^{-m}$ inside it is missed by **all** differences of
sufficiently late tails, by compactness. This holds after any common
advance. At length $v=\lfloor\log_{10} Q\rfloor$ their possible
prefixes therefore number
$$
             O_m((10^m-1)^{v/m}),
$$
by testing disjoint blocks. Each corresponding cell enlarged by
$\eta/Q$ accounts for $O_\eta(1)$ hits, giving $\sigma<1$.
For general relative errors tending to zero, fix the prefix length
first. Irrational rotation is uniformly distributed, so the upper
density of hits is at most an absolute constant times the total
prefix length in the circle, tending to zero as that length in digits
increases. The same proof works for upper Banach density by uniformity
in the rotation's initial point.

On a tail alphabet $A$, difference prefixes number at most
$2|A-A|^v$, allowing the borrow. This gives the two digit-count bounds.
If $K-K$ fills the circle then every length-$v$ cell is met in its
interior by arbitrarily late differences. Thus $10^v\le2P(v)^2$,
where $P(v)$ counts recurrent words, proving the entropy bound. The [sharp lower limit](20261227-difference-rigidity.md)
and [finite pair enumeration](20261227-fifteen-pairs.md) apply as well.

## Why the time scale is critical for a random decimal

For independent uniform decimal digits, almost surely (1) holds at a
positive lower density of exponents. If instead $M_a$ is replaced by
$\lceil a^\gamma 3^{a/2}\rceil$ for fixed $\gamma<1/2$, almost surely
$\sigma\le\max(0,2\gamma)<1$. Indeed each individual pair difference
is uniform modulo one by the nonzero integer multiplier. A union bound
gives expected count $O_\eta(Q^{2\gamma})$ on any dyadic band
$[Q,2Q)$. Markov with any positive exponent slack and summation over
dyadic scales prove the assertion, covering any other band by two
dyadic bands.

For the lower bound choose $H=10^L$ with $4a3^a/\eta\le H<40a3^a/\eta$.
Take $i$ in the first quarter of the allowed window and $j$ in the
third, so the two digit regions are independent for large $a$. Count
pairs whose length-$L$ integers differ modulo $H$ by the nearest
integer to $H/3^a$. These imply (1), and the expected count is
$\asymp M_a^2/H\asymp1$. The second moment is bounded. For two
pairs, put $d=\max(|i-i'|,|j-j'|)$. Condition on all digits on the
side with smaller displacement. This prescribes two length-$L$ words
on the other side, with probability at most $H^{-1}10^{-\min(d,L)}$.
For each first pair there are $O(1+d)$ possibilities at a given
$d<L$, contributing a bounded total after summation. The rest cost
at most $M_a^4/H^2$. Thus the probability of a hit is bounded below
by Cauchy. The sufficient events at even exponents use disjoint
digit regions eventually since $M_{a+2}/M_a\to3$. The variance of
their count through $n$ is $O(n)$, so Chebyshev and summation on
dyadic $n$ give positive lower density almost surely.

## Sharp controls at relative error $8/a$

Use either of the following random streams, with independent choices.
All support **upper** bounds concern every stream of that type.

1. Choose uniform digits from $A=\{0,1\}$ or $A=\{0,1,3\}$.
   Put $d=\log_{10}|A|$, $e=\log_{10}|A-A|$. The signed digits
   $A-A$ are all integers from $-1$ to 1 or from $-3$ to 3.
2. Take $B=b^2$ for a large fixed integer $b$. At zero-based positions
   congruent modulo $B$ to
   $F=\{0,1,\ldots,b-1\}\cup\{0,b,\ldots,(b-1)b\}$ use zero.
   Elsewhere use uniform decimal digits. Put $e=d=(1-1/b)^2$.
   Every residue is in $F-F$ since the differences $jb-r$ with
   $0\le j,r<b$ cover all residues. In every $B$ consecutive positions
   of two shifted streams there is a position where both are zero.
   The difference digit there is 0 or 9 according to the incoming
   borrow. Thus $K-K$ misses the interior of the cell for $5^B$
   (the digit 5 repeated $B$ times).

We show $S_Q\gg Q^e$ almost surely. Set $v=\lfloor\log_{10}Q\rfloor$.
Choose all $v$-digit differences $y$ beginning with signed digits 11,
followed in case 1 by arbitrary signed digits in $A-A$. In case 2
take all ordinary words beginning 11 permitted by the zero mask
at one fixed phase with the first two positions free. Use the zero
word for the subtrahend in this case. There are $\gg Q^e$ such numbers
in $[.106,.12]$, spaced at least $10^{-v}\ge1/Q$ by uniqueness.
Each has some $Q\le a<2Q$ with
$$
                 |\{a\alpha\}+\log_{10}y|\le 3/(2Q)
$$
by the grid comparison, away from wrap. Hence $|y/y_a-1|<3.6/Q$
for large $Q$. In particular $|y-y_a|<.45/Q$, so the selected
exponents are distinct.

For each selected $a$ use two batches of $n\asymp 3^{a/2}/\sqrt a$
disjoint samples, all at the same phase in case 2, chosen so the
phase after $u$ positions is the specified one. Each sample has
$u$ initial digits and a suffix of length $v'=\lceil\log_{10}(100Q)\rceil$.
The batches fit by taking a sufficiently small constant in $n$.
Ask for equal initial words in a cross-batch pair and for the two
specified suffixes representing $y$, padded on the right by zeros.
The actual difference multiplied by $10^u$ is within $10^{-v'}$
of $y$. This gives (1) since $y_a\ge.1$ and
$3.6/Q+.1/Q<8/a$.

Let $R=10^{du+O(1)}$, $T=10^{dv'+O(1)}$ be the counts of possible
initial words and suffixes. The expected number of qualifying pairs
is $n^2/(RT^2)$. Two distinct pairs sharing one sample have joint
probability $1/(R^2 T^3)$, while disjoint pairs are independent.
The relative variance is
$$
                   O(RT^2/n^2+T/n),
$$
exponentially small in $a$ since $d<1$. Summing even over all $Q$
and all selected exponents proves the lower bound. Case 1 attains
the two menu bounds, and case 2 approaches exponent one while keeping
a genuine hole. Each law is Ahlfors regular by the aligned grid
argument. After adding integer part three, almost every such control
also satisfies the [all-base approximation estimate](20261227-common-multiplier.md#an-all-base-control-with-no-exceptional-exponents)
and [repeated-coefficient bounds](20261227-shifted-blocks.md#a-three-pair-control-for-the-full-repeated-coefficient-estimate).
They cannot supply (1) at positive density.

Case 2 also works at every fixed $\eta>0$. Use $v=\lfloor\log_{10}Q\rfloor-1$
and $v'=\lceil\log_{10}(100Q/\eta)\rceil+1$, increasing $v'$ to at least
$v$ if necessary. Choose $b$ sufficiently large depending on $\eta$.
One can choose a phase with the first two positions and the $v'-v$
positions following the first $v$ all free. This follows by a union
bound since each forbidden fraction is $|F|/B$ and $v'-v=O_\eta(1)$.
Choose each permitted $v$-digit prefix starting 11. Its interval has
length at least $10/Q$, so the grid comparison at its midpoint gives
a distinct $y_a$ inside it. Instead of padding by zeros use the actual
next $v'-v$ digits of $y_a$. The difference multiplied by $10^u$
is now within $2\cdot10^{-v'}$ of $y_a$, giving (1). The variance
argument is unchanged.

## Comparison with a deeper return

Requiring hits throughout (1) at large $a$ can hold without even one
eventual deep pair of the following kind. At $N=2^k$, let $q$ be a
power of three comparable to $k$. Ask for a pair in $[N,2N)$ with
difference within $10^{-\sqrt k}$ of $p/q$ modulo one with $3\nmid p$.
For the separation put a prefix of $3^{-a}$ of length
$\lceil\log_{10}(100a3^a)\rceil$ at $M_a$ for each large $a$,
and use zeros elsewhere. Here $\eta=1$. The next nonzero block is
exponentially far away in $a$, so comparison with a tail of zeros
at $\lfloor1.2M_a\rfloor$ gives (1). Yet any length-$\sqrt k$
segment beginning in $[N,2N)$ has nonzero digits confined to at
most one block of $O(\log k)$ places, by geometric spacing and
the leading zeros of each inserted fraction. For two starts, some
common advance below $\sqrt k/2$ gives $\lceil3\log_{10}k\rceil$
simultaneous zeros. This contradicts the proposed deep approximation
since the advanced rational has distance at least $1/q$ from an integer.

Conversely, placing only $\lceil2\sqrt k\rceil$ digits of $1/q$
at $\lfloor1.5N\rfloor$ for $k$ restricted to powers of two
amid zeros gives deep pairs at these scales. Hits of (1) require
one of the two first $O(a)$-digit blocks to meet an insertion.
Only $O(1)$ inserted blocks can meet all such windows combined
for $Q\le a<2Q$, since $\log N$ doubles at each insertion. Each
meets windows at $O(1)$ exponents, so $\sigma=0$.

## Finite calibration

**Label** — `experiment`. Run `python workflows/experiments/pi_relative_gap.py` with the tracked
`workflows/experiments/data/pi_digits_4700000.txt` as its argument. It sorts 22-place prefixes,
allowing one unit of uncertainty in each difference. At $\eta=1$
the tracked digits of $\pi$ pass 18 of 21 levels $a=3,\ldots,23$,
missing 7, 8 and 16. The decimal Thue–Morse bit stream indexed
from zero passes only 4 and 19. At $\eta=8$ the counts on
$a=9,\ldots,25$ are 15 and 12 respectively. The second sample
shows how easily a finite test can pass on a control.
