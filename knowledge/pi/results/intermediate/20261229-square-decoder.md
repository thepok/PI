# Reading the next digits of π and π² from a squared prefix

**Label** — `proof sketch` with exact finite checks. Assume both $\pi$
and $\pi^2$ have just three recurrent adjacent decimal pairs. In each
stream there are then two eventual digits, a background and a marker
which never follows itself, by the
[recurrent graph argument](20261229-reciprocal-markers.md).
The two alphabets and the two choices of marker can differ. Number
fractional digits from one.

Put $P_n=\lfloor10^n\pi\rfloor$ and $R_n=\{10^{-n}P_n^2\}$.
For all sufficiently large $n$, **the first twelve digits of $R_n$
determine the next digit of both streams**, given their eventual
alphabets and markers. These are twelve digits in the middle of
the integer square $P_n^2$, at places $10^{n-1}$ down to $10^{n-12}$.
The rule needs no prefix of $\pi^2$ and no further digits of $\pi$.

We also obtain a count of sums of marker positions in $\pi$.
Let $G_N$ be the longest consecutive run without a marker in
$[N,2N]$. Under the arithmetic input below, $G_N=o(N)$ and at least
$$
                    \gg \frac{N}{G_N+\sqrt N}                     \tag{1}
$$
distinct integers in $[N,4N]$ have **three or more unordered
representations** as sums of two markers, both positions exceeding
$\sqrt N/16$. Repeated summands are allowed. There is no assumption
of distinct differences, bounded multiplicities or diverging gaps.
The [earlier marker test](20261229-sidon-square.md) gives a higher
multiplicity when gaps diverge and needs only two recurrent digits
in the square. Here the exclusion of adjacent markers in **both**
streams permits a test without a gap hypothesis on the future.

## Separating all integer translates

For any infinite legal tails let $X,Y\in[0,1]$ be their two decimal
values. Compare two such pairs with the same respective rules, and
put $D=(Y-Y')-2\pi(X-X')$. If the first digits differ in either
coordinate then
$$
                          \|D\|>10^{-11},                        \tag{2}
$$
where $\|\cdot\|$ denotes distance to the nearest integer. The
integer translates matter because the application uses only a
fractional part.

Let $g,h\in\{1,\ldots,9\}$ be the positive digit gaps. Write
$X-X'=g\sum_{i\ge1}a_i10^{-i}$ and $Y-Y'=h\sum_{i\ge1}b_i10^{-i}$,
where $a_i,b_i\in\{-1,0,1\}$. Two successive differences in one
coordinate cannot have the same nonzero sign, as that would require
adjacent markers in one of the tails. Also $(a_1,b_1)\ne(0,0)$.

Use $M=10^{240}$ and $C=\lfloor M\pi\rfloor$. If (2) fails,
interchanging the two pairs if needed, some $0\le j\le8$ is within
$10^{-11}$ of $-D$. Start at $r_0=jM$ and form
$$
             r_i=10r_{i-1}-2gC a_i+hM b_i .
$$
For $1\le i\le8$,
$$
 |r_i|\le(2gC+hM)/9+10^i(M10^{-11}+2g/9)
                       <(2gC+hM)/8 .
$$
The first term bounds the remaining signed digits. The finite
check below empties all paths even using this last, wider bound.

Put $X_n=\{10^n\pi\}$ and $Y_n=\{10^n\pi^2\}$. Squaring gives
$$
                 R_n\equiv Y_n-2\pi X_n+10^{-n}X_n^2\pmod1.       \tag{3}
$$
An explicit decoding rule is to try legal length-15 words on each
side. Use their values in $Y-2(C/M)X$ with the remaining digits
set to zero. Retain the pairs within circle distance $2\cdot10^{-12}$
of the observed twelve-place cell. For $n\ge12$ the true pair
survives by (3), since truncation costs at most $8\cdot10^{-15}$.
If two survivors differed in a first digit, extending each by
background digits gives two legal tails violating (2). Indeed the
two projected values differ by at most $5\cdot10^{-12}+4/M$ modulo
one, including the cell width.

Even when **both streams merely have two eventual digits**, allowing
all adjacencies, 37 middle digits determine the next digit of $\pi$
alone. In the check require $a_1\ne0$, remove the adjacency tests,
and keep all other parameters except that the maximum depth is now
33 and the threshold in (2) is $10^{-36}$. The same error estimate
applies and all 729 cases empty. Use length-40 trial words and
radius $2\cdot10^{-37}$ at $n\ge37$. Restricting the first difference
to the original stream avoids the ambiguity of comparing the two
constant tails of zeros and nines in the square modulo one.

## Counts and return distances of the middle digits

If two joint tails at late starts $n,m$ agree for exactly $w$ digits
and $w+12\le\min(n,m)$, then
$$
            10^{-w-12}<\|R_n-R_m\|\le8\cdot10^{-w}.              \tag{4}
$$
The difference before the final term of (3) is $10^{-w}D$ for
the remaining tails. Use $\|10^{-w}D\|\ge10^{-w}\|D\|$ and (2),
then subtract at most $2\cdot10^{-w-12}$. The upper bound follows
from $1+2\pi<7.3$.

With the [two-shift separation input](20261227-shifted-blocks.md#separation),
all distinct $N\le n,m<2N$ have $w=o(N)$ uniformly. Indeed a
shared $\pi$ word of length $\lfloor\epsilon N\rfloor$ is excluded
for every fixed $\epsilon>0$. Thus
$$
              \min_{N\le n<m<2N}\|R_n-R_m\|\ge10^{-o(N)} .
$$
An exponential collision on infinitely many bands would force a
fourth recurrent pair in at least one stream.

For $1\le l\le N-12$, a length-$l+12$ cell of $R_n$ on this
band determines the whole joint length-$l$ word by (4). Under
[joint ranks](20261228-joint-ranks.md#general-statement) at least
$2l+1$ such cells are occupied if $2l\le(1-\epsilon)N$ for fixed
$\epsilon>0$ and all sufficiently large $N$. The joint rows with
an initial one have full column rank. Conversely each joint word
has projection in a circle arc of length at most $8\cdot10^{-l}$
by (3). Thus there are $O(F_{l+2}^2)$ occupied cells, since each
stream allows at most $F_{l+2}$ words by the no-adjacent-markers
rule, with $F_1=F_2=1$.

## A local sum test at a marker

Let $\mathcal A$ be the marker positions of $\pi$ in the eventual
tail and $A(n)=|\mathcal A\cap[1,n]|$. Suppose $n+1$ is a sufficiently
late marker and the preceding $L$ digits are all background, where
$2L\le n$ and $L$ is at least the fixed cutoff defining the two
eventual tails.
Then for some
$$
             1\le i\le K=221+\lceil\log_{10}(A(n)+1)\rceil       \tag{5}
$$
the integer $n+i$ has at least three unordered representations by
markers in $[L+1,n-L]$. In particular these representations use
neither the new marker nor any later one. The choice of $L$ can
vary with $n$.

Now use **signed** gaps $g,h$ equal to the marker digit minus its
background in the two streams. Write $a,b$ for their backgrounds and
put
$$
 U=\sum_{i\ge1}u_i10^{-i},\qquad V=\sum_{i\ge1}v_i10^{-i}
$$
for the marker indicators after $n$, so $u_1=1$ and neither binary
sequence has adjacent ones. Then $Y_n=b/9+hV$. Remove the future
markers of $\pi$ to get
$$
 \pi-g10^{-n}U
   = t+g\sum_{j\in\mathcal A\cap[L+1,n-L]}10^{-j},
 \qquad t=10^{-L}(P_L+a/9).
$$
Square and multiply by $10^n$. The constant and linear terms are
in $81^{-1}\mathbb Z$ since $n\ge2L$ and $n-j\ge L$.
Let $s_i$ count **ordered** pairs from the displayed marker set
with sum $n+i$. The preceding identity gives
$$
 \sum_{i\ge1}(2\pi g u_i-hv_i+g^2s_i)10^{-i}
                 =j/81+g^2 10^{-n}U^2                         \tag{6}
$$
for some integer $j$. This uses the same slope as (3).

Suppose (5) fails. For $i\le K$ one has $0\le s_i\le4$.
An odd $s_i$ requires a diagonal marker at $(n+i)/2$, hence
$i\equiv n\bmod2$. At two successive eligible positions $i,i+2$
the counts cannot both be odd since those markers would be adjacent.
These constraints are essential to the finite check.

Set $p=2gC$, $q=-hM$, $c=g^2 M$ and
$$
 r_0=jM,\qquad
 r_i=10 r_{i-1}-81(pu_i+qv_i+cs_i).
$$
For $0\le i\le210$ each state lies between
$$
   9(\min(0,p)+\min(0,q))-M/1000,\qquad
   9(\max(0,p)+\max(0,q)+4c)+M/1000.                           \tag{7}
$$
Indeed cut $s_i$ to zero after $K$ but keep the other two sequences.
The remaining tail after each step, scaled by 81, is bounded by the
two expressions without their margins. By (6), the extra error
divided by $M$ is at most
$$
          81\cdot10^{210}
          (2/M+10^{-n}+9 A(n)10^{-K})<1/1000
$$
for $n\ge230$, since $s_i\le A(n)$ always. Starting with every
multiple of $M$ in (7), the check below eliminates all paths by
step 210. This proves the local test.

## Counting distinct sums

The [two-shift separation input](20261227-shifted-blocks.md#separation)
implies $G_N=o(N)$ since a proportional background run gives equal
overlapping words one step apart. If $[N,2N]$ contains $m>4\sqrt N$
markers, their $m(m+1)/2$ unordered pairs give sums in $[2N,4N]$.
At most $2(2N+1)$ pairs can go to values with multiplicity at most
two, and each other sum has at most $m$ representations. This
gives $\gg\sqrt N$ distinct sums of multiplicity at least three.

Otherwise use $L=\lfloor\sqrt N/16\rfloor$. Gaps of fewer than
$L$ background digits account for at most $(m+1)L$ positions,
and the final gap costs at most $G_N$. Thus $\gg N$ background
positions lie in gaps of length at least $L$ ending just before a
marker $n+1$ of this interval. Associate the entire gap to a sum
$n+i$ from (5). Every associated position lies at most
$G_N+O(\log N)$ places before its sum. All sums are in $[N,4N]$,
with both summands at least $L+1$. Counting the union of the
possible preceding intervals proves (1).

In particular there are $\omega(\log T)$ such distinct sums in
$[\sqrt T,T]$, with both summands exceeding $T^{1/4}/16$, by taking
dyadic $N$ in $[\sqrt T,T/4]$ and noting bounded overlap. The
[exceptional-band estimate](20261228-mask-bases.md#a-rank-budget-for-occurrence-streams)
improves this to $\gg(\log T)^{3/2}/\log\log T$ under its additional
input. Indeed take $h$ a small constant times $\sqrt{\log T}/\log\log T$,
rounded down. On all but $O(h^2\log^2 h)$ bands its conclusion
with word length one, rank parameter one and window length
$\lceil2N/h\rceil$ forces both digits in every such window inside
$[N+1,2N]$ in our one-based indexing. Allowing one more position
at the left gives $G_N=O(N/h)$ on $\gg\log T$ of the bands in range.
Each contributes $\gg h$ sums by (1).

## Reproducible checks

Run `python workflows/experiments/pi_square_decoder.py` with Python 3.10 or later and
assertions enabled. To enclose $\pi$ use
$16\arctan(1/5)-4\arctan(1/239)$ as in the
[reciprocal check](20261229-reciprocal-isolation.md#reproducible-finite-check).
At scale $10^{252}$ each floored term costs less than one unit and
the first omitted term costs at most one. Both endpoints give the
same $C$.

For (2) it suffices to keep the residual and last two signed digits,
one from each stream. The $729$ choices of $(g,h,j)$ give the
following first empty levels.

| Level | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Cases | 514 | 129 | 47 | 24 | 6 | 5 | 3 | 1 |

For (7) keep the residual, last two marker bits and the parity of
the last eligible count, initially zero. Try both parities of $n$
and all $18^2$ signed gap pairs. The maximum first empty level over
the 72 cases at each magnitude is as follows.

| $\lvert g\rvert$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Level | 130 | 151 | 134 | 136 | 82 | 170 | 164 | 210 | 201 |
