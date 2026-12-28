# A mixed modulus with a constant-precision four-pair test

**Label** — `proof sketch`. Write $Tz=\{10z\}$, $X_i=\{10^ix\}$ and
$P=8\cdot10^L+1$. If $x$ is irrational and at most three decimal pairs
recur, then for all sufficiently late starts $i,j$, **uniformly** in $L\ge1$,
$$
       \|P(X_i-X_j)\|_{\mathbb R/\mathbb Z}\ \ge\ |X_i-X_j|/445. \tag{1}
$$
A single strict violation arbitrarily late forces four recurrent pairs.
At $|X_i-X_j|\ge1/10$ even a fixed error below $1/4450$ suffices.
There is no numerator restriction. For $L=1$ the modulus is $3^4$.
For each $A\ge2$ put $Q=3^A$. We may take $L\asymp Q$ with $v_3(P)=A$,
since 10 has order $3^{A-1}$ modulo $3^{A+1}$ by lifting the exponent,
so its powers include $8^{-1}(3^A-1)$ modulo $3^{A+1}$. Add one period
if needed. The cost is a unit cofactor $P/Q$ of exponential size in $Q$.

Indeed the recurrent pair graph is strongly connected and cannot be
a cycle, so it has two crossings and one loop. Late tails have the form
$a/9+(d-a)Z$ with $Z$ in the set $K$ of binary decimals without 11.
Advancing $L$ places replaces $Z$ by $T^LZ$.
Equal tails give (1) immediately. Otherwise write $h=|d-a|$, $Y=Z-Z'\ne0$ and $U=T^LZ-T^LZ'$. It suffices to
bound $\|h(Y+8U)\|/(h|Y|)$ from below. We can assume the first signed
digit of $Y$ is 1. In fact if the first difference occurs at place $j$,
remove $j-1$ equal digits from both rows, swapping them if necessary.
The denominator scales by $10^{j-1}$ while the numerator grows by at
most this factor.

Here is a finite rational check of the sharp constant. For either
difference the signed digits are $0,\pm1$, with neither nonzero sign
repeated consecutively. Conversely every such string is realized by
its positive and negative supports. If the first three signed digits
represent the integer $p$ in radix ten and end with sign $e$, the
value times 99000 belongs to the interval
$$
       [99p-10+9[e=-1],\ 99p+10-9[e=1]].
$$
Both endpoints occur since $\max K=10/99$. The rectangle check in the linked script gives
the minimum for independent $Y,U$ with first signed digit of $Y$ equal
to 1, for each $h=1,\ldots,9$. No rectangle crosses an integer level,
so a linear fractional minimum is at a corner.

Run the [integer checks](../../../../workflows/experiments/pi_mixed_modulus.py)
from the repository root with Python 3.10 or later. The first nine
output lines are the rectangle minima.


The minima are $9/89$ five times, then $12/445$, $657/31535$,
$117/10000$, $1/445$. The last is attained for $99000(Y,U)=(8900,9890)$.
As $L\to\infty$ the independent rows for $U$ can follow arbitrarily
long prefixes of those for $Y$, separated by zeros up to place $L$.
One irrational on digits 0 and 9 containing all finite legal words
infinitely often realizes arbitrarily close approximations to these
two rows at arbitrarily late starts. This proves sharpness.

## A larger tolerance on a sublattice

One also has $|(10^L+8)(X_i-X_j)/9-280b|\ge|X_i-X_j|/10$
for every integer $b$. Indeed
$$
                  \|8Y+U\|_{\mathbb R/\mathbb Z}\ge0.9|Y|.     \tag{2}
$$
If $j$ is the first differing place then
$89/99\le10^j|Y|\le100/99$, since $\max K=10/99$ and a 1
forces the next digit to be zero. For $j=1$ and $Y>0$ the sum is in
$[612/990,900/990]$, proving (2) by symmetry. For $j\ge2$ its
absolute value is below $1/2$. Either $|U/Y|\le100/89$ or
$|U/Y|\ge8.9$, by comparing first differing places. This proves (2).
Since $2520$ is divisible by $|d-a|$ and $10^LY\equiv U\bmod1$,
the stated bound follows.

The factor $1/10$ is sharp even for $3\nmid b$. Choose two rows of
$K$ starting like $0.010101\ldots$ and zero through $\lfloor L/3\rfloor$
places. After place $L$ continue them like $0.010101\ldots$ and $0.1$,
respectively, so $Y\to10/990$ and $U=-89/990$. Fill the gap by zeros
except for at most 188 isolated ones in the first row, at exponents of
10 divisible by six in its length-$L$ integer prefix, leaving zeros
at both ends of the gap. These can make the integer prefix difference
$2520\bmod7560$, since $7560=40\cdot189$ and $10^6\equiv1\bmod189$.
Thus $10^LY=2520b+U$ with $b\equiv1\bmod3$ and the ratio
tends to $1/10$. A single irrational containing all finite legal words
infinitely often realizes arbitrarily close approximations to both rows
at arbitrarily late starts.

## What is available for $\pi$

**Label** — `proof sketch`. Take $N=2^k$, $Q\to\infty$ with $Q=o(N)$.
The spacing argument of [simultaneous signed lifts](20261228-signed-multiplicity.md)
gives many collisions for this very $P$ on $[N,8N)$, or conditionally
on the one-term Darling estimate in any fixed positive proportion of
$[N,2N)$. Put $D=\lfloor\log\log Q\rfloor$, $F=3^{\lfloor\sqrt A\rfloor}$,
$C=2D$, $g=\lceil\log_{10}Q\rceil$, $M=\lfloor Q/(12FCg)\rfloor$,
$\ell=\lceil\log_{10}(C+1)\rceil$ and $w=\lfloor\log_{10}M/\ell\rfloor$.
There is an $n$ with room for $g$ shifts such that
$$
             \min_{1\le u\le M}\|uF(P/Q)X_n\|\ge1/(11M).
$$
Indeed $\log(FMP/Q)=O(Q)=o(N)$ so the proof there applies unchanged.
Group the $w$ starts $n+j\ell$, $0\le j<w$, by $G=\lfloor w/\log w\rfloor$
equal bins of $\{PX_i\}$. Join successive starts within each bin.
These paths give $r\ge w-G$ independent differences with
$$
 |P(X_i-X_j)-b_{ij}|<1/G,\qquad
 Q\nmid F h^\top b\quad(0<\|h\|_\infty\le D,\ h\in\mathbb Z^r).
$$
Indeed a nonzero combination gives incidence coefficients $c_j$ of
height at most $C$, not all zero, and $1\le|\sum c_j10^{j\ell}|\le M$.
The combined error is below $wD/G<Cg$ eventually. Divisibility would
contradict spacing since $FCg/Q<1/(11M)$. Thus $r\sim\log Q/\log D$.
The missing signed input is that **one** occupied bin has original
phase diameter at least $445/G$ along a subsequence. Under three
recurrent pairs all these diameters collapse by (1).

**Label** — `experiment`. An independent test takes $i=N$, $N<j<2N$,
$A=3+\lfloor(k-13)/2\rfloor$ and the least positive solution of
$8\cdot10^L+1\equiv3^A\pmod{3^{A+1}}$. On the tracked decimal file, for
$k=13,\ldots,21$ the first certified offsets $j-i$ giving $3\nmid b$,
$|X_i-X_j|\ge1/10$ and a strict violation of (1) were
$$
            699,\ 4411,\ 65,\ 350,\ 2442,\ 357,\ 469,\ 1906,\ 780.
$$
Here $L=7,7,1,1,64,64,91,91,658$. With $c=10^{L+30}$ and $d$ the
difference of the two integer prefixes of that length, take the nearest
integer $b$ to $Pd/c$ and require $10(|d|-1)\ge c$ and
$445(|Pd-bc|+P)<|d|-1$. Every irrational binary decimal without 11
fails this test at every level by (1).

The script independently uses the length-$L$ prefix modulo three
and 24 fractional digits both before and after the shift. The total
numbers of qualifying offsets are
$$
          11,\ 14,\ 29,\ 38,\ 97,\ 272,\ 480,\ 1137,\ 2190 .
$$
For the sublattice test take $k=15,\ldots,21$,
$A=2+\lfloor(k-15)/2\rfloor$ and the least positive even $L$
with $10^L\equiv-8+3^{A+2}\pmod{3^{A+3}}$.
Keep the same separation and $3\nmid b$ conditions. The first
offsets violating the sublattice bound are
$$
           11208,\ 69,\ 16731,\ 9370,\ 8646,\ 5144,\ 219
$$
and the totals are $4,8,13,41,69,174,380$. Both sets of counts
use integer enclosures with a check for ambiguous comparisons.
Neither sweep proves a violation arbitrarily late for $\pi$.

## A pure-power obstruction at the direct shadow length

**Label** — `proof sketch`. For $Q,D,F$ above there are
$r\sim\log Q/\log D$ primitive labels $a_i$ with $a_i/Q\to1/10$
uniformly and $Q\nmid Fh^\top a$ for every nonzero integral $h$ of
height $\le D$. Yet for every $J\sim\log_{10}Q$ the empirical laws
of $10^ja_i/Q\bmod1$, $0\le j<J$, tend uniformly in $i$ to a point
mass at zero on the circle.

Take $\ell=\lceil\log_{10}(4D+1)\rceil$, $s=\lceil\log_{10}(100F)\rceil$
and $r$ maximal with $s+r\ell\le\log_{10}Q-4\lceil\log_{10} A\rceil$.
Round $Q(1/10+10^{-s-i\ell})$, $1\le i\le r$, to the nearest
$280\bmod840$. The weighted tail $\sum h_i10^{-s-i\ell}$ has
absolute value between $10^{-s-r\ell}$ and $10^{-s}/4$ by radix
uniqueness. The rounding error $\le420rD/Q$ before multiplication by
$F$ is negligible relative to the lower bound. The main term
$F\sum h_i/10$ is integral or at least $1/10$ from an integer, proving
nondivisibility. Through $\log_{10}Q-2\log_{10}A$ shifts, rounding moves
the phases by $o(1)$ and each unrounded decimal has just two ones.
At most a bounded number of these shifts per row lie outside any fixed
neighborhood of zero. This controls rational orbit geometry alone.
It does not realize the labels at starts of $\pi$.
