# The sharp first-harmonic threshold for a fourth decimal pair

**Label** — `proof sketch`. Put $e(u)=\exp(2\pi\mathrm i u)$ and
$$
      S_I(x)=\sum_{n\in I} e(10^n x),\qquad S_N=S_{[0,N)}.
$$
The two columns $1,e(10^n x)$ on a consecutive interval $I$ have
Gram eigenvalues $|I|\pm |S_I|$. Define
$$
 a=\cos(5\pi/11),\qquad A=a e(5/18),\qquad
 c=\frac{\Im A}{|1-A|}=0.13551111549\ldots .
$$
This is the distance from zero to the segment $[1,A]$ in the complex
plane. For an irrational $x$ with at most three recurrent adjacent
decimal pairs,
$$
 |S_I(x)|\ge c|I|-4\quad\text{on every sufficiently late interval},
 \qquad |S_N(x)|-cN\longrightarrow +\infty .                   \tag{1}
$$
The coefficient is sharp. If $x=\pi$ has at most three recurrent pairs,
the [varying-cofactor estimate](20261228-mask-bases.md#exceptional-scales-with-independent-cofactors)
or the [common multiplier input](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
gives the stronger conditional conclusion
$$
 |S_N(\pi)|-cN\gg G(N),\qquad G(N)=(\log N)^{3/2}/\log\log N .   \tag{2}
$$
The order on the right is also sharp along dyadic prefixes even retaining
the varying-cofactor bound in every fixed base. Details below.

**Label** — `conjecture`, calibrated after the finite test. For $x=\pi$
the smaller Gram eigenvalue is at least $19N/20$ for every $N\ge512$.
Even $|S_N(\pi)|\le cN+O(1)$ along a subsequence forces a fourth
recurrent pair. Under the input of (2) one can allow $cN+o(G(N))$.
The missing arithmetic input is an upper bound on one lacunary
exponential sum at the original $\pi$. No signed combination of
several frequencies is needed here. Compare the
[weighted lag-two test](20261227-lag-two.md) and the
[two-frequency test for three digits](20261213-three-recurrent-digits.md#direct-two-frequency-criterion-for-three-recurrent-digits).

## Projection and the extremal gap

The recurrent graph is strongly connected, and a cycle would give
eventual periodicity. With at most three edges this leaves a loop
digit, an isolated digit, and both crossings. Encode the loop by 0
and the other digit by 1. In this late binary stream $11$ is forbidden.
Up to a common rotation and possible conjugation each term is $e(g y_n)$,
where $g$ is the absolute gap of the two decimal digits and $y_n$ is
the decimal fraction formed by the **bits** starting at $n$.
Write $D_I$ for the number of $100$ starts in $I$.

We prove $|S_I|\ge c|I|+D_I/100-4$. In fact for $g\ne5$ the
linear coefficient can be taken to be $.142$ without the $D_I$
term. This suffices since $100$ cannot overlap itself, giving
$D_I\le\lceil |I|/3\rceil$. For $g\le4$ or $g\ge7$ the phases lie in a circular arc
of length at most $\|g/10\|+g/90\le4/9$ turns by the first bit
and the range of the tail. Projection onto the midpoint gives
at least $\cos(4\pi/9)>.173$ per term.

For $g=6$ project toward angle $-\pi/3$. The two alternating
continuations have phases $e(6/99),e(60/99)$, both projecting to
$a>.142$. At $00$ the projection is at least
$\cos(\pi/3+12\pi/990)>.46$. At every other start charge any
loss from $a$ to the next $00$ start. If this is $j\ge1$ steps
ahead, the alternating continuation agrees in the first $j+1$
bits, so the loss is at most $12\pi\,10^{-j-1}/9$.
The sum per $00$ is at most $12\pi/810<.047$, absorbed by the
gain except possibly for the first $00$ beyond $I$.

For $g=5$ let $\theta=\arccos c$ in radians, so projection
toward $\theta$ sends both $1$ and $A$ to $c$.
Partition into $01$ pairs and single leftover zeros, dropping at most
two unmatched boundary digits. Every single zero starts $00$, so
its phase has argument between 0 and $10\pi/990$ and projection at
least $c$. For a pair starting at $n$, put $u=y_n$. Its **average**
projection is
$$
          \cos(45\pi u)\cos(55\pi u-\theta),
                     \qquad .01\le u\le1/99 .
$$
Both factors are positive and decreasing. The endpoint $1/99$ gives
$c$. For $0100$ we have $u\le.010011$, so the projection exceeds
$.146$. For instance the factors exceed $.154$ and $.950$ using
$1.43<\theta<1.44$. All elementary numerical inequalities here
follow from $3.14159265358979<\pi<3.14159265358980$ and the
degree-20 sine and cosine series with the Taylor remainder.
Every $100$ except possibly at the left endpoint accounts for
one such pair. The boundary losses fit within 4.

An irrational tail has infinitely many $100$ starts, since otherwise
it ends in zeros or alternates. This proves (1), allowing for the
fixed initial digits. For (2), every packed $24U$ interval in the
common multiplier note has a $100$ start, since without one it
splits into an initial zero run and an alternating run, contradicting
the exclusion of period one or two on $8U$ digits. Take $X=\sqrt N$.
Alternatively the [short-window bound (1)](20261228-mask-bases.md#a-short-digit-window)
excludes such periodic stretches of length $n\ge i/h$ beginning
at $i$ on every good band $[P,2P)$, by the multiplier 9 or 99.
Among the $\asymp\log N$ bands between $\sqrt N$ and $N$, a
positive proportion are good for $h\asymp\sqrt{\log N}/\log\log N$
with sufficiently small constant. Each packs $\gg h$ intervals of
length $\lceil 6P/h\rceil$, each forcing $100$.

## Rigidity and sharpness

In the gap-five case set $t=2\#_I(01)/|I|$ and
$t_*=(1-\Re A)/|1-A|^2=.95796287659\ldots$. Up to the same rotation
and conjugation we have
$$
 S_I=|I|(1-t+tA)+O(1+D_I).
$$
Indeed, compare every paired digit with its alternating continuation
and every leftover zero with the zero continuation. Errors sum to
$O(1)$ per boundary between the two kinds of stretches by geometric
decay. The number of such boundaries is $O(1+D_I)$ since each exit
from a paired stretch to a singleton gives $100$. Since
$|1-t+tA|^2=c^2+|1-A|^2(t-t_*)^2$, combining this with the projection
bound gives
$$
       |S_I|-c|I|+10\asymp 1+D_I+|I|(t-t_*)^2 .
$$
For the lower bound first control $1+D_I$ by the left side, then
absorb the approximation error. Equality in the limiting threshold
requires gap five, sublinear boundary count and the specified mixture.

Here is a sharp example with arithmetic controls. Use the dyadic
tiles of [distinct differences](20261227-distinct-differences.md#a-tree-of-marker-choices).
On $[2^j,2^{j+1})$ use $h_j$ tiles of length $V_j=2^j/h_j$, where
$h_j$ is the least power of two at least $C\sqrt j/\log j$ for
a fixed large $C$. Begin sufficiently late, with zeros beforehand.
In each tile put $(05)^u$ followed by zeros,
$u=\lfloor t_* V_j/2+1/2\rfloor$. Erase one 5 in the middle third,
choosing its position as below. The resulting irrational has exactly
three recurrent pairs. Each complete tile contributes $O(1)$ error
from $V_j(1-t_*+t_* A)$ by geometric decay. Thus for $N=2^k$
we have $|S_N|-cN\asymp G(N)$, since the total number of tiles
is $\asymp G(N)$ and each also contributes a $100$.

For the varying-cofactor control take the number $x$ with this
fractional expansion and integer part 3. At a tile $[l,l+V)$, for
each integer base $2\le b\le\sqrt V$ consider the centers
$p/(c' b^i)$ with $p$ integral, $c'\ge1$ integral and $i\ge0$
integral, putting
$$
  s=i\log_{10} b+2\log_{10}c',\qquad l-18V\le s\le l-4V.
$$
Group by bins of width $V$ for $i\log_{10} b$ within each base.
Two distinct centers in one bin differ by at least $10^{-l+3V}$:
the common denominator can be taken as
$b^{\max(i_1,i_2)}c'_1 c'_2$, whose decimal logarithm is at most
$(s_1+s_2+V)/2$. All continuations share a cell of length $10^{-l}$.
Hence at most one center per bin can come within $10^{-l-2V}$.
Discard an erasure position if any completion could be that close.
Distinct erasures separate the completions by at least
$(40/9)10^{-l-V}$ at their first differing digit. The exclusions
cost $O(\sqrt V(1+l/V))=o(V)$ candidates. Keep two choices after
each history.

For $q=c'b^i$ with $P\le\log_b q\le4P$, $b\le P^{1/4}$, we have
$P\log_{10} b\le s\le8P\log_{10} b$. Use the tile nine tiles after
the one containing $s$. These ten tiles have nondecreasing lengths
within a factor two for large $P$, since they meet at most two
successive dyadic bands. There are eight full intervening tiles,
giving $4V\le l-s\le10V$. Also $b\le\sqrt V$ and
$V\ll s\log\log s/\sqrt{\log s}$.
For $0\le\delta\le1$, $c'\le q^\delta$, a violation
$|x-p/q|\le q^{-1-\delta-1/h}$ is thus impossible whenever
$\log_{10}q/h\ge12V$, as this would place the center within
$10^{-s-12V}\le10^{-l-2V}$. As $s\le 2\log_{10}q$, exceptions
require $\sqrt{\log P}\ll h\log\log P$, hence
$\log P\ll h^2\log^2(2h)$. This proves the claimed varying-cofactor
bound uniformly over these bases. For each fixed base this retains
the rank conclusions of the linked mask note.

One can also retain the integer Subspace Theorem conclusion over
$F(x)[\mathrm i]$ conditional on the specialization in the
[sparse Subspace Theorem proof](20261227-sparse-subspace.md).
Use equal branch probabilities in that proof. The completed tiles,
conditional cylinder masses and maximal tile size are unchanged.
First-difference separation is stronger, and one can continue the
finite prefix provisionally with independent fair 0 or 5 digits.
The polynomial estimates and summability are unchanged. No
exponential identity for $x$ is asserted.

## Scope and finite calibration

For uniform random $x$, $S_N/N\to0$ almost surely by orthogonality
($\mathbb E|S_N|^2=N$), Borel–Cantelli at squares and interpolation.
Even independent fair digits 0 and 5 give this limit, since changing
the first digit changes the sign, and the digit shift is ergodic.
This explains why the test can force four pairs without forcing
a third digit.

**Label** — `experiment`. Run
`python workflows/experiments/pi_first_harmonic.py` from the repository root with NumPy.
Conditional on the [tracked digits](../../../../workflows/experiments/data/README.md),
the normalized modulus is below $.048523$ for every prefix length
from 512 to 4,699,993. Across every sliding 768-start interval
in these data it is below $.117737$, already below $c-4/768$.

| Prefix | $\pi$ | 0/5 from digit parity | Dyadic mixture |
|---:|---:|---:|---:|
| 512 | 45727–45728 | 14341–14342 | 136076–136077 |
| 4096 | 4819–4820 | 10656–10657 | 135628–135629 |
| 32768 | 3165–3166 | 4488–4489 | 135531–135532 |
| 262144 | 2140–2141 | 2780–2782 | 135514–135515 |
| 2097152 | 479–480 | 1179–1180 | 135511–135512 |
| 4194304 | 180–181 | 309–311 | 135511–135512 |

Entries enclose $10^6|S_N|/N$. The finite dyadic control uses one
tile per band, no erasure and $.957962877$ for $t_*$. The parity
control maps each tracked digit to five times its parity.

The script checks the digest after normalizing the final newline.
Split the first eight digits into two four-digit pieces. Each
exponential is evaluated by multiplying the two table entries at
denominators $10^4,10^8$. At scale $10^{28}$ the fixed-point
Taylor recursion through degree 40 for angles in $[-\pi,\pi]$
loses less than $10^{-22}$ per component. Indeed each term-rounding
error propagates by at most $e^\pi$ in the sum, the angle error is
below $2\cdot10^{-28}$ and the Taylor remainder is at most
$\pi^{41}/41!$. Rounding table components to scale $10^8$ costs
less than one unit each. The two-factor complex product and its final
rounding cost less than four units in complex norm. The unseen tail
costs less than $2\pi$ units. The script allows 12 units per term
and three more when flooring a mean and its Euclidean length for the
sliding and prefix maxima. Products stay below $3\cdot10^{16}$ in
magnitude and partial sums below $5\cdot10^{14}$. No continuation
or asymptotic estimate for $\pi$ follows from the sample.
