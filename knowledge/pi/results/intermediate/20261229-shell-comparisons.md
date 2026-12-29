# Simultaneous signed comparisons on long decimal windows from the actual shell

**Label — proof sketch.** Use the [polynomial shell](20261229-shell-residues.md)
$3m<p<4m$, with the actual normalization $R_m$, denominator $g_m$,
and decimal digits $d_i$ of $\pi$ numbered from one. Fix an integer
$t\ge1$ and $0<\epsilon<1$. Put $k=\lceil(2t+2)/\epsilon\rceil$.
For a density-one set of rows $m$ the following holds simultaneously
on each of $m,\ldots,m+t-1$.

On row $n$ keep the primes with
$$
       z(n,p)\ne0,\qquad {\rm ord}_p(10)>m^{1/3}.
$$
The union of excluded primes costs $o(m)$ in log weight, so one may
use a common set of $(1+o(1))m/\log m$ primes, with natural logs. The common set may be chosen by intersecting
the retained parts of the $t$ shells. Each prime divides
$4^n g_n=D_n u_n$ by the [denominator formula](20261228-denominator-sieve.md#the-coefficient-and-the-lists).
Choose any $t$ disjoint sets of $2t+2$ common primes, their products
$Q_1,\ldots,Q_t$, and any rows $n_j$ from the indicated range, allowing
repetition. Take **any** signed decimal presentations
$$
  \frac{4^{n_j}g_{n_j}}{Q_j}=\sum_{0\le a\le 5.1m} c_{ja}10^a,
  \qquad c_{ja}\in\mathbb Z,\qquad \sum_a |c_{ja}|\le 100m.
$$
These integers have ordinary presentations in range by
[denominator growth](20261229-joint-progressions.md). Let
$Z_{j,i}=\sum_a c_{ja}d_{i+a}$ and $\Delta f_i=f_{i+1}-f_i$.
On **every interval** $I\subset[1,.79m]$ of $H\ge m^\epsilon$
consecutive starts, for every real $\lambda$ with
$\|\lambda\|_\infty=1$, both signs satisfy
$$
 \sum_{i\in I}\left(\pm\sum_{j=1}^t\lambda_j\Delta^k Z_{j,i}\right)_+
                         \gg_{t,\epsilon} H m^{-2(t-1)}.         \tag{1}
$$
Thus the origin is interior to the convex hull of these actual
digit vectors. These are comparisons of weighted means of the
digits themselves, before carries or reduction modulo one. The
weights on the two sides always have the same total, since
$\Delta^k$ annihilates constants. The orders $k$ can be increased
to any larger fixed integer.

For instance one gets $\gg m/\log m$ different long digit filters
from one row, such that **any two** have both signs in every nonzero
real direction on every stated interval. The
[joint progressions](20261229-joint-progressions.md) use fixed
prime powers and bound absolute values with integer coefficients.
Here the availability of many disjoint prime blocks in the original
strip allows polynomially large simultaneous integer frequencies and
testing all real comparisons.

There is an **every-scale** version. For every sufficiently large
$m$ some single $n$ in $m,m+1,m+2$ supplies $\gg m/\log m$ primes
and all conclusions for $t$ disjoint blocks drawn from this one row.
Indeed, apart from $O(1)$ primes dividing the denominator quartic
at $m$, each prime $3(m+2)<p<4m$ has a nonzero observation on
at least one of the three rows by the
[backward transfer to the first polynomial term](20261229-small-shell.md#three-packets).
Pigeonhole after removing the low-order primes.

## Arithmetic input and a frequency bound

The [small representative theorem](20261229-small-shell.md#a-density-one-estimate-for-the-actual-observations)
with representative zero and any fixed loss below $\log_{10}e$
implies that the zero residues have log weight $o(n)$ on a
density-one set, by diagonalization and the prime number theorem.
Primes of order at most $m^{1/3}$ divide
$\prod_{a\le m^{1/3}}(10^a-1)$ of log size $O(m^{2/3})$.
A fixed number of consecutive rows can be required to work.

Write $B_j=4^{n_j}g_{n_j}/Q_j$. Uniformly for integer vectors
$0<\|h\|_\infty\le 10^{2k}m^{2(t-1)+1}$ and intervals of at least
$m^\epsilon/10$ starts inside $[1,.79m]$,
$$
 \left|\mathbb E_i e\left(10^i\pi\sum h_jB_j\right)\right|
                                    \ll m^{-\delta},             \tag{2}
$$
for some $\delta>0$, with $e(x)=\exp(2\pi i x)$.
Indeed the [true approximation](20261228-grid-rigidity.md#why-approximate-hits-obey-an-exact-recurrence)
replaces $\pi B_j$ by $4^{n_j}R_{n_j}/Q_j$ at exponentially
small cost even after these multiplications, since
$1.42-\log_{10}4>.79$. The resulting rational frequency in
lowest terms has denominator $q>1$ dividing $\prod Q_j$.
For any nonzero $h_j$ some prime in its block misses $h_j$,
and this pole cannot cancel. Apply
[Bourgain–Chang, Corollary 4.5, p. 42](https://math.ucr.edu/~mcc/paper/122%20NewExp.pdf#page=42)
to powers of ten modulo $q$. The modulus has at most $t(2t+2)$
prime factors, all of order $>m^{1/3}$ for ten, and
$q\le(5m)^{t(2t+2)}$. Thus the order and interval length exceed
$q^\eta$ for a fixed sufficiently small $\eta>0$. The initial
shift is a unit. If the interval exceeds the period, split it
into pieces of length comparable to the period or the original
length, whichever is smaller.

## From circle averages to opposite real signs

Put $f_i=\sum_j\lambda_j Z_{j,i}$. Round the direction by simultaneous
Dirichlet approximation, keeping one coordinate of modulus one
exact. There are integers $1\le D\le m^{2(t-1)}$ and $a_j$ with
$|D\lambda_j-a_j|\le m^{-2}$, by partition into boxes of side
$m^{-2}$ in dimension $t-1$. Write $g_i'=\sum a_j Z_{j,i}$.
Then $\Delta^k(g'-Df)=O_{t,k}(1/m)$ uniformly.

For $i$ in the middle third of $I$, the decimal expansion gives
$$
  \sum_{b\ge1}10^{-b}\Delta^k g'_{i+b}
         \equiv 10^i 9^k\pi\sum_j a_j B_j\pmod1 .
$$
By (2) at $h_j=9^k a_j$, the mean distance to the nearest
integer is bounded below by an absolute positive constant,
using $1-\cos(2\pi x)\le 2\pi\|x\|$. Terms with $b>H/20$
cost exponentially little in $H$. The triangle inequality and
$\sum_{b\ge1}10^{-b}=1/9$ give
$$
       \sum_{i\ {\rm in\ middle\ half\ of}\ I}|\Delta^k f_i|
                                    \gg H/D .
$$
Choose a smooth cutoff in $[0,1]$ supported inside $I$ and equal
to one on its middle half, by scaling a fixed bump by $H$.
The signed sum with this cutoff has absolute value
$O_{k,t}(mH^{1-k})=o(H/D)$ by summation by parts $k$ times,
since $|f_i|\ll_t m$. Splitting into positive and negative parts
proves (1).

## Prescribed words aligned with the actual digits

There is a second consequence for the same shell. Keep any
collection of disjoint *tuples* as above, using no prime twice.
For each fixed $I$ and any weight $|w_i|\le1$ independent of
the tuple, all but $O_{\eta,t}(1)$ tuples satisfy, for every
box $U$ on the $t$-torus,
$$
 \left|\mathbb E_{i\in I} w_i\left(
  {\bf1}_U((\{10^i B_j\pi\})_j)-|U|\right)\right|<\eta
$$
for each fixed $\eta>0$ and all sufficiently large $m$.
Indeed for each fixed nonzero Fourier mode its unit vectors
over $I$ from different tuples have inner products $o(1)$ by
the proof of (2) with twice as many prime blocks. If $s$ of
them have correlation at least $\xi$ with $w$, align the
correlation phases and apply Cauchy–Schwarz to their sum to get
$s^2\xi^2\le s+o(1)s^2$. Apply this on a fixed finite set
of modes and use continuous trigonometric approximations to
the indicators of a fixed sufficiently fine grid of boxes.
Boundary errors against $|w|\le1$ are bounded by unweighted
equidistribution from (2).

In particular one may select the positions of any given actual
word of $\pi$. Wherever its relative density stays bounded below by a
fixed positive number,
all prescribed fixed tuples of words in these multiples occur
there at the product rate up to arbitrary fixed error among the selected
positions, outside
boundedly many tuples per test. This does not give a new raw word
of $\pi$, a fourth recurrent pair, or escape of the unshifted
rounded numerator list.

## Arithmetic progressions

Take any progression $I$ as above with positive step $a$, still
with $H\ge m^\epsilon$ points inside $[1,.79m]$. For this step,
discard primes where $\operatorname{ord}_p(10^a)\le m^{1/6}$.
Among the retained order-$>m^{1/3}$ primes for ten this discards
only $O(m^{5/6+o(1)})$ more. Indeed some divisor $d>m^{1/6}$ of
$a$ must divide $p-1$, and $a<m$ has $m^{o(1)}$ divisors.
All the prescribed-word conclusions now hold directly on $I$ by
using $10^a$ in place of ten in Bourgain–Chang.

For (1) replace $\Delta$ by the step-$a$ difference, and sum over
the union of the translates $I+b$, $1\le b\le\lceil10t\log m\rceil$.
In the circle identity the factor $9^k$ becomes $(10^a-1)^k$,
coprime to every retained prime. Its size costs only
$O_k(m/H)=o(m)$ extra decimal places in the approximation.
Truncate at the displayed logarithmic limit, enough for the
polynomially bounded digits of $g'$. For precision, integrate
the absolute value over the middle half on each translated progression
and sum with weights $10^{-b}$. This gives the same lower bound.
The signed cutoff estimate holds separately on each translate.
Since the combined weight of any start is below one, the claimed
bound follows on the union.

For a direct control take $x=3+\sum_{a\ge1}10^{-100^a}$.
For $4\cdot100^a\le m\le5\cdot100^a$ all digit windows in (1)
with starts in $[.3m,.7m]$ vanish for large $a$. The shifted
multiples also tend uniformly to zero on the circle there.
These ranges meet the density-one set and fail both conclusions,
keeping exactly the same integer masks.
