# How little precision a short-period return needs

**Label** — `proof sketch`. Keep $N=2^k$ and let $q$ be the largest
power of three at most $2k$, as in the
[short-period test](20261227-short-period.md). Let $m\ge1$ be coprime to
30 with decimal order $T$ (take $T=1$ for $m=1$). The numerator $p$
is always prime to three. One can cancel $\gcd(m,p)$ first.

## The threshold for all orders up to the square root

Take any $f(k)\to\infty$ with $f(k)=o(\sqrt k)$, and put
$J=\lceil\sqrt k\,f(k)\rceil$. Suppose at a sufficiently large $k$
there are integers $m,n,p$ with
$$
 T\le\sqrt k,\qquad N\le n<2N,\qquad
                     |qm10^n x-p|<10^{-J}.                 \tag{1}
$$
Then every word of length $\ell$ with
$$
                       10^{-\ell}\ge C/\sqrt{f(k)}
$$
occurs at $\gg J10^{-\ell}$ distinct starts from $n$ through
$n+J-1$, with absolute constants. This part is elementary.

Define the best depth $h_k(x)$ as the largest integer $h$ for
which (1) holds with radius $10^{-h}$, allowing $+\infty$ for
an exact hit. The denominator and order bound stay fixed as above.

**Label** — `conjecture`. The ratio $h_k(\pi)/\sqrt k$ is unbounded
as $k\to\infty$. This would imply V1 by applying (1) along a
subsequence, capping $f$ there by $k^{1/4}$ if necessary.
For example, infinitely many successes with $f(k)=\log\log(k+20)$
would suffice. This radius is $N^{-o(1)}$, much larger than $1/N$.
The deadline and the primitive numerator still matter. There is no
proof here of such returns of $\pi$. The metric assertion in the
short-period note immediately implies the conjectured growth for
almost every input.

The divergent factor is necessary for a uniform implication.
For every fixed $C_0>0$ there is an irrational decimal missing a
fixed word which passes at **every sufficiently large $k$** with
radius $10^{-C_0\sqrt k}$. The construction appears below.
Consequently, for **any** prescribed radii $0<\epsilon_k\le1$,
infinitely many successes at those radii imply disjunctivity for
every irrational input if and only if
$$
                    \frac{\log(1/\epsilon_k)}{\sqrt k}\to\infty.
$$
For necessity apply the control on a subsequence where the ratio
is bounded. For sufficiency apply (1) along the successful indices.

## A bound with all the parameters visible

Allow any $q=3^a$. Put $d=3^{v_3(T)}$, $A=q/d$ and assume $A\ge27$.
Let $J$ be a large integer. For any power $z$ of three with
$1\le z\le A/9$ set
$$
 E_z^2=\frac{Tz}{J}+\frac zA+
 \min\left\{\frac{\sqrt{A/z}}J,\
   \exp\left(-c\,\frac{(\log J)^3}{(\log(2AJ/z))^2}\right)\right\}.
                                                               \tag{2}
$$
Here $c>0$ is an absolute constant. The exponential alternative
uses Korobov's estimate. The first alternative needs no external
input. For $\delta=10^{-\ell}$ it suffices that
$$
                 \delta\ge C E_z,\qquad
            |qm10^n x-p|\le mq\,\delta\,10^{-J}              \tag{3}
$$
to obtain $\gg J\delta$ occurrences of every length-$\ell$ word
among the indicated $J$ starts. Thus the usable precision includes
the full factor $mq$.

For $J\le AT$ the elementary choice
$z\asymp\max(1,(A/T^2)^{1/3})$, rounding down to a power of three,
gives
$$
                 E_z^2\ll\frac{T+(AT)^{1/3}}{J}.              \tag{4}
$$
Indeed $z/A\le Tz/J$ and this choice balances the other two
terms unless $T\ge\sqrt A$. In (1) we have
$AT\ge q>2k/3$, $AT\le2k^{3/2}$ and $mq\delta\ge1$ at the claimed
widths, proving the first assertion. At the other end, if
$J\ge AT/9$, use complete blocks of $AT/9$ shifts. On each index
class modulo $T$ in such a block the $m$-part of the rational phase
is constant and the $q$-part runs over a translated mesh of step
$9/A$. This follows by the Chinese remainder theorem and
$v_3(10^T-1)=2+v_3(T)$. Here width $18/A$ suffices under the
second condition of (3).

For shorter samples take $z=1$. The conditions
$$
 T=o(J),\qquad A\to\infty,\qquad
               \frac{\log J}{(\log A)^{2/3}}\to\infty
$$
make $E_1=o(1)$. For instance in (1) one can instead allow
$T\le k^{1/2}$ and set
$$
 J=\left\lceil f(k)\left(T+
      \exp((\log k)^{2/3}\log\log k)\right)\right\rceil
$$
for $f(k)=\log\log(k+20)$. The same width $C/\sqrt{f(k)}$ works.
For small $T$ this retains the short sample length of the
[primitive-return comparison](20261227-primitive-return.md#classical-bounds-and-the-role-of-the-deadline)
up to the slowly growing factor. The extra periodic phase is allowed
even when its order grows almost as fast as the sample length.

More generally replace the order cap $\sqrt k$ by $H=H(k)$ and
use any powers of three $q=q(k)$ satisfying
$$
 H\to\infty,\qquad H=o(\min(q,N)),\qquad
               (\log q)^2=o((\log H)^3).
$$
Then the same necessary and sufficient condition holds with $H$
in place of $\sqrt k$. Indeed, if $\log(1/\epsilon_k)/H\to\infty$,
take $J=\lfloor\frac12\log_{10}(1/\epsilon_k)\rfloor$. We have
$T=o(J)$ uniformly and $A\ge q/H\to\infty$. Thus (3) holds for
each fixed target width eventually. The converse construction
below still works, since $\log q=o(H)$ and $H=o(N)$.

## Incomplete correlations

Set $D=Tz$, $L=\lfloor J/4\rfloor$ and $R=1+\lfloor J/(2D)\rfloor$.
Take the mean $S_h$ of $e(hp10^v/(mq))$, where $e(y)=e^{2\pi i y}$,
at indices
$$
         v=s+t+rD,\qquad 0\le s,t<L,\quad 0\le r<R.
$$
These lie in $[0,J)$ with multiplicity at most $LR$. The two
independent short intervals smooth the incomplete sums.
By Cauchy–Schwarz over $s,t$, $|S_h|^2$ is at most the mean over
$r,r'$ of the correlations
$$
 \frac1{L^2}\sum_{s,t<L}e(B10^{s+t}/q),\qquad
 B=hp(10^{rD}-10^{r'D})/m\in\mathbb Z .
$$
For $r\ne r'$,
$v_3(B)=v_3(h)+2+v_3(D)+v_3(r-r')$. After reduction the denominator
is at most $A/z$. The fraction with denominator at most nine,
including the diagonal, is at most
$$
               R^{-1}+81\,3^{v_3(h)}z/A .
$$
Indeed $A\mid81hz(r-r')$ is necessary. For the other pairs write
the reduced phase as $b10^{s+t}/Q$ with $Q>9$ a power of three.

**Elementary completion.** Write $P=Q/9$ and $u_j=e(b10^j/Q)$.
The powers of ten fill $1+9\mathbb Z$ modulo $Q$ in $P$ steps, by
$v_3(10^v-1)=2+v_3(v)$. Hence the complete mean is zero.
Each complete twisted sum
$\sum_{j<P}u_j e(-ij/P)$ has modulus at most $\sqrt Q$.
In its squared modulus the inner sums for cyclic lags $v$ vanish
unless $P\mid10^v-1$. There are at most nine such lags modulo $P$,
and each inner sum has modulus at most $P$. By finite Fourier
inversion the absolute correlation is therefore at most
$$
 \frac{\sqrt Q}{P}\sum_{i=1}^{P-1}
       \left|L^{-1}\sum_{s<L}e(is/P)\right|^2
 \le\frac{\sqrt Q}{L}.
$$
In fact including $i=0$ gives $P/L^2$ times the number of ordered
pairs $s,t<L$ congruent modulo $P$, at most $1+P/L$ after scaling.
This proves the first alternative without a logarithmic loss.

**Shorter intervals.** For $Q\le L$ the preceding bound is already
at most $1/\sqrt L$. For $Q>L$ fix $t$ and split $[0,L)$ into
$\lceil L/\lfloor\sqrt Q\rfloor\rceil$ consecutive intervals as
equal as possible. Each has length $Y\gg\sqrt L$ and $Y\le\sqrt Q$.
Its starting offset and $t$ are absorbed into the numerator, still
prime to three. Apply
[Korobov's bound as stated by Vandehey, Theorem 2.4](https://arxiv.org/pdf/1606.07911#page=5)
with base ten, prime three and summation endpoint $Y-1$.
Writing $Q=3^u$, the ratio $\log Q/\log(Y-1)$ is at least two
and is $o(u)$ uniformly as $J\to\infty$, so the stated range holds.
The normalized sum is
$O(\exp(-c(\log J)^3/(\log Q)^2))$. Averaging proves the second
alternative in (2), after decreasing $c$.

In all cases $|S_h|\ll 3^{v_3(h)/2}E_z$ for $h\ge1$.
Use a triangle of height one supported on the middle half of a
target interval. Its integral is $\delta/4$ and the nonconstant
Fourier coefficients are $O(\min(\delta,1/(\delta h^2)))$.
Their sum in absolute value over positive multiples of $3^b$ is
$O(3^{-b})$ by integral comparison. Summing with weights $3^{b/2}$
gives a mean at least $\delta/4-O(E_z)\gg\delta$. The perturbation
from the rational phase through index $J-1$ is at most $\delta/10$
by (3), so these hits remain strict. Dividing by $LR$ for multiplicity
leaves $\gg L\delta$ distinct starts.

## Why a fixed multiple of the order cap cannot suffice

Fix an integer $B>C_0+3$. Choose a fixed integer $b$ with
$10^b>20B+20$ and $3\nmid b$. At each large $k$ let $T$ be
the largest multiple of $b$ at most $\sqrt k$ not divisible by three.
Thus $T=\sqrt k-O_b(1)$. Take $m=(10^T-1)/9$, coprime to 30,
of exact order $T$ since $m>10^{T-1}-1$. We will prescribe $BT$
digits of a rational
$$
                   y=\frac{a}{10^T-1}+\frac1q
                     =\frac{a q/9+m}{mq}
$$
with $9\mid a$ and $0\le a<10^T-1$. Its numerator is prime to three.

Split the repeating $T$-digit word for the first summand into
blocks of $b$ digits. At each block position consider the $B$
aligned blocks of the second summand in the first $BT$ digits.
For each such block value $v$ exclude $-v$ and $-v-1$ modulo
$10^b$ as choices for the first summand. This prevents a zero
block in the sum regardless of the incoming carry, even across a
period boundary. Also exclude the all-nine block. Choose all but
the last block freely among the remaining options. The last can
make the complete word divisible by nine since $10^b\equiv1\bmod9$
and every residue class has more than $2B+1$ choices before
exclusions. The sum has a nonterminating expansion because its
reduced denominator retains $q$. Its first $BT$ digits contain
no $2b$ consecutive zeros.

Now put these prefixes into a single decimal $x$ starting at
$n=2^k$ for every sufficiently large $k$. The prescribed intervals
are disjoint. Fill every other position with 5 or 6, choosing a
non-eventually-periodic completion. This is possible by uncountability.
The word $0^{2b}$ is absent everywhere. Matching the prefix gives,
for an appropriate integer $p$ prime to three,
$$
             |qm10^n x-p|<mq\,10^{-BT}<10^{-C_0\sqrt k}
$$
eventually. Thus even success on every large scale at the latter
radius does not force disjunctivity. For the general cap $H$ take
$T=H-O_b(1)$ with the same divisibility conditions. This is a
control for general irrational inputs.

## Finite depths

**Label** — `experiment`. The script [pi_period_depth.py](../../../../workflows/experiments/pi_period_depth.py) takes the
path to `pi_digits_4700000.txt` as its argument and uses the
square-root order cap and $q$ from (1). For $k=9,\ldots,21$ the
depths are

| Input | Best depths in increasing order of $k$ |
|---|---|
| $\pi$ | 3, 4, 3, 5, 4, 5, 6, 5, 5, 5, 6, 6, 6 |
| The 11/12 control of the short-period note | 5, 5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3 |

For each factor $mq$ the code reduces the scaled shifted decimal
modulo three and measures distance to residues one and two.
Truncation at 19 digits contributes at most $mq\,10^{-19}$ to
that distance. The enclosing interval for the minimum certifies
each depth. A repeat with 23 digits agreed. The control never
contains 7, so the implication already bounds its depth divided
by $\sqrt k$ asymptotically. The finite counts do not test
unbounded growth.
