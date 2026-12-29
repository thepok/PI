# Approximating every integer by distinct four-pair lags

**Label** — `proof sketch`. Conditional on [Anderson's Theorem 4](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits) as in
[common multipliers](20261227-common-multiplier.md) and the two-shift
separation used in [lag distances](20261227-lag-distances.md).
Fix an integer base $b\ge2$ and index fractional digits of $\pi$ from zero.
Let $1\le L<R$ be integers, $X=R/L\to\infty$, and put
$$
 I=[L,L+32R),\qquad K(X)=\frac{\log X}{\log\log X}.
$$
Call a lag $L\le r\le R$ good if four distinct ordered pairs at
distance $r$ occur with both positions in $I$.

Every integer $0\le n\le R$ admits a sum of **distinct** good lags
$$
       0\le n-\sum_{j=1}^k r_j\ll_b L,\qquad
       k\le(1+o(1))K(X).                                    \tag{1}
$$
If $L\to\infty$ the error can be taken below $2L$. The empty sum
is allowed. One can choose each lag larger than the sum of all the
subsequent lags. No pair is prescribed.

There is a one-position version. Use the positions of strict rises
$d_i<d_{i+1}$ alone, or those of strict falls alone. The conclusion
holds with $k\le(2+o(1))K(X)$, again with distinct summands in $[L,R]$.
Under a three-pair tail $aa,ac,ca$ one may instead use the isolated
positions of $c$, once $L$ is past the initial exceptions. Both
coefficients are sharp as uniform constants under the cited digit
separation and band estimates, already in decimal with fixed $L$. The distinction between one position and a difference of
two positions matters for this order of summation.

For example, partition $[0,R]$ into cells of length $L$ and take
all sums of at most $\lambda K(X)$ distinct good lags. The number
of occupied cells is at least $X^{\min(\lambda,1)-o(1)}$ for
every fixed $\lambda>0$. Indeed apply (1) at upper cutoff
$\lfloor L X^\alpha\rfloor$ for any fixed $0<\alpha<\min(\lambda,1)$.
The same lower bound for either jump set has exponent
$\min(\lambda/2,1)$. Both profiles are attained by the control below.

## Overshoots of a digit position

For any large integer $h$, outside $O_b(h^2\log^2 h)$ dyadic
bands of integers $u$, every interval
$$
              (u,u+C_bu/h]
$$
contains a strict rise and a strict fall with both endpoints inside,
hence both letters if the string there is binary. To see this, discard
$u\le 10h$ and the bands meeting the exceptional exponents for $D=b-1$ in the
[common-multiplier theorem](20261227-common-multiplier.md#external-input-and-scope),
including the initial cutoff. A constant run of length
$\lceil 3i/h\rceil$ from $i$ gives
$\|(b-1)b^i\pi\|\le(b-1)b^{-\lceil3i/h\rceil}\le b^{-i/h}$.
Discard also the bands immediately preceding the excluded bands.
A monotone string has at most $b$ constant pieces, proving the
assertion with $C_b$ sufficiently large. Taking one sufficiently
large fixed $h$ gives the same conclusion on $(u,1.1u]$ for
all $u\ge B_b$ with a fixed $B_b$. The corresponding intervals
$[u-C'_bu/h,u]$ and $[0.9u,u]$ work as well by discarding neighboring
bands and enlarging $B_b$.

Set $J=\log X$ and $h=\lfloor\sqrt J/(\log J)^2\rfloor$.
In an iteration with integer arguments $u\ge\max(L,B_b)$ decreasing
by at least a factor of two, at most
$O_b(h^2\log^2 h)=o(K(X))$ steps meet excluded bands. If each
step outside these bands reduces the argument by a factor at least
$h/C'_b$ (enlarged to have $C'_b\ge C_b$),
then starting from $u\le R$ it takes at most
$$
             \frac{\log X}{\log(h/C'_b)}+o(K(X))
             =(2+o(1))K(X)                                \tag{2}
$$
steps to fall below $\max(L,B_b)$, allowing one final step.
For the one-position assertion subtract the chosen position
at or just below $u$, stopping below $2\max(L,B_b)$.

## When a crossing is missing

Here consider all lags $1\le r\le R$ on $I$, including those below
$L$. Unless every lag gives four pairs, the
[three-edge argument](20261227-lag-distances.md#proof) gives a
binary alphabet throughout $I$. Indeed other graphs force period
$6r$ after trimming $4r$ indices at each end, impossible by
two-shift separation. Every lag with fewer than four pairs has
either both crossings and one loop, or both loops and one crossing.
The one-loop graphs all have the same loop, since opposite choices
would force period the sum of their lags.

Let $s$ be the least lag with just one crossing, or $R+1$ if
there is none. For some digit $c$, **all** positive differences
below $s$ between its positions give four pairs. Choose the digit
without a loop in a one-loop graph if there is such a graph.
If every lag gives four pairs the theorem already follows directly.
For the geometric choice below the order of the named digits need not
agree with their numerical order.

If $s\le R$, an entire class modulo $s$ gives four pairs throughout
$[1,R]$. Indeed label the alphabet $0,1$ so that at step $s$ each
chain is nondecreasing. By two-shift separation there are transitions
$01$ with right endpoints $p,q$ in $[L+5R,L+6R)$ and
$[L+16R,L+17R)$ respectively. For $r\equiv q-p\bmod s$ compare
the progressions through $p$ and $q-r$ in the original and the
$r$-shifted string. Their changes occur more than $9R$ apart.
Thus $00,10,11$ all occur. Missing $01$ would give opposite
monotonicities at $r,s$. On any segment of length $r+s$ the
cyclic step $+s$ then never decreases the label, hence the labels
are constant on each cycle. Sliding the segment yields period
$\gcd(r,s)$ throughout $I$, again impossible.

Put $M=\max(L,B_b)$, enlarging $B_b$ as needed. Stop whenever the
target drops below $2M$. For a target $n\ge2s$ take the largest
lag in this class at most $n$, leaving remainder below $s$ and
using more than half the target. For $s\le n<2s$ take a lag
between $0.7n$ and $0.9n$ from the
[two prescribed neighborhoods](20261227-lag-distances.md#prescribing-neighborhoods-of-the-positions)
at scale $n$ on $[L,L+32n)$. This also leaves remainder below $s$.
At most one of these preliminary steps is used.

## Pairing the overshoots

For the remaining target $2M\le n<s$, take a position $y$ of $c$
just above $n$ as in the overshoot estimate. Put $v=y-n\le n/10$.
If $v\ge M$, take another position $x$ of $c$ just above $v$.
Subtract the lag
$$
                r=y-x=n-(x-v).
$$
It is below $s$, exceeds $n/2$, and gives all four pairs.
The new target $x-v$ is obtained by **two** successive overshoots
$n\mapsto v\mapsto x-v$. All positions used lie in $I$.
If $v<M$, use $x$ just above $M$ instead. For $n\ge3M$ this
still spends more than half the target and ends the iteration.
For $2M\le n<3M$ one may always finish with the same prescribed
neighborhoods as above, leaving less than $M$. Consequently (2)
costs at most $(1+o(1))K(X)$ lags, including the bounded number
of extra steps. Each exceeds the remaining target, giving (1).

## Exact sums and sharpness

For fixed $L$ let $d$ be the gcd of the lags $\ge L$ giving four
pairs somewhere in $[L,\infty)$. Every sufficiently large multiple
$n$ of $d$ is an **exact** sum of at most $(1+o(1))K(n/L)$ such
lags witnessed in $[L,L+32n)$, with repetitions confined to
$O_{b,L}(1)$ extra terms. A finite subfamily has gcd $d$ and hence
represents every large enough multiple of $d$ by nonnegative sums.
Reserve a fixed such multiple before (1) and use that subfamily
to pay the reserve plus the bounded remainder. Its witnesses fit
for all large $n$. The same reasoning applies to either one-position
set with its own gcd and the coefficient two.

For sharpness take the [distinct-differences control](20261227-distinct-differences.md),
also available with [varying cofactors](20261228-cofactor-controls.md).
For fixed $L$ there are only $m=O((\log R)^{3/2}/\log\log R)$
markers up to $L+32R+1$. Every good lag is a difference of markers.
Sums of at most $k$ such lags therefore have at most
$\binom{m+k}{k}^2$ values, by padding each of the two multisets
with zeros. For $k=\lfloor\lambda K(X)\rfloor$ with fixed
$\lambda>0$ this is at most $R^{\lambda+o(1)}$. Either type of
jump position gives the single binomial bound $R^{\lambda/2+o(1)}$.
Approximating every target to bounded error requires $\gg R$ values.
Thus neither leading coefficient can be reduced from these inputs.
No fourth recurrent adjacent pair follows.
