# One digit character at the Salikhov cutoff

**Label** — proof sketch with exact finite checks. Use $y_n,m_n$
from [cutoff words](20261229-cutoff-words.md) and write
$$
 d_{n,j}=\lfloor10^{m_n-j}y_n\rfloor\bmod10,\qquad
 S_{\ell,L}(I)=\frac{1}{L|I|}\sum_{n\in I}\sum_{j=\ell}^{\ell+L-1}
            \zeta^{d_{n,j}},\quad\zeta=\exp(2\pi i/3).
$$
Thus the original $A_n=10d_{n,1}+d_{n,0}$. We use one and the same
character of **integer digits** reduced modulo three. It is also
the exponential of the difference of two adjacent decimal floors
times $2\pi i/3$. Its mean on a uniform digit is $1/10$.
The [single-character counterexamples](20261229-cutoff-score.md)
apply to characters of $A_n$ modulo 100.

If $\pi$ has only two recurrent decimal digits, then on **every**
sequence of intervals of lengths tending to infinity
$$
 \begin{aligned}
 |S_{2,L}|&\ge\frac12-\frac{3}{4L}-o(1) &&(L\ge2\text{ fixed}),\\
 |S_{6s+1,1}|&\ge\frac12-\frac{3(1/2+s\tau)}{2(s+1)}-o(1)
                                  &&(s\ge1\text{ fixed}),\\
 |S_{0,6}|&>3/25 &&\text{eventually}.
 \end{aligned}                                                    \tag{1}
$$
In particular the first bound gives $1/8$ for the two digits just
before $A_n$ and $1/4$ for the three just before it. The second gives
more than $0.2335$ for **one** digit at $m_n-13$. The third keeps
both original digits. A strict liminf violation of any one bound
forces **three recurrent digits**, hence at least four recurrent pairs
by aperiodicity. We do not prove such a violation.

## A genuine first harmonic of three overlapping pairs

There is also a test in exactly the group of the cutoff score.
Write $A_{n,j}=\lfloor10^{m_n-j}y_n\rfloor\bmod100$, so $A_{n,0}=A_n$.
For $e(t)=\exp(2\pi i t)$ use
$$
 Z_n=\frac{e(A_{n,0}/100)+5e(A_{n,1}/100)+4e(A_{n,2}/100)}{10}.
$$
If only three decimal pairs recur in $\pi$, then
$$
        \left|\frac1{|I|}\sum_{n\in I} Z_n\right|>\frac1{15}
                 \quad\text{on every sufficiently long interval}. \tag{2}
$$
In fact the $Z_n$ eventually lie in a fixed half-plane of distance
greater than $1/50$ from zero. Thus a mean of modulus at most $1/50$
on arbitrarily late **finite** samples already suffices for a fourth
pair, with no length condition. The larger bound (2) uses the signed
error distribution. Both use a single character, without phase
weights, at the true cutoff and the two immediately preceding ones.
No such bound follows at the true cutoff alone by cutoff score.
We use the signed asymptotic and notation recalled in Carries below.

Under three recurrent pairs the eventual digits are a loop digit
and an isolated digit. Assume they are $a$ and $a+h$ in that order.
Otherwise reflect each four-digit integer by $T\mapsto9999-T$,
negating the integer correction and conjugating all characters
up to a common rotation. For a late true four-digit word $T$,
the observed word is $T+j$ modulo 10000. Here
$j=\lfloor U-H_n\rfloor$ before reflection with $U$ the remaining
fraction. Thus, with the sign of $H_n$ also reversed on reflection,
$|j|\le11$ and $\operatorname{sgn} j$ when nonzero is opposite
to the sign of $H_n$. The three pair readings are obtained by
successive integer divisions and reduction modulo 100.

Project onto $e((11a+k_h)/100)$, where the row of nine $k_h$
appears in the check below. The nonadjacency constraint matters
especially at $h=5$ where isolated occurrences can contribute
diametrically opposite phases. The asymmetric weights keep the
projection positive even through all carries. The function $G$
below is a lower bound for $10D$ times the projection, by the
degree-36 cosine polynomial with angle error below $10^{-15}$
and truncation. For each sign, a fraction at least $2/3-o(1)$
has $|H_n|\le5$ since $10.6\cdot10^{-1/3}<5$ and the amplitudes
are independent of sign under limiting area. There $|j|\le5$.
Use the worst projections for each of the two bounds on $|j|$.
The smallest resulting lower bound for the mean is above $0.06687$.

Run `python workflows/experiments/pi_adjacent_score.py` with assertions enabled.
Use `--fast` with gmpy2 to accelerate the sample calculation.
For $N=64,128,256,512,1024,2048$ the floors of a million times
the moduli in (2) on $[N,2N)$ are respectively
$$
 25768,\ 65444,\ 31711,\ 19006,\ 46162,\ 8400.
$$
For the rounded square-marker replacement they are
$994973,994797,994692,996915,996061,996655$.
Use the same sample construction as below, but the modulus code
of cutoff rotations with the histogram adding weights $1,5,4$
at the three pair readings and normalization $10N$.
For the shorter test $|(Z_n+Z_{n+1})/2|\le1/50$, the counts of
pairs entirely in those same intervals are $0,0,0,0,2,7$ versus
zero throughout for the control. The first hit in these intervals
is $n=1063$ with four-digit readings $0508,1684$. Use the same
histogram and normalization 20. This checks finite samples only.

## Carries

By [cutoff rotations](20261229-cutoff-rotations.md) and the sharper
amplitude in [cutoff score](20261229-cutoff-score.md),
$$
 H_n=10^{m_n}(\pi-y_n)=H(n)+O(1/n),\qquad
 H(n)=K10^{-\{n\omega\}}\cos(2\pi(n\tau+\psi)),\quad 7<K<10.6 .
$$
Here $m_n=\lfloor n\omega\rfloor$, $5<\omega<6$, $0<\tau<0.016419$,
and the two phases are uniformly distributed on every sequence
of long intervals by [cutoff rotations](20261229-cutoff-rotations.md)
and its [Schanuel input](https://math.mit.edu/~drew/schanuel/#Schanuel).
In particular either sign occurs half the time
up to a vanishing fraction, and its runs have count
$(\tau+o(1))|I|$ by applying rotation to the sign-change arc.
An $o(|I|)$ set of errors in signs changes these counts by $o(|I|)$.

At position $m_n-\ell$ for $\ell\ge2$ the error is less than $1/9$
eventually. The true integer prefix can change by at most one.
If neither recurrent digit is 0 or 9 the remaining fractional part
is in $[1/9,8/9]$ so no change is possible. For $\{0,h\}$ with $h<9$
only a decrement is possible, on the positive sign. It may borrow
through zeros, but $0$ and $9$ agree modulo three. Only the final
$h\to h-1$ can create a new residue. Reflect for $\{h,9\}$ with
$h>0$. For $\{0,9\}$ a decrement can create residue 2 only, and an
increment residue 1 only. A carry passing out of the selected digits
costs nothing.

Thus one fixed residue $r$ absent from the true pair can occur at
most once per block and only on one sign. Its frequency $p_r$
satisfies $p_r\le1/(2L)+o(1)$. Now use
$\Re(-\bar\zeta^r S_{\ell,L})=(1-3p_r)/2$.

For a single sampled digit and $\ell=6s+1$, reflect if needed so
the exceptional sign decrements. At any exception the true digit
is $h\ge2$ (decrementing 1 cannot create a missing class with 0
present). The fractional part after it is at most
$11\cdot10^{-\ell}$. It cannot include another $h$ in the next
$6s$ places. The next $s$ sampled positions are within that range.
Thus exceptions are spaced by at least $s+1$ indices. A sign run
of length $D$ contains at most $(D+s)/(s+1)$ exceptions, proving
the second bound.

For an alternative nonlinear test on $d_{n,2}$ alone, color
$\{0,4,8,9\}$, $\{1,2,3\}$ and $\{5,6,7\}$ with three distinct colors.
At most two colors can occur eventually. Indeed $h-1,h$ never
meet both nonzero colors when paired with zero, and similarly for
$h,h+1$ paired with nine. For $\{0,9\}$ the possible readings are
$0,1,8,9$. This gives the threshold $1/2$ for the mean modulus
after coloring, independently of sign frequencies.

## Six digits through the true cutoff

For recurrent digits $a<b$ and a missing residue $j$, let $C(d)$
be the maximum number of digits of residue $j$ in
$(T+d)\bmod10^6$ padded to six places, over the 64 true words $T$.
The observed word takes this form with $d=\lfloor U-H_n\rfloor$
for some $a/9\le U\le b/9$. This gives the upper envelope
$$
        M(H)=\max(C(\lfloor a/9-H\rfloor),C(\lfloor b/9-H\rfloor)).
$$
The endpoints suffice since the interval has length at most one.
It is constant between successive multiples of $1/9$. Boundaries
have limiting mass zero, so we may integrate using $H(n)$.

The sign is fair and independent of magnitude, the latter having
law $K10^{-u}\cos(\pi v/2)$ for independent uniforms $u,v$ on
$[0,1]$. For each sign telescope the jumps at $t/9$, starting
from zero and including $t=0$. On a $K$-interval of length $1/20$
bound each positive jump's tail probability at the upper endpoint
from above, and each negative jump's at the lower endpoint from
below. Count mesh squares by monotonicity at both opposite corners.

In the integer certificate $r_i$ bounds $D10^{-i/R}$ from below
and $r_i+2R$ from above by the two downward roundings per step.
The degree-16 Taylor upper polynomial at the displayed lower
approximation to $\pi$ gives the scaled cosine between $v_i-1$
and $v_i+1$ after truncation, by the alternating remainder and
$D(\pi/2)^{18}/18!<1/100$. The final bound maximizes over $a,b$
after choosing one residue for **all** $K$-intervals. It bounds
the limiting upper mean count by $3183898/(2R^2)<1.52$, so the
projection is strictly greater than $1/2-1.52/4=3/25$.

The integer certificate is in the same script.


## Controls

Use the replacements of cutoff score, taking
$y'_n=y_n+10^{-L_n}(\lfloor10^{L_n}x\rfloor-
\lfloor10^{L_n}\pi\rfloor)$ with $L_n=m_n+3n$.
The signed scaled error changes by at most $10^{-3n}$. We do
not impose the rational recurrence or simultaneous grid constraints.
Use digits 0 and 2 at late positions and write $v_n=\{n\tau+\psi\}$.

* A single digit at $m_n-2$ can have **zero** limiting mean even
  with only three recurrent pairs. Put 2 precisely there when
  $|\cos(2\pi v_n)|>1/2$, and use 0 elsewhere. A selected marker
  contributes residue 1 on the positive side and residue 2 on
  the negative side. Indeed the remaining fraction is at most
  $(2/9)10^{-4}$ whereas $|H(n)|>0.35$ there. An unselected site
  gives 0 or 9. Each residue has limiting frequency $1/3$.
* For $L=2,3$ the first bound is sharp within $0.001$ without
  adjacency restrictions. Always put 2 at $m_n-2$. For $L=2$
  add 2 at $m_{n+1}-3$ if $v_n\in(1/4,1/2)$. For $L=3$ add 2
  at $m_{n+1}-3$ for negative cosine and at $m_{n+1}-4$ for
  $v_n\in(1/4,1/2)$. Put zeros elsewhere. The mean true number
  of twos per block is $1.25$ or $1.75$. If all positive signs
  borrowed and no negative signs did, $p_1=1/(2L)$ and
  $p_0=p_2$, attaining the projection bound. At each positive
  sign no extra markers are placed in the following block, so
  the remaining fraction is at most $(2/9)10^{-4}$ and a borrow
  is certain for $H(n)>0.0023$ at late indices. The limiting
  upper error fraction is at most $\arcsin(0.0023/0.7)/\pi<0.00105$.
  Each such error costs at most $\sqrt3/L$ in the block average.
  All these replacements are irrational by the irrational density
  of twos, a positive rational multiple of $1/\omega$.

For the actual rationals the following entries are floors of
$10^6|S_{\ell,L}([N,2N))|$. The last column gives the minimum
over these four tests for the rounded square-marker replacement
from cutoff words. Use its same construction to 24135 places
through index 4095 and keep the last 14 digits instead of two.
For residue counts $c_i$ and $T=NL$ the exact entry is
$\lfloor\sqrt{10^{12}(3\sum c_i^2-T^2)/2}/T\rfloor$.

| $N$ | $(2,2)$ | $(2,3)$ | $(13,1)$ | $(0,6)$ | control min |
|---:|---:|---:|---:|---:|---:|
|64|86996|27063|15625|92108|832278|
|128|99052|117274|118224|78999|865235|
|256|91171|73183|121282|66645|844735|
|512|99211|101418|128787|98880|848633|
|1024|112911|115056|111563|108497|844727|
|2048|107365|97113|75938|102440|849978|

All six samples lie strictly below the thresholds. This is finite
calibration only.
