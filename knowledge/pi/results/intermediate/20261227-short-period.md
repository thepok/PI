# Removing a multiplier with a short decimal period

**Label** — `proof sketch`. The [primitive return test](20261227-primitive-return.md)
requires one return for $\pi$ itself. Here the witness may come
from a different multiplier at every scale. The conclusion concerns
**the original digits**, with no division rule for words of $m\pi$
assumed.

Let $N=2^k$, let $q$ be the largest power of three at most $2k$,
and let $m$ be a positive integer coprime to 30. Write $T$ for the
least positive integer with $m\mid10^T-1$, including $T=1$ for $m=1$.
Suppose
$$
     |qm10^n x-p|<k/N,\quad 3\nmid p,\quad N\le n<2N .       \tag{1}
$$
For an absolute $C$ and large $k$, **every** word of length $\ell$
with
$$
                   10^{-\ell}\ge C\sqrt{T/k}                 \tag{2}
$$
occurs at $\gg k10^{-\ell}$ distinct starts between $n$ and
$n+0.28k$ in $x$. In particular $T=o(k)$ along any successful
subsequence implies disjunctivity. One may cancel common factors
of $m,p$ before testing the period. The size of $m$ can grow as
$10^{T-o(T)}$, for instance $(10^T-1)/9$ with $3\nmid T$ and $T\ge2$.

**Label** — `conjecture`. For $x=\pi$ at every sufficiently large
$k$, some $m$ with $T\le\sqrt k$ satisfies (1) with the smaller
radius $1/N$. Infinitely many successes suffice for V1.
The radius makes the finite search discriminate between multipliers.
Neither the [progression bound](20261227-rotation-spacing.md) nor
sampling an interval of $\asymp N/k$ multipliers selects a multiplier
of the required period. All permitted multipliers together number
at most $10^{O(\sqrt k)}$.

## Complete correlations

Write $P=q/9$, $R=\lfloor k/(20T)\rfloor$ and assume $T\le k/40$,
as we may in (2). Use the $PR$ indices
$$
      v=j+rT,\qquad 0\le j<P,\quad 0\le r<R .
$$
Each index has multiplicity at most $R$. Since $P\le2k/9$, all
$v<0.28k$. By (1), $10^{n+v}x$ differs from $p10^v/(mq)$ by at
most $10^{0.28k} k/(N m q)$, exponentially small.

For a positive integer frequency $h$, let $S_h$ be the mean of
$e(hp10^v/(mq))$ over this rectangle, with $e(y)=\exp(2\pi i y)$.
By Cauchy–Schwarz in $j$, $|S_h|^2$ is bounded above by the mean
over $0\le r,s<R$ of
$$
     \frac1P\sum_{j=0}^{P-1} e(A10^j/q),\qquad
     A=hp(10^{rT}-10^{sT})/m .
$$
Here $A$ is integral. This is the step removing $m$. The powers of
ten run through the residues congruent to one modulo nine, so the
normalized sum vanishes unless $P\mid A$, and otherwise has absolute
value one. Indeed $v_3(10^d-1)=2+v_3(d)$ for $d>0$, by cubing from
$10=1+9$ and using the binomial theorem for exponents prime to three.

For $r\ne s$, $v_3(A)=v_3(h)+2+v_3(T)+v_3(r-s)$, since both $p$
and $m$ are units at three. With $q=3^a$ the surviving pairs have
$r\equiv s$ modulo $3^{\max(0,a-4-v_3(h)-v_3(T))}$. Counting them,
including the diagonal, gives
$$
 |S_h|^2\le R^{-1}+81\,3^{v_3(h)+v_3(T)}/q
                  \ll (T/k)\,3^{v_3(h)} .                       \tag{3}
$$

For a target of width $\delta=10^{-\ell}$ use a triangle of height
one supported in its middle half. Its mean is $\delta/4$ and the
nonconstant Fourier coefficients are $O(\min(\delta,1/(\delta h^2)))$
by convolution. The sum of this bound over positive multiples of
$3^b$ is $O(3^{-b})$ by integral comparison. Summing with weights
$3^{b/2}$ and applying (3) gives target average at least
$\delta/4-O(\sqrt{T/k})\gg\delta$. Every counted point stays in
the cylinder under the exponentially small perturbation. Dividing
by $R$ for repetitions leaves $\gg P\delta\gg k\delta$ distinct
starts, as claimed.

## A sharper variant when the denominator can change

For $T=o(k)$ put $d=3^{v_3(T)}$, $W$ the largest power of three
at most $k/(4T)$, and replace $q$ by $9dW$ in (1). Now every
word with $10^{-\ell}\ge2/W$ occurs $\gg k10^{-\ell}$ times
among the first $TW$ shifts. This gives length
$\log_{10}(k/T)-O(1)$ under a different premise.

Indeed decompose $p/(mq)$ modulo one as $a'/m+b'/q$ with
$3\nmid b'$ by coprimality. On each progression $j+rT$ with
$0\le j<T$ and $0\le r<W$, the first term after shifting is
constant modulo one. The second runs over a translated mesh of
spacing $1/W$, by the same valuation formula. The perturbation up
to $TW\le k/4$ is $o(1/W)$, so an inner interval of three quarters
of the width still gives $\gg W10^{-\ell}$ hits per progression.

## A metric check with a smaller radius

**Label** — `proof sketch`. For Lebesgue almost every $x$ the
conjectured test succeeds for every sufficiently large $k$, even
with the smaller radius $1/(NF)$, where
$$
     u=\lfloor\log_6\sqrt{k}\rfloor,\quad t=6^u,\quad
     S=2^{\lceil u/2\rceil^2},\qquad F=\lfloor S/k^2\rfloor .
$$
Here $F$ eventually exceeds every fixed power of $k$.

For integers $u/2<i,j\le u$, put
$$
 X=10^{2^{i-1}3^{j-1}},\qquad D_{ij}=X^2-X+1 .
$$
These factors divide $10^t-1$ since $X^6-1$ does. They are
coprime to 30. For any prime divisor of $D_{ij}$, $X$ has order
six by $X^3=-1$ and $X\ne-1$ modulo that prime. The order of ten
therefore divides $2^i3^j$ and must contain both indicated prime
powers in full. Thus the $D_{ij}$ are pairwise coprime. Take all
$S$ subset products $m$, each of period dividing $t$. Distinct
products have $\gcd(m,m')/\max(m,m')\le10^{-c k^{1/4}}$ for an
absolute $c>0$, since the least exponent used to form $X$ is
$6^{\lfloor u/2\rfloor}>k^{1/4}/6$.

For uniform $x$ modulo one, $z=(q/3)x\bmod1$ is uniform. Count
events $\{m10^n z\}$ within $1/(3NF)$ of $1/3$ for these products
and $N\le n<2N$. Each has probability $\rho=2/(3NF)$ and supplies
a numerator congruent to one modulo three. The mean is
$NS\rho\sim 2k^2/3$. At two frequencies $A=m10^n,B=m'10^{n'}$,
the joint probability is at most
$$
              \rho^2+\rho\,\gcd(A,B)/\max(A,B).
$$
Indeed, conditioning on the phase at the larger frequency gives a
uniform mesh for the other phase with that spacing. The ratio is
at most $10^{-|n-n'|}$ since the products are coprime to ten.
It is also at most $10^{-c k^{1/4}}$ when the products differ.
Use the geometric mean of the bounds in this case. Summing the
geometric series in the time difference gives variance
$O(NS\rho(1+S10^{-c k^{1/4}/2}))=O(k^2)$. The failure probabilities
are summable by Chebyshev, proving the assertion. This argument
averages over the input and supplies no lower bound for π.

Every eventual word avoider fails even (1) at all sufficiently
large levels with $T\le\sqrt k$, by (2). Conversely even normality
allows failure. In a normal decimal overwrite $O(\sqrt k+\log k)$
digits by zeros at every $\lfloor k/5\rfloor$-th start beginning
at $N$ through $2N+k$ for each large $k$. Choose the length to
exceed $\log_{10}(4q\,10^{\sqrt k})$. The edits have density zero
and preserve normality. From any proposed witness reach an edited
start in fewer than $k/5$ shifts. Its distance to zero is at most
$1/(4mq)$, whereas the shifted rational has distance at least
$1/(mq)$ by primitivity at three. The perturbation is $o(1/(mq))$,
a contradiction.

## Finite test

**Label** — `experiment`. Run [pi_short_period.py](../../../../workflows/experiments/pi_short_period.py)
from the repository with Python 3.10 or later. Each entry counts
starts at the **smaller radius $1/N$**, first for π and then for
the control with blocks 11 or 12 according to parity of the bit
count of their zero-based index. Enumerating all divisors of
$10^t-1$ coprime to 30 for $1\le t\le\sqrt k$ yields columns
$m=1,11,37$ and, from $k=16$, also $101,1111$. Counts use integer
enclosures from 21 digits. Independent 18-digit enclosures agreed.

| $k$ | $q$ | π | Control |
|---:|---:|---|---|
|9|9|0,1,0|171,86,43|
|10|9|2,0,2|341,85,85|
|11|9|0,0,0|342,171,171|
|12|9|3,7,1|682,341,0|
|13|9|1,3,1|1366,683,0|
|14|27|2,1,0|0,0,0|
|15|27|3,2,2|0,0,0|
|16|27|0,0,2,0,1|0,0,0,0,0|
|17|27|4,1,3,2,0|0,0,0,0,0|
|18|27|1,2,1,1,0|0,0,0,0,0|
|19|27|2,1,0,1,3|0,0,0,0,0|
|20|27|0,0,0,0,2|0,0,0,0,0|
|21|27|1,0,0,1,0|0,0,0,0,0|

Level 11 refutes the version requiring success at every level
from nine onward. At 9, 16 and 20 the added multipliers supply
the only witnesses. These small levels test the premise only.
They do not give a nontrivial word length from (2) or settle
eventual success.
