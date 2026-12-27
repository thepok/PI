# Eleven shifts and the exact fixed-gap exceptions

**Label** — `proof sketch`, conditional on the integer `experiment`
in [pi_thirteen_shift_audit.cpp](../../../../workflows/experiments/pi_thirteen_shift_audit.cpp) with `-DTERMS=11`, [pi_eleven_shift_residual.py](../../../../workflows/experiments/pi_eleven_shift_residual.py)
and the lower-bound check below. As in the
[thirteen-shift calculation](20261227-thirteen-shifts.md), let
$T(t)=10t\bmod1$ and let $K$ be the set of limit points of the
orbit of $x$. Write $D$ for decimals with adjacent digit sums at most
nine and $U=\bigcup_{h=1}^9(\pm hD)\bmod1$. A shift means $T^n x$
with a positive integer start $n$. All sums are taken modulo one.

For every irrational $x$, **eleven** distinct shifts suffice to escape
$U$, with any prescribed cutoff and minimum spacing. For each $x$, one
fixed open interval disjoint from $U$ works for all cutoffs and
spacings except precisely for
$$
 x=r+s\sum_j c10^{-m_j},\qquad
 r\in\mathbf Z[1/10],\qquad s\in\{-1,1\},\qquad c\in\{1,3,6\},
$$
where $m_j$ are strictly increasing positive integers with successive
gaps tending to infinity. In the nonexceptional case one fixed open
decimal cell suffices. The count eleven is sharp when the
gap may change. The [coefficient-six control](20261227-sparse-shifts.md#a-control-with-coefficient-six)
keeps all sums of at most ten distinct shifts in $U$. The
[nine-shift sufficient condition](20261227-nine-sums.md) for a
fourth recurrent pair of $\pi$ remains open.

The two quantifiers give different thresholds under the finite checks.

| Required target | Least universal count | Why fewer terms can fail |
|---|---:|---|
| Any open gap of $U$, allowed to depend on the shifts | 11 | Separated coefficient-six markers |
| One fixed open gap per irrational input | [13](20261227-thirteen-shifts.md) | Unit markers with diverging gaps |

The [exceptions at twelve terms](20261227-twelve-shifts.md) include
translations of unit markers by thirds. They need not be exceptions
at eleven. For example $1/3+\sum_{j\ge1}10^{-j^2}$ has recurrent
digits 3 and 4, so it is outside the list above. The fixed-gap
question for **exactly** a given number of terms is not monotone.

## Two tests at arbitrary scales

Here are the outcomes of the residual calculation. All points are taken
modulo one. In each case at least one sum of eleven of the stated
points, allowing repetition, lies outside $U$.

1. For $0<z\le10^{-5}$ and $c\in\{1,2,-2,-3,-6\}$ take
   $(c+z)/10^l$ for $1\le l\le5$.
2. For $0<z\le10^{-6}$ and $c=3,6$ take $(c+z)/10^l$ for
   $1\le l\le6$. Allow one of the eleven terms to be replaced by
   $(b+z)/10^l$, where the permitted depth-six codes $b$ are
   $0,c\cdot10^a$ for $1\le a\le5$, and additionally
   $66000,660000$ for $c=6$. The test works separately for each $b$.
   For $b=0$ it even allows this replacement term to have arbitrary
   relative error at most $2\cdot10^{-7}$.

To check this, put $k=5$ or 6 respectively, $p=10^k$, and
$z=\delta10^{-n}$ with $1/10\le\delta\le1$ and $n\ge k$.
For the original terms use the decimal digits of $j/p$ as
multiplicities, where $0\le j<p$. Write $d=0$ without a replacement,
or $d=10^{k-l}$ for the extra term. Require digit sum eleven or ten
respectively. It suffices to try $j$ having an adjacent digit sum
at least ten. The resulting sum modulo one has the form
$$
 A/p+\lambda\delta10^{-n},\qquad A=(cj+bd)\bmod p,\qquad
 \lambda=(j+d)/p
$$
with $bd=0$ when unused. For $b=0$ and a replacement, enlarge the
range of $\lambda$ by $2\cdot10^{-7}d/p$ on each side. Only tests with
the whole range strictly between zero and one are used.

For each sign, multiplier and initial remainder the script divides
the $k$ digits of $A$ followed by $n-k$ zeros, or their digitwise
complements. The remaining input is $\lambda\delta$ or
$1-\lambda\delta$. For an interval of $\delta$, continue with
the smallest and largest possible quotient tails. Exclude a branch
only when the adjacent bound fails with the smallest possible next
digit after the common prefix. If the next digits differ before such
a failure, or forty further digits do not suffice, retain the branch.
A test is successful if every branch fails throughout the interval.

Subdivide unresolved intervals of $\delta$ decimally. At most four
digits after the decimal point suffice in the first test, five in the
second. Only $k\le n\le k+7$ need be tried. After seven identical
zero or nine inputs every division state has failed or is fixed by
further copies, checked for all multipliers, previous digits and
remainders.

## The backward paths must meet at zero

Suppose no fixed open decimal cell disjoint from $U$ works. Then
$11K\subset U$, since otherwise a neighborhood away from $U$ gets
arbitrarily late and spaced approximations. The approximations are
irrational, so among finitely many sufficiently fine open cells one
must recur, even at a terminating limit. Likewise all sufficiently
late and spaced sums miss all eight-digit holes simultaneously.

Run the thirteen-shift grid and path calculation with count eleven.
Replace 130 by 110 in the coefficient $A$ there and omit the 148 test.
At least two common slots remain in every projected grid. After
reflection $z\in[0,1/2]$. The counts are as follows.

| Test | Surviving intervals |
|---|---:|
| Grid, depth eight | 16,335,744 |
| Grid, depth nine | 48,574,408 |
| Digit pairs, depth nine | 28,079 |
| Digit pairs, depth ten | 11,320 |
| Two extendible units digits | 63 |

All remaining intervals $[i,i+1]/10^{10}$ lie in $[0,10^{-5}]$.
At least one path has code $C$ with nonzero units digit. The audit
checks every such surviving code modulo $10^7$. The possibilities are
$\pm1,\pm2,\pm3,\pm6,1000001,6000006$.

Assume $z>0$. The first arbitrary-scale test excludes the codes
$1,\pm2,-3,-6,1000001$ by reducing through depth five.
For $C=3,6,6000006$, write $B$ for the other path's code modulo
$10^6$, with a different units digit. Test ten terms from the first
path and one from the other. For each six-digit $j$ of digit sum
ten and $d=10^{6-l}$, $1\le l\le6$, the sum modulo one is
$$
 ((Cj+Bd)\bmod10^6)/10^6 +(j+d)z/10^6 .
$$
The script extends $B$ digit by digit, testing depth $l$ when its
last $l$ digits are available. At scale $P=10^8$ the first term gives
an integer and the correction ranges between $i(j+d)/P$ and
$(i+1)(j+d)/P$. Apply the same closed-cell test, excluding the
left neighbor when $i=0$ because the correction is strictly positive.
No $B$ remains for $6000006$. For $C=3,6$ only the codes $b$ of the
second arbitrary-scale test remain, and the intervals are within
$10^{-6}$ of zero. That test excludes them.

The remaining code $C=-1\bmod10^7$ occurs only at $i=0$, so
$0<z\le10^{-10}$. Choose $a$ with $10^az\in[0.01,0.1)$ and
reflect the limit set. It contains $y=1-10^az\in(0.9,0.99]$ and
the points $(1-z)10^{-l}$ for $1\le l\le7$, as well as $-z$.
Pad any $j/10^7$ of digit sum at most ten with copies of $-z$
after using the corresponding powers. Adding $y$ yields a point
within $10z$ of $y+j/10^7$. The limit sum can be approximated
by actual irrational sums that lie in allowed cells. For $a'=\lfloor Py\rfloor$ at least
one of the three cells indexed by $a'+10j-1,a'+10j,a'+10j+1$
modulo $P$ must be allowed, since $10Pz<1$. The script finds no
such $a'$ in $[90000000,99000000]$ satisfying all offsets.

## The late digits

Hence $z=0$. At $i=0$ the path test allows only $\pm1,\pm2,\pm3,\pm6$
as nonzero-unit codes. Reflect once more if needed. Now $K$ contains
$0$ and all $c10^{-l}$ for $1\le l\le7$ and some $c\in\{1,2,3,6\}$.

Take any recurrent eight-digit cell with index $a$. Choose $m$
widely spaced actual occurrences and choose $11-m$ powers or
zeros as the remaining limit terms. Approximate them by later shifts. For all $1\le m\le11$
and all $0\le j<10^7$ of digit sum at most $11-m$ the scaled
limiting sum is strictly between $ma+10cj$ and $m(a+1)+10cj$
modulo $P$. The approximation may be taken close enough to stay
inside this interval. Thus the array $D_1$ of distances to allowed
cells must satisfy
$$
 D_1((ma+10cj)\bmod P)<m .
$$
For $m=1$ the implementation skips only starts for which a failing
offset still lies before its next allowed cell. With one-cell slack
on each side in the previous test the skip length is the distance
from the leftmost tested cell minus two.

The final list excludes $99999999$. Since $0\in K$ on the circle,
$00000000$ must recur. Connect surviving words by seven-digit
overlap. Every recurrent word lies in the strongly connected component
of $00000000$, since only recurrent words remain after a sufficiently
late cutoff. For $c=1,2,3,6$ these components have respectively
$10,1,9,10$ words. The singleton case contradicts irrationality.
Every remaining word has at most one $c$ among the first seven
digits and zeros elsewhere in those seven places. Hence the late
digits lie in $\{0,c\}$, with nonzero positions at least seven apart.

## Why the gaps tend to infinity

If some fixed gap $g\ge7$ recurs, pass to a subsequence of markers
starting such pairs. Taking the six shifts placing that marker at
places $1,\ldots,6$ gives $(c+z)/10^l\in K$ there, with
$$
 z=(c+z'')10^{-g},\qquad
 0\le z''/c\le 10^{-7}/(1-10^{-7}),\qquad 0<z<10^{-6}.
$$
The six positions are available because the preceding gaps are at
least seven. For $c=1$ the first arbitrary-scale test contradicts
$11K\subset U$.

For $c=3,6$, arbitrarily long zero runs occur since $0\in K$.
Use markers preceded by gaps tending to infinity. Along one
subsequence their following tails converge to some $z'$ with
$0\le z'/c\le10^{-7}/(1-10^{-7})$. Thus $K$ also contains
$(c+z')10^{-(g+l)}$ for $1\le l\le6$. Each differs from
$z10^{-l}$ by relative error at most $10^{-7}/(1-10^{-7})$.
The second arbitrary-scale test with $b=0$ now contradicts
$11K\subset U$. Hence all gaps tend to infinity.

## Why the listed inputs miss every fixed gap

As in the [twelve-term obstruction](20261227-thirteen-shifts.md#the-lower-bound-including-endpoints),
for positive coefficient $c$, any sequence of eleven-term sums with cutoffs
tending to infinity has a subsequence approaching $cu\bmod1$ strictly from the right,
where $u$ terminates and has digit sum at most eleven. Reflection
handles negative coefficients. For $c=1$ the cited argument suffices.
We show right accumulation by $U$ also for $c=3,6$.

If $u\in D$, append an isolated 1 sufficiently far out. Otherwise a
pair of adjacent digits has sum ten or eleven. There is at most one
extra digit 1, allowed only in the first case. Since $T(U)\subset U$,
we may first insert any number of extra leading zeros. Place exactly
three zeros before the first nonzero digit, or more as needed.

The integer `experiment` in [pi_eleven_shift_lower.py](../../../../workflows/experiments/pi_eleven_shift_lower.py)
checks the following lists. At least one entry belongs to $D$ for
each such pattern. Here $u$ denotes the padded decimal.
$$
\begin{array}{c|l}
 c & \text{candidate values} \\
 \hline
 3 & 1/3-u,\ 3u/5,\ u/2,\ 3u,\ 3u/2,\ 1/3+u/2\\
 6 & 1/3-u,\ 1/3-2u,\ 3u
\end{array}
$$
In each case a signed multiplier of magnitude at most nine gives
$cu$ modulo one. A positive multiplier allows a late digit to be
increased and a negative one allows a late digit to be decreased,
since all candidates end in zeros or threes and the negative cases
end in threes. This gives right accumulation.

For completeness, write each entry as $A+B u$, where $A=0$ or
$1/3$, $|B|\le3$ and $10B$ is integral. A group of digits in places
$[r,s]$ changes the background only in $[r-1,s+1]$. Its contribution
in modulus is less than $0.3\cdot10^{2-r}$, so it cannot change the
prefix ending at $r-2$ even for subtraction from $1/3$.
The contribution terminates by $s+1$. Thus with three or more
zeros between the extra 1 and the pair the two local computations
are independent, separated by at least one background digit.
Extending this separation or the leading padding preserves legality.
Testing separations of zero through three zeros and three leading
zeros therefore suffices. There are 89 tests for each coefficient.

## Actual sums when the target may change

The exceptional inputs above have diverging gaps. The
[eleven-shift construction for sparse decimals](20261227-sparse-shifts.md#escaping-with-eleven-shifts-or-ten-for-unit-markers)
therefore gives an actual escape after any cutoff and with any
prescribed spacing. Take the cutoff past the terminating part and use
reflection for a negative coefficient. The actual sum is irrational,
so it belongs to an open decimal cell disjoint from the closed set $U$.
This completes the varying-gap argument.
