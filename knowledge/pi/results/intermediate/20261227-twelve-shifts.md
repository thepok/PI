# The exact obstruction at twelve shifts

**Label** — `proof sketch`, conditional on the integer `experiment`
in [pi_thirteen_shift_audit.cpp](../../../../workflows/experiments/pi_thirteen_shift_audit.cpp) compiled with `-DTERMS=12` and
[pi_twelve_shift_residual.py](../../../../workflows/experiments/pi_twelve_shift_residual.py). Use $T,D,U,K$ from the [thirteen-shift note](20261227-thirteen-shifts.md).

For an irrational $x$, a fixed open interval disjoint from $U$ can be
hit by sums modulo one of **twelve** shifts with arbitrarily large
cutoff and minimum spacing, except precisely when
$$
 x=p+s\sum_j10^{-m_j}+r,\qquad
 p\in\{0,1/3,2/3\},\quad s\in\{-1,1\},\quad
 r\in\mathbf Z[1/10],\qquad m_{j+1}-m_j\longrightarrow\infty ,
$$
where $m_j$ are strictly increasing positive integers. Equivalently a
single open decimal cell of some depth suffices in the nonexceptional
case. With the gap allowed to vary, twelve shifts escape $U$ for
**every** irrational. This leaves the nine-shift question for $\pi$
open.

The exceptional examples miss every fixed gap by the endpoint argument
in the thirteen-shift note. Translation by $p$ leaves twelve-term sums
unchanged modulo one, finite decimal corrections disappear and reflection
preserves the set of gaps.

## A rescaling test

For $0<|\epsilon|\le10^{-6}$, at least one of the ten numbers
$w=j/10^6$ with
$$
 j\in\{6411,1191,471,20028,1056,228,37011,255,9111,1119\}
$$
satisfies $w(1+\epsilon)\notin U$. Each has digit sum twelve.

Here are the details of the integer test. Write
$\epsilon=s\delta10^{-n}$, $s=\pm1$, $n\ge6$ and
$1/10\le\delta\le1$. For $6\le n\le13$ split $\delta$ into
$[i,i+1]/1000$, $100\le i<1000$. On each interval the script finds
a single $w$ that works throughout. For each sign and each multiplier
$h$, take the image $v=w(1+\epsilon)$ or $v=1-w(1+\epsilon)$
and try every branch $(r+v)/h$, $0\le r<h$. Divide both endpoints
of this last interval until a common digit violates the adjacent sum
bound, or even the smaller next digit would violate it. If the two
digits first differ without that violation, or forty digits do not
suffice, the branch is conservatively retained. The successful $w$
has no retained branch. Canonical decimal expansions suffice because
$D$ forbids a tail of nines.

For larger $n$, the first six digits of $v$ do not depend on $n$.
Then come $n-6$ zeros or nines and a tail $w\delta$ or $1-w\delta$.
In division by $h$, the state is the previous output digit and the
remainder. The script checks every state after seven identical inputs
of 0 or 9. It has failed or is fixed by further copies of that input.
Thus increasing $n$ beyond thirteen cannot restore any failed branch.
This proves the test for the full range of scales.

## The only possible branch

Assume no fixed open decimal cell works. Then every sum of twelve
points in $K$ lies in $U$. Otherwise a neighborhood away from $U$
receives arbitrarily late and spaced approximations. All actual approximations
are irrational, so one of finitely many sufficiently fine open decimal
cells disjoint from $U$ would recur, even at a terminating limit.
Also all sufficiently late and spaced actual sums avoid all eight-digit holes simultaneously, by
finiteness. Use the same grid and path calculation as for thirteen,
replacing the count by twelve throughout. In particular $130$ in
the coefficient $A$ becomes $120$. At least three common terms
remain in every projected grid. Do not use the special 148 test.

| Test | Surviving intervals |
|---|---:|
| Grid, depth eight | 10,472,659 |
| Grid, depth nine | 14,529,058 |
| Digit pairs, depth nine | 53,531 |
| Digit pairs, depth ten | 22,991 |
| Two extendible units digits | 52 |

Every remaining interval lies within $10^{-6}$ of $p=0$ or $1/3$,
after the initial reflection. For $C=(10^7-1)p$ the script checks
every surviving path code whose units digit differs from that of $C$.
Each equals $C\pm1\bmod10^7$. At least one of the two paths has
this property. Translating $x$ by $-p$ and reflecting if necessary,
its points are now
$$
  (1+\epsilon)10^{-k}\bmod1,\qquad 1\le k\le7,
  \qquad |\epsilon|\le10^{-6},
$$
where $\epsilon=\pm(z-p)$ with the sign chosen to normalize the
code. These operations preserve the assumed failure. The digits of
any $w$ above give multiplicities on the first six points. Their sum
is $w(1+\epsilon)$, so the rescaling test forces $\epsilon=0$.
In these coordinates $K$ contains $0$ and all seven indicated powers.

## From the branch to the whole tail

Hold one sufficiently late actual shift $y$ fixed. The remaining
eleven terms may approximate any sum of eleven of the powers and
zeros, with any required spacings. Thus for every $0\le j<10^7$ of
digit sum at most eleven, the eight-digit cell containing
$y+j/10^7\bmod1$ is allowed. There is no endpoint ambiguity since
$y$ is irrational. In the script `tail_cells` tests all 31,768 offsets
against the eight-digit mask. The loop permutes the offsets by an
invertible step since $\gcd(65537,31768)=1$. It leaves 25 possible cells for $y$,
each having at most one 1 among its first seven digits and all other
digits there zero. Consequently the entire late decimal is binary
with successive ones at least seven places apart.

If the gaps do not tend to infinity, some fixed gap recurs infinitely
often. Take a limiting tail starting with the first 1 of such a pair,
retaining also its five preceding zeros. Explicitly, by compactness
there are points of $K$ of the form
$(1+\epsilon)10^{-k}$ for $1\le k\le6$ from those six consecutive
starts. Here $0<\epsilon\le10^{-7}/(1-10^{-7})<10^{-6}$ since
the second 1 has a fixed position and later ones are at least seven
apart. This contradicts the same rescaling test. Undoing the
normalizations gives exactly the claimed form.

## Escape when the interval may change

In the normalized exceptional case take a sufficiently late actual
shift $0<y<10^{-20}$. The eleven limit terms may contribute
$0.0000019$ using ten powers and a zero. The first twenty digits of
$y+0.0000019$ leave only the signed multipliers $3,9,-9$ in the
division test, as checked by the script. Through the later isolated
ones, the division remainder changes by $1$ modulo $h$, or by $-1$
for the reflected input, and is fixed between them since $h\mid9$.
All residues therefore occur on arbitrarily long constant runs.
Remainder $h-1$ gives two consecutive output digits at least six.
Hence this sum is outside $U$. Since $U$ is closed, approximating the
eleven limit terms by arbitrarily late and spaced actual shifts
preserves the escape.
