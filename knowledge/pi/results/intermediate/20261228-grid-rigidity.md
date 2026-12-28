# Rigidity of simultaneous Salikhov grids

**Label** — `proof sketch`. Use $g_n=F_nu_n$ from the
[coefficient formula](20261228-denominator-sieve.md#the-coefficient-and-the-lists).
It uses no digits of $\pi$, no integral numerator and no choice of
integer nearest to a multiple of $\pi$. Write $\|\cdot\|$ for
distance to the nearest integer.

For all sufficiently large $N$ and **every** $x\in[3,4]$,
$$
  \max_{N\le n\le20N}\|g_n x/8\|\le N^{-18}
              \quad\Longrightarrow\quad
                     |x-\pi|<10^{-88N}.                             \tag{1}
$$
In the other direction the test accepts the whole interval
$|x-\pi|\le10^{-90N}$. Consequently the only fixed real in
$[3,4]$ that passes at arbitrarily late scales is $\pi$.
There is no uniform onset asserted for rejection of all other
fixed reals. At each sufficiently large finite scale many reals pass.

More generally, on any fixed bounded real interval the same
test localizes $x$ to within $10^{-88N}$ of an integer multiple
of $\pi$. Replacing $g_n/8$ by $g_n$ gives precisely multiples
of $\pi/8$ in this statement. All these multiples pass eventually
with the respective convention.

## Why approximate hits obey an exact recurrence

Write $g_n=w_n b_n$ and $R_n=-w_n a_n$ as in the
[numerator gcd calculation](20261228-salikhov-gcd.md). Let
$r_n\in8\mathbb Z$ satisfy $|r_n-xg_n|\le 8N^{-18}$ throughout
the interval. For the unscaled variant take $r_n\in\mathbb Z$.
The [asymptotics](20261228-denominator-sieve.md#why-these-are-denominators-for-actual-pi)
give, eventually,
$$
 10^{4.44n}<g_n<10^{4.45n},\qquad
 |R_n-\pi g_n|<10^{-1.42n}.                                       \tag{2}
$$

Write $w_{n+1}/w_n=U_n/V_n$ in lowest terms, positive.
Directly from the lcm and prime selection,
$$
 U_n\mid(4n+1)(4n+3)(3n+1)(3n+2),\qquad V_n\mid32(2n+1).
$$
Indeed the two odd slots cover all odd contributions to
$D_{n+1}/D_n$, and at most one factor of two occurs, absorbed
by the power of two in the normalization. For a selected prime
$p>5$, crossing the lower fractional boundary requires $p\mid2n+1$.
Crossing the upper one requires $p\mid3n+1$ or $p\mid3n+2$.
A wrap is outside the selection at both ends. The moving cutoff
can remove a prime only at $p^2=3n+1$, since $p^2\equiv1\bmod3$.

Use the [recurrence coefficients](20261228-salikhov-gcd.md#propagating-through-the-quartic)
$T_0,\ldots,T_3$ and put $z_n=r_n/w_n$. Then
$$
      w_n U_n U_{n+1}\sum_{j=0}^3 T_j(n) z_{n+j}
$$
is integral wherever the four indices are in the interval.
Indeed the coefficients of $r_n,\ldots,r_{n+3}$ are respectively
$$
 T_0 U_nU_{n+1},\quad T_1 V_nU_{n+1},\quad T_2 V_nV_{n+1},
 \quad (T_3/U_{n+2}) V_nV_{n+1}V_{n+2},
$$
where $U_{n+2}$ divides the four corresponding linear factors
of $T_3(n)$. They are $O(N^{17})$ since the $T_j$ have degree
nine. Replacing $r$ by $xg$ gives zero by the recurrence on $b$.
Thus the integer is $O(N^{-1})$ and vanishes for large $N$.
This proves the same exact recurrence for $z$.

## Three solutions collapse to two

Write $W_n=\det[a,b,z]_{n:n+2}$, taking these columns on three
consecutive rows. The recurrence is invertible. If the determinant
does not vanish, $W_{n+1}/W_n=-T_0(n)/T_3(n)$. The quartics
$Q(n+1)/Q(n)$ telescope. In the two-adic valuation this gives
$$
 v_2(W_m/W_N)=9(m-N)+O(\log N),\qquad N\le m\le20N-2 .
$$
Indeed the constant ratio contributes 10 per step. The numerator
has two further factors $n+1,n+2$ and the denominator three
factors $3n+7,3n+8,n+3$. For each of these linear factors the
sum of valuations is the interval length up to $O(\log N)$,
by counting the single residue class at each power of two.
The remaining linear factors are odd.

Now $H_n=\det[R,g,r]_{n:n+2}=-w_nw_{n+1}w_{n+2}W_n$.
Since $v_2(w_n)=-4.5n+O(\log n)$, the change in $v_2(H_n)$
is $-4.5(m-N)+O(\log N)$. But $4^{m+2}H_m$ is integral because
only the middle column can have a denominator. Thus
$$
 v_2(H_N)\ge 2.5m-4.5N-O(\log N).
$$
For $m=20N-2$ this exceeds $40N$ eventually. Subtracting $\pi g$
and $xg$ from the outer columns and using (2) gives
$|H_N|\le 10^{3.1N}$. A nonzero dyadic rational $H$ satisfies
$2^{v_2(H)}\le|H|$. This contradiction proves $W_N=0$.

The sequences $a,b$ are independent even on the first three
rows since the recurrence is invertible back to index zero
and $a_0=0$, $b_0=1/4$, $a_1\ne0$. Thus $r=cR+dg$ throughout
the interval with rational $c,d$.

## Removing the last ambiguity

Take independent rows $i,j$ among the first three, and set
$\Delta=\det(R,g)$, $C=\det(r,g)$, $E=\det(R,r)$ on these rows.
Then $\Delta r_m=C R_m+E g_m$ everywhere, with
$v_2(\Delta),v_2(C)\ge-2(N+2)$ (using $v_2(0)=+\infty$).
Let $m$ be the largest power of two at most $20N$, hence $m>10N$.
The [multiplier congruence](20260906-salikhov-mod5-support.md#multiplier-cancellation-removed-on-an-explicit-family)
gives $v_2(q_m)=2$ for these $m$, so
$v_2(g_m)=-2m+O(\log N)$. Integrality of $r_m,R_m$ gives
$$
              v_2(E)\ge2m-2N-O(\log N).
$$
On the other hand $E$ is an integer and $|E|\le10^{4.5N}$
by substituting $R=\pi g+O(1)$ and $r=xg+O(1)$ in its two rows.
The terms involving two copies of $g$ cancel. Thus $E=0$,
$d=0$, and $r=cR$.

By [the gcd theorem](20261228-salikhov-gcd.md), $c$ is integral
when $8\mid r_n$ throughout, and $8c$ is integral in the unscaled
variant. In both cases $c$ is bounded by the initial row and (2).
At index $20N$,
$$
 |x-c\pi|\le (8N^{-18}+|c|10^{-1.42\cdot20N})/g_{20N}<10^{-88N}.
$$
Only $c=1$ remains for the scaled test in $[3,4]$. Conversely,
(2) and $8\mid R_n$ show that the claimed neighborhoods pass,
using $g_n<10^{89N}$ throughout. This proves (1).

## What this separates

Every fixed replacement real in $[3,4]$ different from $\pi$
eventually fails this test, even if it shares a long decimal
prefix with $\pi$ and has the same irrationality exponent.
For a separate example with large irrationality exponent,
$x=3+\sum_{j\ge0}10^{-2\cdot4^j}$ is below $3.02$,
so is rejected. The result uses one fixed sequence of denominators
and requires the same real to fit every grid in a long interval.
It cannot be deduced from a count of the good denominators at one
index.

The estimate is neutral as to which decimal cell contains $\pi$.
In particular it gives no contradiction if $\pi$ itself has a
tail avoiding a word. It supplies neither a lower bound for
recurrence of any specified digit nor V1.

## Exact finite instance

**Label** — `experiment`. Run
`python workflows/experiments/pi_grid_rigidity.py`.
Take $N=100$ and replace $N^{-18}=10^{-36}$ by the **stricter**
tolerance $1/T=10^{-80}$. This is a separate finite check.
It uses no unquantified asymptotic threshold.

For each recurrence row the sum of absolute weights times $8/T$
is less than one. The script verifies both exact solutions and
computes the valuation drop of $H$ using the first and last
weights in each row. A nonzero $H_{100}$ would have valuation at
least 4538. Its absolute value is smaller than $2^{4538}$ by
subtracting $xg$ from the last column and bounding the six products
by $8\max R_i\max g_i/T$ each on the first three rows.
On rows 100 and 101 the second determinant would have valuation
at least 1832 by the row at $m=1024$. But
$|E|\le 4|\Delta|+8(R_{100}+R_{101})/T<2^{1832}$.
The exact gcd and the first row force $c=1$.

A separate fixed-point Machin enclosure verifies that $\pi$ passes
all 1901 grids. The last grid now bounds the distance of *any*
passing $x\in[3,4]$ from $\pi$ by $16/(Tg_{2000})<10^{-8800}$.
The enclosure enlarged by this margin lies inside one decimal cell
of depth 8790. A control that keeps the first 8000 fractional
digits of $\pi$, then places ones at square positions in the new
tail and zeros elsewhere, fails at index 1782. The check includes
the error of truncating the control. This shows separation at one
scale. The control eventually has just three pairs. No assertion
about later positions in $\pi$ follows from the finite calculation.
