# Short factors averaged over the lengths of maximal matches

**Label — proof sketch** with a rational finite check. The result assumes the interpolation input of
[asymmetric jets](20261229-asymmetric-jets.md#independent-cofactors-of-relative-log-size-at-most-a-constant-over-d).
For an interval $I$ of fractional digits of $z=\pi$ or $z=1/\pi$ write $p_I(n)$ for
the number of length-$n$ factors wholly inside $I$, identifying words
up to invertible real affine changes of their digits. The base is
any integer $b\ge2$.

For each fixed $\epsilon>0$ take $C$ sufficiently large. Except for
$O_{C,\epsilon}(h^2\log h)$ dyadic bands $I=[P,2P)$, we have
for $h$ sufficiently large and $U=\lceil P/h\rceil$
$$
 \frac{1}{\log C}\sum_{U\le n\le CU}
       \min\left(3,\frac{p_I(n)}n\right)\frac1n
                       \ge 2.0865-\epsilon.                    \tag{1}
$$
In particular for a positive fraction in logarithmic measure the
ratio is at least **2.08** for sufficiently small $\epsilon$. The earlier
[weighted first-return estimate](20261229-weighted-returns.md)
gives $2.025-o(1)$ at each length. Here we retain how each individual
match shrinks as the reading length increases. The improvement concerns an average
and leaves the worst individual length open. The two numbers may
achieve the improved ratio at different lengths.

For a prefix formulation fix the base and let
$H(n)=\sqrt{\log n/\log\log n}$. For a set of lengths of positive
lower logarithmic density there is a dyadic band
$[P,2P)\subset [a nH(n),nH(n)]$ with $a>0$ fixed, in which
at least $(2.08-3\tau)n$ classes survive **every** deletion of
up to a fraction $\tau$ of the admissible starts, simultaneously
for $0\le\tau\le1$. In particular the positions are far out
within this prefix, beyond any fixed multiple of $n$.
Indeed take $J=\lfloor\log_2 X\rfloor$,
$h=\lfloor c\sqrt{J/\log J}\rfloor$ for sufficiently small fixed
$c>0$. At least $J/4$ indices $J/2\le j\le J-1$, $P=2^j$, work,
and $2P\le UH(U)$ there. Uniformly for $U\le n\le CU$,
$nH(n)=O_{C,c}(P)$, so a fixed $a>0$ works.
The ranges $[U,CU]$ lie below $X$ for large $X$ and overlap
at most $O_C(1)$ times. A superlinear rate remains open.

## Uniform restriction on matches

Fix a small $\eta>0$, set $E=\lceil\eta U\rceil$ and take $h$
large compared with $C$. Discard the first $O_{C,\eta}(\log h)$
bands to have $U$ sufficiently large. We may require that any
affine match wholly inside $I$ at any lag $1\le d\le3CU$ has
length at most $d+E-2$. Indeed a match of length $d+E-1$ at start
$i$ gives, by the
[affine multiplier](20261228-short-complexity.md#simultaneous-restriction-on-squares-and-affine-matches),
an integer $1\le c\le b^{d+3}$ with
$\|cb^i z\|\le b^{4-d-E}$. Use the common exceptional set of
asymmetric jets with parameter $D=\lceil8h/\eta\rceil$ in place
of its $d$, denominator $Q=cb^i$, and $\delta=\log_Q c$.
Here $D\delta=O_{C,\eta}(1)$ and $P\le\log_b Q\le3P$, so the
upper bound is at most $Q^{-\delta-1/D}$ for large $U$. This
costs $O_{C,\eta}(h^2\log h)$ bands. In particular constant
stretches have length at most $E$.

For $z=1/\pi$ use instead (1) of
[reciprocal jets](20261229-reciprocal-jets.md#exceptional-denominators).
The affine multiplier calculation only uses digit equality under an
affine map. To cover the same range of $\delta$, round it up in steps
of $1/(2D)$ and use $2D$ in the reciprocal estimate. This preserves
both inequalities and takes only $O_{C,\eta}(1)$ applications with
rounded parameter $O_{C,\eta}(1/D)$. Thus the union of the exceptions
for both numbers has the indicated order.

## Counting first returns and all matches together

Set $n=s+E$ with integral $U\le s\le CU$, and $M=P-n+1$.
For each admissible start take the first return to its affine
class on the right, capped at $3s$ and using $3s$ if needed.
Write the result as $s(1+x_t)$, $0\le x_t\le2$, and put
$S=\sum_t(x_t-1)$ and $B=M/s+s$. Telescoping within each class
gives
$$
          (M+3s)p_I(n)\ge s(2M+S).                              \tag{2}
$$
We will prove (1) even with $p_I(n)$ replaced throughout by
$s(2M+S)/(M+3s)$. Discarding $\tau M$ starts costs at most
$3s\tau M/(M+3s)\le3\tau n$ in this lower bound, since the
original capped distances for surviving starts in any one class
still sum to at most $M+3s$. This gives the deletion assertion.

Count **all** affine matches at lags $s\le d\le3s$, with
$x=d/s-1$. Group them by maximal exact matches for the same
map at that lag. If the matching letters span length $R$, put
$L=R+1-E\le d$. This match supplies precisely $L-s$ starts when
$L>s$. The maximal matches at fixed $d$ are fixed independently
of $s$. Indeed an overlap longer than $E$ is nonconstant and
determines the affine map uniquely. Thus all starts counted here
belong to unique maximal matches at their respective lags.

Use
$$
 g(x)=\max(0,\min(7x/12,1-x))-
        \mathbf1_{1/2<x\le2/3}\frac{(x-1/2)^2}{2x},
$$
where the last term is zero at zero. Write $\sum_*$ for the
maximal matches with $s\le d\le3s$ and $L>s$. Then
$$
 \begin{split}
 S&\ge\sum_* (L-s)g(x)-O(B),\\
 S&\ge M-\sum_* (L-s)(2-x).                                    \tag{3}
 \end{split}
$$
The first is inequality (1) of
[weighted returns](20261229-weighted-returns.md), whose proof only
needs the match-length restriction above. For clarity, two distinct
matching distances at starts $t,t'$ satisfy
$|t-t'|+|d-d'|\ge s$ by comparing their two target words on the
common source overlap. Thus each match at $x<1$ is a first return,
and $g$ vanishes for $x\ge1$. The second inequality charges all
matches in place of just first returns.

For $c=7/8,11/8,3/2$, set $I_c=\mathbf1_{|x-c|<1/2}$ and
$$
 A_c(s)=\sum_* I_c\big[L-s+s(1-2|x-c|)\big]\le M+O(B).         \tag{4}
$$
This is the occupancy argument before replacing run lengths by
their upper bounds in (2) of weighted returns. Successive runs
have a gap of at least $s(1-|x-y|)-1$ by the spacing inequality,
also for equal lags because closer matches merge by nonconstant
overlap. Charge each side $s(1/2-|x-c|)$ to its run. End losses
are $O(s)$, and rounding costs $O(M/s+1)$ since any interval of
$s/3$ starts sees at most two lags in the indicated unit range
and at most one run at each.

## The length integral

Take weights $(w_{7/8},w_{11/8},w_{3/2})=(23,11/2,1)$ and define
$$
 q(x)=884g(x)-116(2-x)+\sum_c w_c I_c,
 \qquad r(x)=\sum_c w_c I_c(1-2|x-c|).
$$
Multiplying (3) by 884 and 116 and using (4) gives
$$
 1000S\ge86.5 M+\sum_*\big[(L-s)q(x)+sr(x)\big]-O(B).          \tag{5}
$$
For every $1/3\le\lambda\le1$ one has
$$
 \int_{1/3}^{\lambda}
     \left[(\lambda-u)\frac{q(1/u-1)}u+r(1/u-1)\right]du
                     \ge0 .                                   \tag{6}
$$
A short rational certificate follows below.

Sum (5) with weight $1/s$. For a maximal match with
$3U\le d\le CU$ the whole range $d/3\le s<L$ is included,
and if $L\ge d/3$ its contribution is $d$ times (6) at
$\lambda=L/d$, up to $O(1)$. This uses the Riemann sum at
$u=s/d$ for uniformly bounded piecewise smooth functions of
uniformly bounded variation. The number of such matches is
$O(P/U)$. In fact for $D\le d<2D$ and $L\ge d/3$, two different
maximal matches cannot have starts within $D/10$ and lags within
$D/10$. The source overlap would exceed $D/10+E+1$ for large
$U$, contradicting the match-length restriction at the lag
difference, or forcing the same map and a merger when the lags
agree. Thus there are $O(P/D)$ by partition into boxes, and a
geometric sum suffices.

Lags outside $[3U,CU]$ matter only for $s\in[U,3U]$ or
$s\in[CU/3,CU]$. They lose $O(P)$ in total, since at each start
there are at most three lags in $[s,3s]$ by spacing and $r\ge0$.
Consequently
$$
 \sum_{U\le s\le CU}\frac{S}{Ps}\ge
       0.0865\log C-O(1+C/h+(\log C)/U).
$$
All errors here have absolute implied constants. The lower bound
in (2) divided by $n$ lies between $2+S/P-O(E/s+s/P)$ and $3$,
since $|S|\le M$.
Changing the weight $1/s$ to $1/n$ and shifting the length
endpoints costs $O(\eta+1/U)$ for this capped statistic.
This proves (1), first taking $C$ large and then $h,U$ large.

## Exact check of (6)

On a cell $[j/T,(j+1)/T]$, the variable $x$ ranges from $l$
to $h$. The code bounds $g$ below using monotonicity of its
subtracted term up to $2/3$. It retains indicator contributions
only for whole cells, ignoring single endpoints of measure zero.
The integers $a,b$ bound $Qq/u,2TQr$ below throughout the cell.
In units of $2T^2Q$, preceding cells give a linear lower bound
$B+At$ at $\lambda=(j+t)/T$, $0\le t\le1$. The current cell
contributes at least $at^2+bt$. The update records the lower
bound at the next endpoint and its slope from the completed cells.

~~~python
assert __debug__
from fractions import Fraction as F

T, Q = 6000, 10**9
A = B = 0
for j in range(T//3, T):
    l, h = F(T, j+1)-1, F(T, j)-1
    g = max(0, min(7*l/12, 1-h))
    if h > F(1,2) and l <= F(2,3):
        v = min(h, F(2,3))
        g -= (v-F(1,2))**2/(2*v)
    q, r = 884*g-116*(2-l), 0
    for c, w in ((F(7,8),23), (F(11,8),F(11,2)), (F(3,2),1)):
        z = max(abs(l-c), abs(h-c))
        if z <= F(1,2):
            q += w
            r += w*(1-2*z)
    a = Q*q*T // (j+int(q >= 0))
    b = (2*T*Q*r) // 1
    assert min(B, B+A) + min(0, a) >= 0
    B += A+a+b
    A += 2*a
~~~
