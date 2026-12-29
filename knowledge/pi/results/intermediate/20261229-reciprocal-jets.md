# The asymmetric jet bound for the reciprocal of π

**Label** — proof sketch conditional on [Anderson v1.0, Lemma 3](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=3).
Logs without subscripts are natural. The first $N$ fractional digits of $1/\pi$ have
$$
                     \gg (\log N)^{3/2}/\sqrt{\log\log N}
$$
adjacent changes, uniformly over integer bases $b\ge2$. The same
holds for each fixed rational affine image of $1/\pi$ of nonzero
slope, with constants allowed to depend on the image. This is a
single-stream bound, independent of how often the digits of $\pi$
change. We also obtain a short-window estimate with independent
cofactors.

For a reciprocal approximation it is the **numerator** of the
approximation to $\pi$ that is divisible by the base power.
The arithmetic row expansion of [asymmetric jets](20261229-asymmetric-jets.md)
would put the large common factor on the wrong side of the
binomial expansion. Here we expand the translated powers in the
opposite direction. The resulting vectors have labels $(r,s)$,
with no centre index. The simplification uses the common value
$e^{2j\mathrm i\pi}=1$. We also change the weight ratio to
$w_0/K=256$ and keep $v_0$ large.

## Exceptional denominators

For a large integer $d$, $0\le\delta\le1$, $\nu=1+\delta+1/d$,
call a written denominator exceptional if
$$
 Q=c b^e\ge2,\quad e\ge0,\quad c\ge1,\quad c\le Q^\delta,
 \qquad \|Q/\pi\|\le Q^{1-\nu}
$$
with $c,e$ integers. The number of dyadic $P\ge1$ admitting
such a denominator with $P\le\log_b Q\le4P$ is
$$
                 O(d^2(1+\delta\log d)\log d).                  \tag{1}
$$
In particular this is $O(d^2\log d)$ for $\delta\le1/\log d$.
Constants are absolute.

Set
$$
 m=\lceil C d^2(1+\delta\log d)\rceil,\quad
 K=\lfloor e^{m/(4d)}\rfloor,\quad w_0=256K,\quad
 v_0=\lfloor m/(10d)\rfloor,\quad \sigma=1/(20(m+1)).
$$
Take $C=10000$ and $\theta$ rational with
$\theta^m=(1+o_d(1))v_0/(2K w_0)$. All estimates in $d$
are uniform in $\delta$. We have $1-\theta\sim1/(2d)$,
$K(1+3\sigma)^{m+1}(w_0/v_0)\theta^m\to e^{3/20}/2$ and
$K(1+3\sigma)^m\theta^m=o(1)$, as required in Lemma 3.

Suppose there are $m$ exceptional $Q_i$ with $u_i=\log_b Q_i$,
$u_1\ge10R w_0d^{10}$ and $u_{i+1}\ge10R u_i$ where
$R=2m(m+2)/(\sigma\theta)$. Put $w_i=\lceil\log Q_i\rceil$
and take $P_i$ nearest to $Q_i/\pi$. Then
$$
 Q_i/4\le P_i\le Q_i,\qquad
 |Q_i/P_i-\pi|\le4\pi Q_i^{-\nu}.
$$
With $\gamma=2\mathrm i$, apply Lemma 3 at the $K$ centres
$(1,(j\gamma Q_i/P_i)_i)$, $0\le j<K$. The weights are
separated as required, and every positive coordinate distinguishes
the centres. This gives a nonzero minor $\Delta$ using all $M$
jet rows at arbitrarily large admissible $H$. Renaming the jet
variables $U_i$, its entries are
$$
 [t^sU^\beta]\,(1+t)^h\prod_i
    (j\gamma Q_i/P_i+\log(1+t)+U_i)^{\alpha_i}.
$$
Rows satisfy $v_0s+w\cdot\beta/\theta<H$ and columns
$w_0h+w\cdot\alpha\le H$. As in asymmetric jets, with $H$
tending to infinity at fixed tuple,
$$
 M\sim\frac{K\theta^m H^{m+1}}{v_0(m+1)!\prod_i w_i},\qquad
 Z:=\frac{\sum_{\rm rows}w\cdot\beta}{MH}
      =\frac{m\theta}{m+2}+o_H(1),\qquad
 \frac{\sum_{\rm rows}v_0s}{MH}=\frac1{m+2}+o_H(1),
 \qquad w_0\sum_{\rm cols}h\le\frac{3MH}{m+2}.
$$
The last estimate uses positivity and sums over all available
columns. For $r$ a nonnegative integer vector and $l$ a nonnegative
integer, $M$ distinct labels $(r,l)$ of score $w\cdot r+a l$
have total score at least $(B_a(m+1)/(m+2)-o_H(1))MH$, where
$$
                 B_a=(a K\theta^m/v_0)^{1/(m+1)}.
$$
This follows by integrating the smallest scores in the simplex.

## Arithmetic bound

Use the logarithms $G_i$ truncated through
$\lceil w_i/(\theta v_0)\rceil-1$. The discarded tails have
weighted order at least $w_i/\theta$, giving a triangular
translation in $U_i$ with diagonal one on the retained rows.
As in asymmetric jets the clearing integer
$$
 L=\prod_i\operatorname{lcm}(1,\ldots,\lceil w_i/(\theta v_0)\rceil-1)
              ^{\sum_{\rm cols}\alpha_i-\sum_{\rm rows}\beta_i}
$$
has nonnegative exponents by matching, and
$\log L/(MH)\le4(1-Z)/(\theta v_0)\le30/m+o_H(1)$
for large $d,H$.

Multiply columns by $P^\alpha$ and divide rows by $P^\beta$.
Expand each row with labels $(r,s)$, $r\ge\beta$. Its scalar is
$$
             \binom r\beta\prod_i(j\gamma Q_i)^{r_i-\beta_i},
$$
and its vector entry at $(h,\alpha)$ is
$$
 \binom\alpha r P^{\alpha-r}
 [t^s]\,(1+t)^h\prod_i G_i(t)^{\alpha_i-r_i}
$$
for $r\le\alpha$, zero otherwise. The vector is independent of
$j,\beta$. Thus surviving terms use distinct labels $(r,s)$.
In each column matching the exponents on the logarithms sum in
coordinate $i$ to $\sum\alpha_i-\sum r_i\le\sum\alpha_i-\sum\beta_i$.
Hence $L$ clears every matched product in the vector determinant expansion, leaving the full factor
$b^{\sum e\cdot(r-\beta)}$ from the scalars.

Since $e_i\log b\ge(1-\delta)(w_i-1)$, the score estimate at
$a=v_0$ and the mean of $v_0s$ show that the logarithm of this
common factor divided by $MH$ is at least
$$
 (1-\delta)(B_{v_0}-Z-2/(m+2)-1/\min w_i)-o_H(1).
$$
Take the minimum over surviving terms and use that a nonzero
Gaussian integer has modulus at least one. Undoing the scalings
costs at most $1-Z+(1+\log4)/\min w_i$ in normalized logarithms,
since $w_i-1-\log4\le\log P_i\le w_i$. Consequently
$$
 \frac{\log|\Delta|}{MH}
 \ge (1-\delta)B_{v_0}+\delta\theta-1-36/m-o_H(1).           \tag{2}
$$

## Analytic bound

Return to exact logarithms and substitute $t=e^z-1$, unipotent
on the retained rows. With $\zeta_j=j\gamma\pi+z$ we have
$e^{\zeta_j}=1+t$ and the shifted coordinate is
$\zeta_j+\epsilon_{ji}+U_i$,
$|\epsilon_{ji}|\le8\pi K e^{\nu-\nu w_i}$.
Use $S=w_0$ and labels $(r,p)$ as in the analytic expansion of
asymmetric jets. The vector entry for $r\le\alpha$ is
$$
 S^p[\zeta^p]\binom\alpha r e^{h\zeta}\zeta^{|\alpha|-|r|},
$$
zero otherwise. The scalar is
$\binom r\beta\prod_i\epsilon_{ji}^{r_i-\beta_i}
 [z^s]\,(\zeta_j/S)^p$.
On $|z|=1$ we have $\log(S/(1+2\pi K))>\nu+1$
for large $d$. Thus the scalar is bounded by
$$
 \exp\{-\nu(w\cdot r+p-w\cdot\beta)-p+
          O(H(1+\log K)/\min w_i)\}.
$$
The analytic score now uses $a=1$. The vector entry has bound
$\exp(Sh+H\log(2S)/\min w_i)$ by Cauchy on $|\zeta|=S$.
The $Sh$ sum costs at most $3MH/(m+2)$ and the errors involving
$1/\min w_i$ are $o_d(1/m)$ after normalization. Distinct labels
are necessary, $e^{-p}$ is summable, the $r$ count is polynomial
in $H$ at fixed tuple, and $\log(M!)=o_H(MH)$. Hence
$$
 \frac{\log|\Delta|}{MH}\le-\nu(B_1-\theta)+7/m+o_H(1).      \tag{3}
$$

## Gap and consequences

We have $(B_{v_0}B_1)^{m+1}=(1+o_d(1))\theta^m/512$.
Thus $B_{v_0}B_1-\theta\ge-8/m$ for large $d$. Also
$1-B_{v_0}\sim1/(4d)$, $(1+1/d)B_1-1\sim3/(4d)$ and
$0\le B_{v_0}-B_1\le2\log d/m$ since
$\log v_0\le(1+o_d(1))\log d$.
The gap before errors in (2) and (3) is
$$
 (1-B_{v_0})((1+1/d)B_1-1)
 +(1+1/d)(B_{v_0}B_1-\theta)+\delta(B_1-B_{v_0})
 \ge \frac{3/16+o_d(1)}{d^2}-\frac{10+2\delta\log d}{m}.
$$
This excludes the tuple. Greedy selection covers the exceptional
$u$ above the cutoff by fewer than $m$ intervals $[u,10Ru)$.
Their cost is $O(m\log d)$ dyadic bands, and the initial cutoff
has logarithm $O(m/d+\log d)$. This proves (1).

For $y=(A/\pi+B)/F$ with fixed integers $A\ne0,B$ and $F\ge1$,
use $\delta=1/d$, $Q=|A|(b-1)b^j$. A constant run in $y$
from position $j$ through $T-1$ (zero-based) implies
$$
 \|Q/\pi\|\le F(b-1)b^{j-T}.
$$
For $j\ge\sqrt N$, $d=\lfloor c_0\sqrt{\log N/\log\log N}\rfloor$,
we have $|A|(b-1)\le Q^{1/d}$ uniformly in $b$.
If $T-j\ge 3j/d$ the right side is at most $Q^{-2/d}$
for large $N$. The exceptional $\log_b Q$ lie in
$O(d^2\log d)$ dyadic bands. Their corresponding $j$ in
$[\sqrt N,N)$ have total harmonic weight below $(\log N)/8$
when $c_0$ is small, since $\log_b Q-j$ is bounded.
All other positions in this interval contribute $\gg\log N$,
at most $O(1/d)$ per run, giving the asserted change bound.

For fixed $\epsilon>0$ the [short digit window](20261228-mask-bases.md#a-short-digit-window)
also holds for $1/\pi$ with $O_\epsilon(h^2\log h)$ bands.
Use its grid $u\le n/i\le(1+\epsilon/10)u$,
$v=(1+\epsilon/10)u/2$, $\delta=v/(1+v)$,
$d=\lceil A_\epsilon/u\rceil$ with $A_\epsilon$ large.
Then $\delta d=O_\epsilon(1)$, and (1) costs $O_\epsilon(d^2\log d)$.
Summing the geometric costs gives the claim, including the ensuing
raw Hankel rank statement for fixed base.

A general rational pole $a\ne0$ in $1/(\pi-a)$ is outside this
proof. The centre has a further term $j\gamma a$ inside the Taylor
vector in the arithmetic expansion. Dropping the centre index from
the labels is no longer justified.

### Why a low-weight extra coordinate fails

A tempting way to remove the rational shift is to add one
positive coordinate $X_*$ of weight $w_*\ll\min w_i$ at centre
$j\gamma t_0$, where $t_0$ is a small-height rational approximation
to $\pi$. Put the $i$th centre at $j\gamma(a+Q_i/P_i)$.
Use the column variable $X_i'=X_i-(a/t_0)X_*$. This triangular
change respects the column degree and removes $a$ from the
constant term. It fails on the jet rows.

For example take $j=1$ and the rows of evaluation and
$\partial_{U_*}$, with the columns $X_*,P_iX_i'$. Their determinant is
$$
     \det\begin{pmatrix}\gamma t_0&\gamma Q_i\\
                   1&-(a/t_0)P_i\end{pmatrix}
                    =-\gamma(aP_i+Q_i).
$$
There need not be a factor $b^{e_i}$ when $a\ne0$.
The derivative can consume a heavy power without yielding any
$Q_i$. It can do this $\lfloor H/w_i\rfloor$ times on a single
column power of that degree while costing the row only
$O(H w_*/(\theta w_i))$. Changing $U_i$ to
$U_i-(a/t_0)U_*$ does not preserve the retained jets, since
it decreases weight. This invalidates the proposed termwise
divisibility argument, without excluding cancellation in full minors.

## The two poles together

Use the notation of [reciprocal changes](20261229-reciprocal-changes.md#uniform-form)
for $X,H,L,P,W,\theta,\rho$ and good intervals, at any fixed base
$b$. The letter $\theta$ here is unrelated to the jet parameter.
Among the poles $0$ and $\infty$, at least one has
$$
                 \gg H^{5/2}/(\log H)^{3/2}
$$
disjoint good intervals on every sufficiently large prefix, with
the witnesses simultaneous over the allowed rational maps of that
pole as in the definition there. In particular at least one of $\pi$
and $1/\pi$ has that many adjacent changes. This improves the
earlier two-pole count of $\omega(H^2/\log H)$ but does not choose
one pole independently of $X$. There is no improvement here for
two arbitrary poles.

Here are the changes needed in that proof. Fix $\rho<\sigma<1$.
Take $h$ dyadic of order $\kappa\sqrt{H/\log H}$ for sufficiently
small fixed $\kappa>0$. Suppose both poles have fewer than
$c hH^2/L$ disjoint good intervals, for a sufficiently small $c>0$.
Use $x=\pi,y=1/\pi$ as representatives in
[the signed series construction](20261229-reciprocal-changes.md#a-single-signed-series-for-each-map).
The same multiplier products $M_z$ have $\log_b M_z=o(W)$.
The union of signed sites through the indicated middle range is
covered by $F=O(c hH^2/L)$ intervals of length $W$.

In the dyadic range $X^\sigma\le N\le X/16$, discard every band
with an exception for either $z$ at $d=32h$, $\delta=1/d$,
using (1) here and
[the independent cofactor bound](20261229-asymmetric-jets.md#independent-cofactors-of-relative-log-size-at-most-a-constant-over-d).
These cost $O(h^2\log h)$ bands together, leaving $\gg_\sigma H$.
In each remaining band $(N,2N]$ cut into $h$ equal tiles, each
stream has a site in the first and last third of every tile.
Indeed a site-free segment of $\ell\ge N/(4h)$ consecutive indices
starting at $i+1$ gives
$$
      \|M_z b^i z\|\le b^{-\ell}/2
      \le (M_z b^i)^{-2/d}.
$$
The first inequality follows by iterating the signed-error
recursion with zero coefficients. But $N\le i\le2N$,
$\log_b M_z=o(W)=o(N/h)$, so $Q=M_z b^i$ satisfies
$N\le\log_b Q\le4N$ and $M_z\le Q^{1/d}$, a contradiction.

The large and small site selections still work since
$hF=O(H^3/(\log H)^2)$, hence $F(W+N/H^4)=o(N/h)$ uniformly.
Retaining the most frequent of the four colors leaves
$\gg_\sigma hH$ tiles. Nearby bands cost $O(h^2HL)$ pairs,
so there are still $\gg_\sigma h^2H^2$ candidates.
In the [two exclusion counts](20261229-reciprocal-changes.md#counting-exclusions-with-long-clusters)
each block of $L$ scales still has at most $hL$ choices for
either selected site, and the interval-pair bound there uses
only the preceding gaps, independently of $h$. Thus the total
loss is $O(hLF)=O(c h^2H^2)$. Choosing $c$ small leaves a pair,
which gives the same [nonzero residue of modulus below one](20261229-reciprocal-changes.md#the-exact-reciprocal-obstruction)
from $xy=1$. This proves the claimed alternative.
