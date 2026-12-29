# More digit changes from asymmetric jet weights

**Label** — proof sketch conditional on [Anderson, v1.0, Lemma 3,
pp. 3–5](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=3).
We adapt the [proof of Theorem 4](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=5)
of the [December 23 preprint](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits).
The interpolation lemma is an external input. The argument here
has no formal verification. Logs without subscripts are natural.
For $\pi$ the first $N$ fractional digits in **every integer base**
$b\ge2$ have
$$
          \gg (\log N)^{3/2}/\sqrt{\log\log N}
$$
adjacent changes, with absolute implied constant and threshold.
This replaces $\log\log N$ in the denominator of the cited
preprint by its square root. It does not give a new prescribed
digit or a lower rate on every individual dyadic band.

The [jet denominator note](20261229-jet-denominators.md) uses
$w_0=K$, $v_0=1$, and asks for further cancellation at finite
primes. Here $w_0/K$ is exponential in $d$ and $v_0$ is of order $d$.
The large outer Cauchy circle lets the Taylor index $p$ cost
**$v_0p$** in the analytic label count. This recovers the factor
$v_0$ in the row volume while the short jet cutoff keeps the elementary
denominator cost small. No cancellation in the reduced determinant
is assumed.

## Parameters and exceptional exponents

Let $d$ be a large integer and $\nu=1+1/d$. For any integer
$1\le D\le b$ call $n\ge1$ exceptional when
$\|D b^n\pi\|\le b^{-n/d}$. We exclude a tuple of $m$ exceptional
exponents $n_i$ satisfying the separation and initial cutoff below.
Fix a sufficiently large absolute integer $C$, and take
$$
 m=Cd^2,\quad K=\lfloor e^{m/(4d)}\rfloor,\quad
 w_0=\lceil e^{m/(2d)}\rceil,\quad v_0=\lfloor m/(10d)\rfloor,
 \quad \sigma=1/(20(m+1)).
$$
Choose $\theta$ rational with $\theta^m=(1+o_d(1))v_0/(2K w_0)$.
Here $d\to\infty$ after fixing $C$. All three volume and fibre
conditions in Lemma 3 hold. In particular
$K(1+3\sigma)^{m+1}(w_0/v_0)\theta^m\to e^{3/20}/2<1$,
$K(1+3\sigma)^m\theta^m=o(1)$, and
$1-\theta\sim3/(4d)$.

Take $R=2m(m+2)/(\sigma\theta)$, $n_1\ge10R w_0 d^{10}$,
$n_{i+1}\ge10R n_i$ and put $w_i=\lceil n_i\log b\rceil$.
The separation in Lemma 3 follows from
$n_i\log b\le w_i<3n_i\log b$. Set $q_i=D b^{n_i}$,
$p_i$ nearest to $q_i\pi$, and $\gamma=2\mathrm i$. Use the
centres $(1,(j\gamma p_i/q_i)_i)$ for $0\le j<K$.
Every $p_i\ne0$, so the repeated fibre causes no problem.
For arbitrarily large admissible $H$ we thus have a nonzero
square minor $\Delta$ using all $M$ rows, with entries
$$
 [t^s u^\beta]\,(1+t)^h
 \prod_i(j\gamma p_i/q_i+\log(1+t)+u_i)^{\alpha_i}.
$$
The rows satisfy $v_0s+w\cdot\beta/\theta<H$ and the columns
$w_0h+w\cdot\alpha\le H$. Here $w$ without subscript is the
vector of positive-index weights. All limits in $H$ are at fixed
tuple, before increasing $d$.

The usual simplex counts and centroids give
$$
 M\sim\frac{K\theta^m H^{m+1}}{v_0(m+1)!\prod_i w_i},\qquad
 Z:=\frac{\sum_{\rm rows}w\cdot\beta}{MH}
       =\frac{m\theta}{m+2}+o_H(1),\qquad
 w_0\sum_{\rm cols}h\le\frac{3MH}{m+2}
$$
for large $d,H$. The last bound sums over all available columns,
of count $(2+o_d(1)+o_H(1))M$. For labels with counting function
$\sim M(z/B)^{m+1}$ up to score $zH$ at each fixed $z>0$,
any $M$ distinct labels have total score at least
$(B(m+1)/(m+2)-o_H(1))MH$, by integration of the smallest scores.

## Arithmetic bound

Use the truncated logarithms $G_i$ through degree $T_i-1$ where
$T_i=\lceil w_i/(\theta v_0)\rceil$. The removed tails have
weighted order at least $w_i/\theta$, so the change on the retained
rows is triangular with diagonal one by translation of $u_i$.
For $L_i=\operatorname{lcm}(1,\ldots,T_i-1)$ put
$$
 L=\prod_i L_i^{a_i-b_i},\qquad
 a_i=\sum_{\rm cols}\alpha_i,\qquad b_i=\sum_{\rm rows}\beta_i.
$$
Nonzero matching gives $a_i\ge b_i$. The elementary lcm estimate
$\log L_i\le4(T_i-1)$ gives
$$
 \frac{\log L}{MH}\le\frac{4(1-Z)}{\theta v_0}
               \le \frac{40}{m}+o_H(1)
$$
for large $d$, since $m(1-\theta)/v_0\to7.5$.
The bound uses the total **difference** of column and row exponents.

Multiply columns by $q^\alpha$ and divide rows by $q^\beta$.
Expand each row as in Anderson (8). Its label $(j,r,\ell)$,
$r\ge\beta$, has scalar
$$
 q^{r-\beta}\binom r\beta[t^{s-\ell}]\prod_iG_i^{r_i-\beta_i}
$$
and vector entry
$\binom h\ell\binom\alpha r\prod_i(j\gamma p_i)^{\alpha_i-r_i}$
when $r\le\alpha$, $\ell\le h$, zero otherwise.
Every surviving determinant term has distinct labels and admits a
matching to columns with $r\le\alpha$, $\ell\le h$. Consequently
$L$ clears all scalar denominators, and each cleared term is divisible
over the Gaussian integers by
$b^{\sum_{\rm rows} n\cdot(r-\beta)}$.

Use all labels with score $w\cdot r+w_0\ell$ and $0\le j<K$.
Here $B=B_-=(w_0\theta^m/v_0)^{1/(m+1)}$. In every matching,
$$
 \sum_{\rm rows}w\cdot r-\sum_{\rm cols}w\cdot\alpha
 \ge (B_-(m+1)/(m+2)-1-o_H(1))MH,
$$
because $\sum \ell\le\sum h$. Use the minimum divisibility
over surviving terms and undo the scalings. The row powers of
$b$ cancel, leaving the difference just estimated up to rounding
by at most $MH/\min w_i$. The column powers of $D$ cost at most
$MH\log D/\min w_i\le MH/n_1$. Since a nonzero Gaussian integer
has modulus at least one, for large $d$ this gives
$$
 \frac{\log|\Delta|}{MH}\ge B_--1-43/m-o_H(1).                 \tag{1}
$$

## Analytic bound

Return to exact logarithms and substitute $t=e^z-1$, unipotent
on the retained rows for each $(j,\beta)$. Then
$\zeta_j=j\gamma\pi+z$, $e^{\zeta_j}=1+t$ and the shifted
coordinate is $\zeta_j+\epsilon_{ji}+u_i$, where
$|\epsilon_{ji}|=|j\gamma(p_i/q_i-\pi)|
 \le 2K e^{\nu-\nu w_i}$.
Put $S=w_0$. Expand the row in vector labels $(r,p)$ with
$r\ge\beta$, $p\ge0$, whose vector entry in column $(h,\alpha)$
is
$$
 S^p[\zeta^p]\binom\alpha r e^{h\zeta}\zeta^{|\alpha|-|r|}
$$
for $r\le\alpha$, zero otherwise. The scalar is
$$
 \binom r\beta\prod_i\epsilon_{ji}^{r_i-\beta_i}
           [z^s]\,(\zeta_j/S)^p .
$$
Use $|z|=1$. The crucial inequality for large $d$ is
$$
 \log\frac{S}{1+2\pi K}=\frac{m}{4d}+O(1)
                      \ge \nu v_0+1 .
$$
Thus the scalar is bounded by
$$
 \exp\{-\nu(w\cdot r+v_0p-w\cdot\beta)-p+
          O(H(1+\log K)/\min w_i)\}.
$$
On $|\zeta|=S$ the vector entry is at most
$\exp(Sh+H\log(2S)/\min w_i)$. Over a column matching the
first cost is at most $3MH/(m+2)$ by the centroid bound.
All errors with $1/\min w_i$ are $o_d(1/m)$ after normalizing.

For the score $w\cdot r+v_0p$ the label count gives
$B=B_+=(K\theta^m)^{1/(m+1)}$. Again only distinct labels survive.
After extracting their minimum total score, the remaining $e^{-p}$
allows absolute summation independently per row. Only $O_{\rm tuple}(H^m)$
values of $r$ occur and $\log(M!)=o_H(MH)$, so together the extra
costs are $o_H(MH)$. We obtain
$$
 \frac{\log|\Delta|}{MH}\le -\nu(B_+-\theta)+6/m+o_H(1).         \tag{2}
$$

## Gap and count

The inequalities are incompatible. Indeed
$(B_-B_+)^{m+1}=(1+o_d(1))\theta^m/2$, so $B_-B_+<\theta$.
Also $1-B_-\sim1/(4d)$ and $\nu B_+-1\sim1/(2d)$.
Therefore
$$
 B_--1+\nu(B_+-\theta)
 =(1-B_-)(\nu B_+-1)+\nu(B_-B_+-\theta)
 \ge (1/8+o_d(1))/d^2-3/m .
$$
Here $\log(B_-B_+/\theta)=(-\log 2-\log\theta+o_d(1))/(m+1)$.
Take for example $C=10000$ before increasing $d$.
This excludes the tuple.

Greedy selection covers the exceptional exponents above
$10R w_0 d^{10}$ by fewer than $m$ intervals $[a,10Ra)$.
The initial cutoff has logarithm $O(d)$ and the total logarithmic
length, also after doubling the right endpoints, is $O(d^2\log d)$.
Take $d=\lfloor c\sqrt{\log N/\log\log N}\rfloor$ with small
absolute $c>0$, so the cover uses less than $(\log N)/8$.
Use $D=b-1$. In a constant run of digits indexed $j$ through
$T-1$ (zero-based), one has
$\|(b-1)b^j\pi\|\le (b-1)b^{j-T}$. Thus $j$ is exceptional
if $T-j\ge j/d+1$. Among $\sqrt N\le j<N$ the remaining part of
each run contributes at most $2/d$ to $\sum 1/j$ for large $N$,
by counting the final $T/(d+1)+O(1)$ indices. The nonexceptional
indices have total weight $\gg\log N$, using the doubled cover
to bound the discrete sums. Hence the number of constant runs,
and therefore of changes, is $\gg d\log N$, as claimed.

The same count applies to indices $j<N$ at which
$\|(b-1)b^j\pi\|\ge1/(b+1)$. Indeed during consecutive misses
the signed nearest-integer errors satisfy $e_{j+1}=be_j$,
since the difference is integral of modulus below one. Thus
$\ell$ misses from $j$ imply $|e_j|<b^{-\ell}$ and the same
harmonic count applies to the runs of misses, with hits themselves
each contributing at most $1/\sqrt N$ on the tested range.

## Independent cofactors of relative log-size at most a constant over d

For any fixed $L>0$ the same exceptional-band count holds uniformly
for $0\le\delta\le L/d$, with exceptional **written denominators**
$$
 q=c b^e,\qquad c\le q^\delta,\qquad
 \|q\pi\|\le q^{-\delta-1/d},
 \qquad q\ge2,\quad c\ge1,\quad e\ge0
$$
as in [mask bases](20261228-mask-bases.md#exceptional-scales-with-independent-cofactors).
Specifically $O_L(d^2\log d)$ dyadic $P$ have an exception with
$P\le\log_b q\le4P$. Here $c,e$ are integers, free at each index.

Take $w_i=\lceil\log q_i\rceil$, using $\log_b q_i$ in place of
$n_i$ for the separation and cutoff. Set
$\rho=1/(100(1+L))$, keep $K$ and use
$$
 w_0=\lceil e^{(1/4+\rho)m/d}\rceil,\qquad
 v_0=\lfloor \rho m/(3d)\rfloor,\qquad
 \nu=1+\delta+1/d .
$$
Choose $\theta$ as before. All simplex and interpolation conditions
remain valid. The lcm cost is now $O_L(1/m)$ after normalization
and $\log(S/(1+2\pi K))\ge\nu v_0+1$ still holds. In the lower
bound use $e_i\log b\ge(1-\delta)(w_i-1)$ on the nonnegative
$r_i-\beta_i$ in each matching. Undoing the scalings gives
$$
 \frac{\log|\Delta|}{MH}
 \ge (1-\delta)B_-+\delta\theta-1-O_L(1/m)-o_H(1).
$$
Indeed $\sum_{\rm cols}w\cdot\alpha\le MH-w_0\sum h$ pays
for the matching $\ell$ indices even with their factor $1-\delta$.
The analogue of (2) is unchanged with the new $\nu$ up to
$O_L(1/m)$ errors. Their gap before these errors is
$$
 (1-B_-)((1+1/d)B_+-1)+\delta(B_+-B_-)+O(1/m)
 \ge \frac{(3/4-\rho)/4-L\rho+o_d(1)}{d^2}-O(1/m).
$$
Choose $C$ sufficiently large depending on $L$. This proves the
claim by the same greedy cover, since each enlarged interval
meets $O(\log d)$ possible dyadic bands. For a common exceptional
set as $\delta$ varies, round $\delta$ upward in steps of $1/(2d)$,
apply this result with $2d$ and $2L+1$, and take the union of
$O_L(1)$ covers. This preserves both defining inequalities.

Consequently the exceptional-band cost in the
[short digit window](20261228-mask-bases.md#a-short-digit-window)
falls from $O_\epsilon(h^2\log^2 h)$ to
$O_\epsilon(h^2\log h)$ for fixed $\epsilon$. In its geometric grid
use $d=\lceil A_\epsilon/u\rceil$ and
$\delta=v/(1+v)$ with $v=(1+\epsilon/10)u/2$. Then $d\delta$
is bounded in terms of $\epsilon$, exactly the permitted range.
For strict uniformity near $u=1$, first fix $A_\epsilon$
sufficiently large for the threshold inequality in that grid.
For grid values with $d$ below the new theorem's threshold
depending on $L=A_\epsilon+1$, use the old estimate with
$O_\epsilon(1)$ total cost. The remaining geometric sum has
the claimed order. This improves the dyadic majority scale
for the raw Hankel rank and its applications to $h$ of order
$\sqrt{J/\log J}$ among the first $J$ dyadic bands.


## A simultaneous change count and a quadratic alternative

Use the notation of the [uniform change alternative](20261229-change-alternative.md#uniform-version),
including $D_p$, $H=\lfloor\log_2 X\rfloor$, $T=\lfloor X^\theta\rfloor$,
$y=(a\pi+c_0)/d$ and $Q(Z)=(A Z^2+B Z+C)/D$. Here $0<\theta<1$
is fixed and unrelated to the interpolation parameter. Take
$$
                 G_* = H^{3/2}/\sqrt{\log H}.
$$
For each sufficiently large $X$, **all** the allowed affine images
and lags $1\le p\le T$ have $D_p(y,X)\gg G_*$. In fact there are
$\gg G_*$ disjoint intervals of candidate positions, common to
all these choices, each containing a mismatch for each choice.

If any one choice has
$$
 D_p(y,X)\le cH^{5/2}/(\log H)^{3/2},
$$
for sufficiently small $c>0$, then the same quadratic conclusion
as in that note holds with $\gg G_*^2$ disjoint intervals of $96T$
starts. In particular every allowed quadratic image has
$\gg H^3/\log H$ changes. Consequently at least one of $\pi,\pi^2$
has $\gg H^{5/2}/(\log H)^{3/2}$ changes on each large prefix.

To verify these assertions take $\sigma=(1+\theta)/2$ and let
$h$ be a power of two of order $\kappa\sqrt{H/\log H}$ for
small fixed $\kappa$. On $P=2^j$ with $\sigma H\le j\le H-2$
apply the cofactor result with parameter $h$ and $\delta=1/(4h)$.
It removes $O(h^2\log h)$ bands, leaving $\gg_\theta H$.
Write $U=P/h$ and $M=|a|(b^p-1)$. For $P\le i\le2P$,
$q=M b^i$ satisfies
$$
           \log_b M\le 2T=o(U),\qquad M\le q^\delta,
           \qquad P\le\log_b q\le 4P.
$$
Agreement for $3U$ positions starting at $i+1$ at lag $p$
would give
$$
     \|q\pi\|\le d b^{-3U}\le q^{-5/(4h)}
$$
since $\log_b q\le 2P+o(U)$. This contradicts the choice of
band. Disjoint intervals within each remaining band therefore
give the simultaneous count.

For the quadratic conclusion use the same [site selection](20261229-change-alternative.md#many-changes-with-a-clean-left-neighborhood)
on this set of bands. The required budget on the input count
$F=D_p(y,X)$ is $F\le c_1H^2h/\lceil\log_2 H\rceil$, satisfied
by the new threshold. In particular $hF=O(H^3/(\log H)^2)$, so
the gap test $2U/F>P/H^4$ still holds. The two interference costs
remain $O(h^2 H\log H)$ for nearby scales and $O(hF\log H)$
for the two exclusions combined, against $\gg h^2 H^2$ candidates.
Choosing $c_1$ sufficiently small leaves $\gg h^2H^2\gg G_*^2$
pairs. The signed change and affine span arguments there use the
same gaps and intervals, so the resulting windows are simultaneous
over all allowed quadratics.
