# Simultaneous signed lift errors and local entropy

**Label** — `proof sketch`. Use $N=2^k$, $H=\lfloor\sqrt k\rfloor$,
$q$ the largest power of three at most $2k$, and $X_n=\{10^n x\}$.
Allow starts $N\le n<2N+k$ as in
[repeated residues](20261227-repeated-residues.md). The following
test permits all the coarse residues to be different.

## The projection bound

Fix an integer $r$ by $d$ matrix $B$ of full row rank. Suppose
along a sequence $k\to\infty$ there are $d$ starts, forming the
column $X=(X_{n_i})$, and an integer column $a$ with
$$
      \|qBX-a\|_\infty<10^{-H/4},\qquad
      q\nmid9h^\top a\quad(0<\|h\|_\infty\le D_k,\ h\in\mathbb Z^r),
                    \qquad D_k\to\infty.                    \tag{1}
$$
The first norm is ordinary maximum absolute value. Thus the
relations hold approximately after multiplication by $q$, and no
bounded nonzero combination lifts to an integer even after a
factor nine. For instance one can use signed sum relations among
coarse labels. If $|Mq X_{n_i}-p_i|<1$ and $Bp=Ma$, then the first
inequality follows for large $k$ with any $M=M_t$ in the linked note.

Set $J=\lfloor H/8\rfloor$. For each fixed $L$ one of the $d$ starts
has, **simultaneously** for all $\ell\le L$, empirical length-$\ell$
word entropy over its next $J$ starts at least
$$
                      (r/d-o(1))\ell\log 10.                 \tag{2}
$$
Here entropy uses natural logarithms. In particular the number
of recurrent length-$\ell$ words is at least $10^{r\ell/d}$.

* One signed relation on four starts with $3\nmid a$ suffices for
  four recurrent pairs. In fact one of the four intervals has a
  fourth pair occurring $\gg J$ times at each late successful scale.
* Three independent errors on four starts force at least six digits
  and 32 adjacent pairs, each occurring $\gg J$ times on a common
  interval at each late successful scale. The assumption is the
  small-combination test in (1), not just individual unit numerators.
* If (1) holds for a family of fixed matrices with $r/d\to1$,
  possibly on different subsequences, every word occurs. For
  any fixed $L$ and tolerance, arbitrarily late intervals of the
  indicated length have all word frequencies through $L$ within
  that tolerance of uniform.

For example suppose at most three pairs recur. Then there is a
fixed power of three $Q$ such that at every large scale the
following **approximate sum relations all lift**. Use any $M_t$
and four labels of radius one, without requiring repeated classes
or unit numerators. If
$$
       |p_1+p_2-p_3-p_4-M_t a|\le M_t10^{-H/3},
$$
then $q/Q$ divides $a$. Otherwise the reduced denominators of
$a/q$ are unbounded, giving (1) with row $(1,1,-1,-1)$ along
a subsequence. In particular every exact two-sum coincidence
modulo $M_t$ persists modulo $M_tq/Q$.

## Proof

The vectors $10^j BX\bmod1$ for $0\le j<J$ become uniform on the
$r$-torus. Replacing $BX$ by $a/q$ costs $o(1)$ uniformly there.
For each fixed nonzero frequency the reduced denominator $Q$
of $h^\top a/q$ exceeds nine by (1). Here is a uniform-interval
version of the completion argument in the linked note.
In the exponential average of $e(c10^j/Q)$, $(c,Q)=1$,
replace $j$ by $u+v+tz$, independently uniform in the three
indices starting at zero, with lengths $J,\lfloor k^{5/12}\rfloor,
\lfloor k^{1/12}\rfloor$, respectively. Take $z$ the largest power
of three at most $k^{1/3}$. The change costs $O(k^{-1/12})$
by translation of the uniform interval. For $9<Q\le k^{2/3}$,
completion over $u,v$ costs $O(\sqrt{Q/(J k^{5/12})})=O(k^{-1/8})$.
Indeed the mean over the period $Q/9$ vanishes, the twisted sums
are bounded by $\sqrt Q$, and Cauchy applied to the two normalized
geometric sums gives the displayed geometric-mean denominator.
For larger $Q$ square by Cauchy over $u,v$. The correlations for
$t,t'$ have reduced denominator at most $Q/z\ll k^{2/3}$.
The fraction with denominator at most nine is
$O(k^{-1/12}+z/Q)$ since $Q\mid81z(t-t')$ is necessary.
This proves convergence by the Fourier criterion.

Extract any subsequential limit of the empirical joint digit laws
for the $d$ streams at common offsets $j$, using a diagonal
subsequence for all word lengths. It is stationary by the two
endpoints of the averaging interval. A joint word of length $s$
restricts the projected phases to the image of a closed cube of
side $10^{-s}$ under $B$. Its Haar measure is at most
$C_B10^{-rs}$ by enclosing it in a product of arcs. Uniformity
therefore bounds every joint word mass by this amount. Its joint
entropy is at least $rs\log10-\log C_B$.

For $s=v\ell$, subadditivity over the $v$ successive blocks and
the $d$ rows bounds it above by $v\sum_i H_i(\ell)$, where $H_i$
are the limiting marginal entropies. Divide by $v$ and let $v$
grow. By subadditivity each $H_i(\ell)/\ell$ tends to its infimum
as $\ell\to\infty$. The sum of the infima is at least $r\log10$.
One marginal thus has every entropy ratio at least $(r/d)\log10$.
Applying this to any proposed counterexample subsequence proves (2).

A stationary stream supported on three pairs has entropy rate at
most $\log((1+\sqrt5)/2)<(\log10)/4$. Indeed transient edges have
zero mass by stationarity. Cycles have zero rate and the only
branching graph has both crossings and one loop, giving Fibonacci
word counts. This proves the first assertion by compactness, since
vanishing fourth frequencies would pass to the limit. The other
two follow by compactness from the entropy upper bound by log
support size and uniqueness of the uniform maximizer.

## Strict extension of the repeated-residue test

Unbounded label multiplicity even at radius one implies (1) for
every fixed $d$ with $r=d-1$ and differences against the first row.
Indeed fix a first label and write the other label differences
as $Ma_i$ with $a_i$ distinct modulo $q$. For any fixed $D$ choose
the $a_i$ greedily to avoid the finitely many forbidden relations.
At each step at most $9D(2D+1)^r$ residues are forbidden by
relations having this last nonzero coordinate. Let $D$ grow slowly.

Conversely the family in (1) can succeed while the radius-one
multiplicity is at most one eventually. Here are details since
accidental coincidences at window boundaries matter. Number rows
from zero and take slopes $u_0,u_1,\ldots=1,2,3,7,49,\ldots$,
no two differing by an integral power of ten as a ratio.
At every large $k$ insert length-$4H$ decimal prefixes of
$$
               u_i Y_k+a_i/q\bmod1,\qquad
 a_0=0,\quad a_i=\lfloor\log k\rfloor^{i-1}\ (i\ge1)
$$
for $0\le i\le\lfloor\log k\rfloor$, at disjoint starts in the
middle half of $[N,2N)$ with gaps of at least $10H$ zeros.
Use zeros elsewhere and take $Y_k$ uniform. For each fixed number
of rows take $B$ with outputs $X_{n_i}-u_i X_{n_0}$. Truncation
costs $O_B(q10^{-4H})$. The resulting integer lifts may differ
from the displayed $a_i$ by multiples of $q$, preserving the test. Every fixed nonzero combination of the
$a_i$ for $i\ge1$ is eventually nonzero of magnitude $o(q)$.

Two different labels in one class would give
$|q(X_n-X_{n'})-c|<2/M$ with $q\nmid c$. Through the first
$\lfloor H/4\rfloor$ shifts this would persist with error
$\le2\cdot10^{H/4}/M$ and with a nonmultiple of $q$, since ten
is a unit there. Split that common shift interval at entrances and
exits of inserted blocks on either path. There are at most five
pieces, so one has length $l\ge H/25$ for large $k$. On this piece
both paths cannot be zero since $2q10^{-l}=o(1)$. At its beginning
an active path at offset $j$ inside block $i$ has phase within
$10^{-l}$ on the circle of $10^j(u_iY_k+a_i/q)$, an inactive path
within $10^{-l}$ of zero. Consequently
$$
 \operatorname{dist}\big(q(U-U')Y_k,\mathbb Z\big)
          \le 2q10^{-l}+2\cdot10^{H/4}/M,
$$
where each of $U,U'$ is zero or some $10^j u_i$. They differ by
the slope choice and distinct starts. There are only polynomially
many such coefficients. Since $M\ge(10^t-1)/(9t)$, a union bound
is summable in $k$. Almost surely there are no late coincidences.

## What can be forced for actual $\pi$ with one extra multiplier

**Label** — `proof sketch`, conditional on the [one-term Darling
estimate](20261227-multiplier-sampling.md#joint-sampling-at-boundedly-many-shifts)
in (3) there. For fixed $d$ take
any $d$ prescribed intervals of starts inside $[N,2N)$, each of
length at least $\eta N$, and any integer $U\ge2$ with
$\log U=o(N)$. One can choose a start in each interval so that
for $X$ from $\pi$ one has
$$
 \operatorname{dist}(h^\top X,\mathbb Z)\ \ge\
 \delta_d(U)=(11U)^{-(2^d-1)}
 \qquad(0<\|h\|_\infty\le U,\ h\in\mathbb Z^d).                \tag{3}
$$
The interval choices may coincide. The short multiplier range
below applies to these selected starts.

For $d=1$, if every start were bad there would be
$1\le b_j\le U$ with $\|b_j10^j\pi\|_{\mathbb R/\mathbb Z}<
1/(11U)$. At consecutive starts the approximating rationals to
$10^j\pi$ multiply exactly by ten, by clearing both denominators
and bounding the integer difference by $(10b_{j+1}+b_j)/(11U)$
strictly. The first error is exponentially small in $N$, excluded
by the cited one-term estimate since $\log U=o(N)$.

For the induction select the first $d-1$ phases $Z$ using height
$11U^2$. If every last start $j$ is bad, choose
$$
     \|b_j10^j\pi+c_j^\top Z\|_{\mathbb R/\mathbb Z}<\delta_d(U),
      \qquad 1\le b_j\le U,\quad \|c_j\|_\infty\le U .
$$
The last coefficient cannot vanish by induction. At consecutive
starts $10b_{j+1}c_j-b_j c_{j+1}$ has height at most $11U^2$
and its form has distance less than
$11U\delta_d(U)=\delta_{d-1}(11U^2)$. It vanishes identically.
Hence $c_j/b_j$ multiplies by ten at each step. The run is longer
than $1+2\log_{10}U$, forcing every $c_j=0$, contrary to the
one-dimensional case.

Consequently, fixing $B$ as in (1), the same selected starts work
for **every prescribed** $a\bmod q$ in
$$
           \|qmBX-a\|_{\mathbb R^r/q\mathbb Z^r}<10^{-H},
       \qquad 1\le m\ll_{B,d}(q10^H)^{2^d-1}.                  \tag{4}
$$
Here one common integer $m$ serves all coordinates for each target,
and the distance uses the maximum norm. It may change with $a$.
To see this use $U=\lceil C_{B,d} q10^H\rceil$ in (3).
Then $mX$ for $m\ll_d1/\delta_d(U)$ is a $C_d/U$-net on the
torus by the next argument. Lift any target $a/q$ through the
surjective map $B$ and take $C_{B,d}$ large. This supplies no
choice $m=1$.

For the net claim put $l=\lfloor U/4\rfloor$ and
$F(t)=|\sum_{j=0}^{l-1}e^{2\pi ijt}/l|^4$. At a desired center
translate the trigonometric polynomial
$$
       \left(1-c_d l^2\sum_i\sin^2(\pi t_i)\right)\prod_i F(t_i).
$$
It is nonpositive outside radius $O_d(1/l)$, has mean
$\gg_d l^{-d}$ and all coefficients $O_d(l^{-d})$ for small
fixed $c_d>0$. Indeed $\int F\asymp l^{-1}$ and
$\int F\sin^2(\pi t)=O(l^{-3})$ by the geometric-sum bound.
The phases of the occurring frequencies are $\delta_d(U)$-separated
by (3), since differences have height at most $4l$. Average at
$mX$ for $m=1+u+v$ with $u,v$ independent uniform on $[0,L)$
in the integers. Each nonconstant term gains at most
$(2L\|h^\top X\|_{\mathbb R/\mathbb Z})^{-2}$. These factors sum
to $O((L\delta_d(U))^{-2})$ by separation. Taking
$L=\lceil C_d/\delta_d(U)\rceil$ makes the average positive.

## A finite signed test

**Label** — `conjecture`. For every $k\ge17$ use the four successive
quarter bands in $[N,2N)$, trimmed by $N/32$ at each end. Choose
one start in each, with $\{qX_{n_0}\}\in[.08,.12]$. With slopes
$2,3,7$, require the three errors
$$
     q(X_{n_i}-u_i X_{n_0})-a_i\bmod q
$$
to have absolute value below $10^{-H}$, where
$(a_1,a_2,a_3)=(1,b,b^2)$ and $b=\max(2,\lfloor k^{1/6}\rfloor)$.
The first condition separates all four coarse phases for large
$k$. Every fixed nonzero combination of these targets is eventually
nonzero of size $o(q)$. Infinitely many successes suffice for the
six-digit and 32-pair conclusion.

**Label** — `experiment`. With the tracked fractional digits the
[NumPy script](../../../../workflows/experiments/pi_signed_lifts.py) certified successes at $k=13,15,17,18,19,20,21$.
At $k=21$ the four starts were
$2162693,2943148,3233441,4110251$. On the control consisting
of independent fair choices of blocks 11 or 12 it returned no
certificate at $9\le k\le21$. It checks the errors with 15-digit
enclosures. All seven successes were also verified using 30-digit
enclosures. A failed search is reported only as no certificate. Run from the
repository root with the argument
`workflows/experiments/data/pi_digits_4700000.txt`. The tested
levels all have $b=2$.
