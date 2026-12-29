# Counting deviations in π and its reciprocal

**Label** — `proof sketch`. Work in any fixed integer base $b\ge2$,
with fractional digits indexed from one. Suppose $\pi$ and $1/\pi$
each have just three recurrent adjacent pairs. Each tail then
has two letters, one of which never occurs twice in succession
after some fixed prefix. Indeed the graph on the recurrent digits
with the recurrent pairs as edges is strongly connected. With
three edges a three-vertex graph would be a cycle, giving an
eventually periodic expansion. A single vertex cannot have three
edges. With two vertices both transitions and exactly one loop
are present.

In each stream call
the positions of the isolated letter markers, and denote their counts
through $N$ by $A(N),B(N)$ respectively. Then
$$
                      A(N) B(N)\gg N .                         \tag{1}
$$
In particular, at every large $N$ at least one stream has
$\gg\sqrt N$ isolated letters **between $\sqrt N$ and $N$**,
though the stream may depend on $N$.
If the original stream has the [sparse control](20261227-distinct-differences.md)
order $O((\log N)^{3/2}/\log\log N)$, the reciprocal must have
$\gg N\log\log N/(\log N)^{3/2}$ isolated letters or a fourth pair.

More generally, in each stream independently choose the **least or
greatest recurrent digit** as background and count all deviations.
Then (1) holds without any pair hypothesis. These deviations need
not be isolated. For the three pairs $aa,ac,ca$ use $a$ as the
background to count the isolated $c$. The bound permits both
counts to have zero density. The reciprocal may be
replaced by any fixed nonconstant rational fractional linear image
$y=(p\pi+q)/(r\pi+s)$ with $r\ne0$. All constants may depend on
the base and image. This argument uses the nonlinear relation and
the [finite irrationality exponent](https://arxiv.org/abs/1912.06345)
of $\pi$. It also works for other irrationals of finite exponent.
It does not exclude three pairs on $\pi$ alone.

In particular take any fixed finite list of rational fractional
linear maps with distinct poles, counting the pole of the identity
as infinity. At every large $N$ **all but at most one** of their
values at $\pi$ have $\gg\sqrt N$ deviations from each of their two
extreme recurrent digits between $\sqrt N$ and $N$. The possible
exception may change with $N$. In the whole rational family at most
one pole can admit a stream with just three recurrent pairs and
$o(\sqrt N)$ isolated letters through $N$. Indeed the change of
variable between any two maps with different poles is nonaffine,
so the argument applies to every pair of values and every choice
of extreme backgrounds.

## Carries after removing the backgrounds

Write $x=\pi$. Both $x,y$ have finite irrationality exponent, since
the inverse fractional linear map takes nearby rationals of denominator
$Q$ to rationals of denominator $O(Q)$ with comparable errors.
Consequently for a fixed sufficiently small $\delta>0$ and all
sufficiently large integers $H$, **each** stream has a deviation in
$[\delta H,H/2]$. Otherwise taking the chosen background forever
after the prefix through $\lceil\delta H\rceil$ gives error
$O(b^{-H/2})$ with denominator at most $(b-1)b^{\lceil\delta H\rceil}$.

For each stream ignore a fixed finite prefix after which the deviations
all have the same sign. With two series $U,V$ of bounded nonnegative
integer coefficients, positive exactly on the respective remaining
marker sets $\mathcal A,\mathcal B$, write
$$
 x=u+\sigma U(1/b),\qquad y=v+\tau V(1/b),
 \qquad u,v\in\mathbb Q,\quad \sigma,\tau\in\{-1,1\}.
$$
Here the rational terms include the initial digits and the infinite
background. Substitution in $rxy+sy-px-q=0$ and clearing constants
give
$$
 F(z)=aU(z)V(z)+cU(z)+dV(z)+e=\sum_{i\ge0}f_i z^i,\qquad
 F(1/b)=0
$$
with integer coefficients $a>0,c,d,e$. The carries
$$
      t_n=\sum_{i>n} f_i b^{n-i}
          =-\sum_{i\le n} f_i b^{n-i}\in\mathbb Z
      \qquad\text{satisfy}\qquad t_n=bt_{n-1}-f_n .
$$
The linear terms can have either sign. Between successive markers of
the union $\mathcal A\cup\mathcal B$, every $f_i$ is nonnegative.

Take a gap from a marker $m$ up to the next marker $m+H$,
allowing the gap to be cut short at an arbitrary final index $M$.
If $H$ is large, add to $m$ a marker of the **opposite** stream
at some $j\in[\delta H,H/2]$. Thus $f_{m+j}>0$.
On the indices $m\le n<m+H$ the zero carries must form a single
interval, since $b^{-n}t_n$ is nonincreasing there. They cannot
include both $m+j-1$ and $m+j$. Hence at least $\delta H-O(1)$
carries in this gap are nonzero.

Take $M=N$. If short gaps cover at least half the indices through
$N$, then $A(N)+B(N)\gg N$. Otherwise the long gaps give
$\gg N$ nonzero carries. The recurrence implies
$$
 \log(1+|t_{i-1}|)+\log((b+1)/2)\mathbf1_{t_{i-1}\ne0}
    \le\log(1+b|t_{i-1}|)
    \le\log(1+|t_i|)+\log(1+|f_i|).
$$
The first inequality uses integrality. Telescope through $N$ and
use $t_N=O(N)$ from $f_i=O(i+1)$. In the long-gap case this gives
$\sum_{1\le i\le N}\log(1+|f_i|)\gg N$.

## Distinct sums

Write $r_i$ for the number of representations of $i$ in
$\mathcal A+\mathcal B$ and $D$ for the size of that sumset
through $2N$. Both cases now give
$$
         N\ll A(N)+B(N)+\sum_{i=1}^N\log(1+r_i)
               \ll A(N)+B(N)+A(N)B(N).
$$
This proves (1). By translation with one fixed marker from each
stream, $D\gg A(N)+B(N)$ for large $N$. Concavity of the logarithm
then gives
$$
           N\ll D\log(2+A(N)B(N)/D).
$$
In particular if $A(N)B(N)=O(N)$ then $D\gg N$.

To see the late-position assertion, in the long-gap case retain
only $i>2\sqrt N$. The discarded $O(\sqrt N\log N)$ is negligible.
Every retained sum uses at least one marker beyond $\sqrt N$.
Writing $W$ for the larger of the two late counts gives
$N\ll W+W(\sqrt N+W)$, so $W\gg\sqrt N$. In the short-gap case
the stronger linear count already applies.

## On which scales must the reciprocal contribute?

For fixed $0<\alpha<\beta\le1$, markers in any interval
$[\alpha N,\beta N]$ are guaranteed for $\pi$ and all the fixed
fractional linear images above by the
[integer Subspace Theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200).
Indeed a constant stretch through $\beta N$ would give integers
$Q=(b-1)b^{\lceil\alpha N\rceil}$ and $P$ with
$|Qx-P|\ll b^{-(\beta-\alpha)N}$ for the indicated image $x$.
Take archimedean forms $Q,Qx-P$ and the coordinate forms at the
primes dividing $b$. The product is exponentially small, and a
fixed rational line is impossible since $P/Q$ tends to an
irrational. Here $x\in\mathbb Q(\pi)$.

In fact for fixed $0\le \rho<\beta\le1$, uniformly for
nonnegative integers $u,v$ with $u+v\le\rho N$,
$$
  A(\lfloor\beta N\rfloor) B(\lfloor\beta N\rfloor)-A(u)B(v)
                                   \gg_{\rho,\beta} N .        \tag{2}
$$
Start the gap proof at a retained marker $m$ in the middle third of
$[\rho N,\beta N]$ and stop at $\lfloor\beta N\rfloor$. The initial
logarithm in telescoping is subtracted from the upper bound. The
terminal one costs $O(\log N)$. Every pair counted for
$m<i\le\beta N$ is outside the early rectangle $[1,u]\times[1,v]$.
The complement of that rectangle within the two prefix sets also dominates each
local marker count, by pairing with any one fixed marker in the
other stream. This proves (2) in both gap cases.

For example, write $\Delta_\eta A=A(N)-A(\lfloor\eta N\rfloor)$
and similarly for $B$. Then
$$
      N\ll A(N)\Delta_{1/2}B+B(N)\Delta_{1/4}A .                 \tag{3}
$$
Suppose $A(N)=O(G(N))$ with
$G(N)=(\log N)^{3/2}/\log\log N$. For any $T\ge1$ and every large
$J$ there are only $O(T)$ indices $J\le j\le 2J$ for which
$N=2^j$ satisfies both
$$
   \Delta_{1/2}B<cN/G(N),\qquad B(N)\le TN/G(N)
$$
with a sufficiently small fixed $c>0$. Indeed each such index
requires $\Delta_{1/4}A\gg G(2^J)/T$ by (3). These quarter-to-end
windows overlap at most twice and $G(2^{2J})\ll G(2^J)$.
Thus if $B(N)=O(N/G(N))$ too, all but $O(\log\log X)$ of the
dyadic half-windows through $X$ have the required lower bound on
the actual **new** markers there.

## Sparsity and the locations of carries

Along any sequence with $A(N)+B(N)=o(N)$ and the preceding
proportional-interval property in both streams at all sufficiently
large scales (including the individual gap lengths), one has
$$
          \#\{0\le i<N:t_i\le0\}=o(N).                          \tag{4}
$$
In fact the $t_i$ are uniformly bounded below since $f_j$ is
bounded below. Within a marker gap a negative carry multiplies
in absolute value by at least $b$ at each subsequent nonmarker,
so can occur only a bounded distance from its right end. Given
$0<\eta<1/2$, for every sufficiently long gap from $m$ of length
$H$, even truncated at $N$, take an opposite marker
$j\in[(1-\eta)H,(1-\eta/2)H]$. Then $t_{m+j}\ge0$ and
$f_{m+j}>0$, so $t_{m+j-1}>0$. Propagation backwards through
the gap makes all carries down to $m$ positive. Bounded gaps
cover $o(N)$ positions by the sparsity assumption. Let $\eta$
decrease to zero to obtain (4).

For any fixed $0\le\alpha<\beta\le1$ it follows that
$$
 a\sum_{\alpha N<i\le\beta N}[z^i]U(z)V(z)
                    \ \ge\ (b-1)(\beta-\alpha)N-o(N).          \tag{5}
$$
Sum $f_i=bt_{i-1}-t_i$ over that interval. The linear terms
cost $o(N)$, as do the endpoint carries, since
$r_{n+j}\le A(N)+j$ for $n\le N$ and $t_n$ has a geometric tail.
The nonpositive carries have bounded negative part, while the
positive ones are integers at least one. This proves (5).

There is also a spatial conclusion if $A(N)B(N)=O(N)$. This
already implies $A(N)+B(N)=o(N)$ since both counts diverge.
In **every** fixed proportional interval $(\alpha N,\beta N]$
the set $\mathcal A+\mathcal B$ then has $\gg_{\alpha,\beta}N$
distinct elements. Telescope the logarithmic inequality on
this interval using (4). The linear terms cost $o(N)$. With
$D_I$ represented positions in the interval, concavity gives
$N\ll D_I\log(2+O(N)/D_I)$, proving the assertion.

## Excluding periodic cross-sum counts for the actual reciprocal

There is a further restriction on the square-root comparison
example. For $x=\pi$, $y=1/\pi$, fix the extreme backgrounds as above,
and take the finite prefixes long enough that both rational baselines
$u,v$ are positive. Write
$x=u+\sigma U(1/b)$, $y=v+\tau V(1/b)$ as before.
Put $w_i=[z^i]U(z)V(z)$ and $S=U(1/b)V(1/b)$. Then
$$
       \sigma\tau S=1+uv-v\pi-u/\pi .
$$
Thus $S$ is a transcendental real curve period: if it were algebraic,
multiplication by $\pi$ would give a nonzero quadratic equation
over the algebraic numbers (since $v>0$). In particular $w_i$
cannot be eventually periodic, since an eventually periodic
integer-coefficient series evaluated at $1/b$ is rational.
Under the two three-pair hypotheses each $w_i$ is a fixed positive
integer multiple of the number $r_i$ of cross-marker representations.
Consequently these actual marker sets cannot form an eventual unique
additive representation system, even allowing finitely many
exceptional sums and arbitrary fixed translations of the sets.

The same [integer Subspace Theorem input](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200)
gives a quantitative raw-coefficient statement. For every fixed
$\delta>0$ and all sufficiently large $L$, no block of the
$w_i$ starting at $L+1$ can have period $p\ge1$ throughout
a length
$$
                       W\ge 2p+\delta(L+p).
$$
Here $p$ may grow with $L$. Indeed $0\le w_i\le (b-1)^2i$.
Trim the block to $W=\lceil 2p+\delta(L+p)\rceil$ and repeat its
first $p$ coefficients forever after the prefix through $L$. The
resulting rational value $P/Q$ has integer numerator and
$Q=b^L(b^p-1)$, regardless of carries. The actual value differs by at
most $O_b((L+W+1)b^{-L-W})$, from the geometric tail of the coefficient
bound. Use archimedean forms $Q,QS-P$ and the two coordinate
forms at each prime dividing $b$. Since their finite-place product
is at most $b^{-L}$, their combined product is
$$
     \ll_b (L+W+1)b^{2p-W}
           \le (L+W+1)O_b(b^{-\delta(L+p)}).
$$
Meanwhile $\max(|P|,Q)\ll_S b^{L+p}$. The theorem forces the
vectors $(Q,P)$ satisfying these inequalities at sufficiently large
scales into finitely many rational lines; along any infinite
sequence $P/Q\to S$, contradicting irrationality.
For a fixed periodic reference coefficient sequence, every sufficiently
late proportional index interval must therefore contain a mismatch.
By using arbitrarily fine fixed multiplicative subdivisions this gives
$\omega(\log N)$ mismatches through $N$, including against the
constant cross-marker count one.

This excludes the eventual exactly complementary model for the actual
reciprocal, not the general square-root order of the product bound.
Proving a fourth recurrent pair would still require new input on
one of the original digit streams. No local Lean formalization.

Research funded by Marcel Richter (thepok).

## Relation to the ordinary digit-sum bound

For positive irrational $x$ and $y=1/x$, counting nonzero digits
already gives $A(N)B(N)\gg N$ without a finite exponent assumption.
This follows from the integer argument of
[Bailey, Borwein, Crandall and Pomerance, Theorem 4.2 and pp. 9–10](https://www.davidhbailey.com/dhbpapers/algebraic.pdf#page=9).
In every base, carrying cannot increase digit sum, so the digit
sum of a product is at most the product of the digit sums.
The product of $\lfloor b^N x\rfloor$ and $\lfloor b^N/x\rfloor$
is strictly below $b^{2N}$ by $O_x(b^N)$, hence has digit sum
at least $(b-1)N-O_x(1)$. Counting deviations from independently
chosen extreme digits in a fractional linear relation introduces
signed terms, which is why the gap argument above uses the
subsequent nonnegative contributions between markers.

The square-root scale cannot be improved for all fractional
linear images of general irrationals of finite exponent, even
with the three-pair hypothesis. Dilate the complementary position
sets of the same paper. Let $E$ be the nonnegative integers with
only digits zero and one in base four. Then
$$
     X=\sum_{e\in E} b^{-2e},\qquad
     Y=\sum_{e\in E} b^{-4e},\qquad
     XY=\frac1{1-b^{-2}}.
$$
Every nonnegative integer has a unique representation $e+2f$
with $e,f\in E$ by splitting binary places. Both streams have
isolated ones with counts $\asymp\sqrt N$, since $[0,4^k)$
contains $2^k$ members of $E$. Each has arbitrarily long zero
gaps and exactly three recurrent pairs.

For completeness let $L=2$ or $4$. Truncation at
$m=L(4^k-1)/3$ gives a rational of denominator $b^m$, with
positive remainder between $b^{-m'}$ and $2 b^{-m'}$ for
$m'=L4^k$. For a rational of denominator $Q$ take the least
$k\ge0$ with $m'-m>\log_b(4Q)$. Then $m,m'=O(1+\log Q)$.
If it equals the truncation, use the lower remainder bound.
Otherwise its distance from the truncation is at least
$1/(Q b^m)$, more than twice the upper remainder bound.
This proves finite irrationality exponent. These examples have
gaps of proportional length, so they do not have the additional
property used for (2)–(5).

## Changes for some scaled reciprocals

A separate elementary observation handles **changes** of digits
when a prime obstructs zero carries. Write $D_x(N)$ for the
number of positions $1\le n\le N$ with $d_{n+1}\ne d_n$ in
the fractional expansion of $x$. Suppose irrationals $x,y$
satisfy an integer relation $Axy+Bx+Cy+D=0$, where a prime
$\ell\nmid b(b-1)$ divides $A,B,C$ but not $D$. Then
$$
                       D_x(N)D_y(N)\gg N.
$$
Indeed $(b-1)x$ is an integer plus
$\sum_{n\ge1}(d_{n+1}-d_n)b^{-n}$, and likewise for $y$.
Substitute the two series after multiplying the relation by
$(b-1)^2$. In the resulting integer series vanishing at $1/b$,
the constant coefficient is nonzero modulo $\ell$ and all
positive-degree coefficients are zero modulo $\ell$. Thus every
carry is nonzero by the recurrence. The same logarithmic
telescoping and convolution count apply without any assumption
on signs, since the nonconstant terms come only from changes.
The late-count argument also applies.

For example this covers $\pi$ and $1/(7\pi)$ in decimal.
An infinite family with the bound between any two members consists
of $\pi$ and
$$
         x_i=\ell^{-1}+\ell^{-i-1}/(\pi+i),\qquad i\ge1.
$$
For $\pi,x_i$ use $\ell^{i+1}(\pi+i)(x_i-\ell^{-1})=1$.
For $i<j$ multiply
$$
 (j-i)(x_i-\ell^{-1})(x_j-\ell^{-1})
    =\ell^{-j-1}(x_i-\ell^{-1})-\ell^{-i-1}(x_j-\ell^{-1})
$$
by $\ell^{j+2}$. The resulting constant is a unit modulo $\ell$
and all other coefficients vanish there. This argument leaves
the change-count product for $\pi,1/\pi$ open. In that case the
original deviation bound still applies.
