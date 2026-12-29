# Nine representations force singular scaling limits

**Label — proof sketch.** Assume simultaneous two-digit decimal tails
of $\pi,1/\pi$. Use the marker choices of
[every position](20261229-every-position.md#choosing-the-markers)
when neither digit gap is seven. Alternatively, take **any endpoint
backgrounds** 0 or 9 when both absolute jumps belong to
$\{1,2,4,5,8\}$. This includes the two-zero case of
[reciprocal matches](20261229-reciprocal-matches.md) and needs
no gap assumption. Write $A,B$ for the marker sets after fixed
cutoffs and $r_n$ for the number of ordered representations
$n=a+b$ from $A\times B$.

Suppose $r_n\le9$ eventually, or even
$$
                  \sum_{n\le X}(r_n-9)_+^2=o(X).               \tag{1}
$$
Neither counting function can be regularly varying with an exponent
strictly between zero and one. For example, even one asymptotic
$A(X)\sim C X^\alpha$, $0<\alpha<1$, forces
$$
          \liminf_{X\to\infty} X^{-1}\sum_{n\le X}(r_n-9)_+^2>0.
$$
Under a fixed multiplicity bound this gives a positive lower density
of sums with at least ten representations. The same holds for
$X^\alpha$ times any slowly varying factor.

More strongly, suppose for some $0<\alpha<1$ that
$A(X)\asymp X^\alpha$. Then under
(1) we have $B(X)\asymp X^{1-\alpha}$ and **every subsequential limit** of either scaled counting measure
$$
      \mu_N=\frac1{A(N)}\sum_{a\in A}\delta_{a/N},\qquad
      \nu_N=\frac1{B(N)}\sum_{b\in B}\delta_{b/N}
$$
is singular continuous. Limits here are against continuous functions
of compact support in $[0,\infty)$. Thus for arbitrarily small
$\epsilon>0$ there is $K$ so that at every large $N$ at least a
fraction $1-\epsilon$ of the markers through $N$ in each stream
lie in at most $K$ intervals of total length at most $\epsilon N$.
The intervals may differ for the two streams. This follows by covering
a compact null set of mass above $1-\epsilon$ for a hypothetical
limit of counterexamples by finitely many relatively open intervals
of total length below $\epsilon$ in $[0,1]$. There is no atom at 1.

## The same period average throughout

We have $A(X)B(X)\asymp X$ by the
[marker bound](20261229-reciprocal-markers.md) and summing $r_n$
through $2X$. Both counts are $o(X)$, and each count at $tX$
is at most $O(t)$ times its value at $X$ for $t\ge1$ by monotonicity
of the other count. Enlarge the cutoffs by any fixed amount as
needed. The estimates persist, (1) is preserved and the scaled
limits are unchanged.

Use the normalized carries $T_j$ of
[reciprocal matches](20261229-reciprocal-matches.md), so
$10T_{j-1}-T_j=r_j$ off the markers. Their denominators are bounded.
All but $o(X)$ carries through $X$ satisfy $0<T_j\le1$.
For positivity use the
[proportional-interval argument](20261229-reciprocal-markers.md#sparsity-and-the-locations-of-carries),
which applies after multiplying by a fixed positive denominator.
For the upper bound use the geometric tail formula for $T_j$.
The excess over one is bounded by the geometric average of
$(r_i-9)_+$ plus fixed multiples of both marker indicators.
Summed through $X$ these cost $o(X)$ by (1) through $2X$, sparsity
and the trivial $r_i\le i$ beyond $2X$. Bounded denominators suffice.

There are fixed $P\ge1$ and $c>0$ such that
$$
   s_n=\frac1P\sum_{i=0}^{P-1}r_{n-i},\qquad
                  \sum_{n\le X}|s_n-c|^2=o(X),                \tag{2}
$$
taking $r_j=0$ at negative indices. For the endpoint choice the
trimmed carries are integers, so take $P=1,c=9$. For the other
choice take $u,v$ and jumps $h,k$ as in every position and write
$\nu$ for the valuation at three. That proof gives
$$
 a=-\nu((uv-1)/(hk))\ge4,\qquad
            \nu(u/h),\nu(v/k)\ge 2-a.
$$
Indeed when at least one alphabet differs from $\{0,9\}$ the
two individual valuation losses are each at least two and sum to
$a$. In the double endpoint alphabet case they are at most two
and $a=4$. There is no prime seven in the denominators. After a
fixed initial margin on any marker-free interval the reduced
denominator is $3^a$. Moreover $3^a T_j$ then has one **fixed**
unit residue modulo nine, independent of the interval. Use the
prefix formula for $T_j$, since $10\equiv1\pmod9$ and the linear
terms disappear modulo nine after multiplication by $3^a$.
The powers of ten generate all residues $1\bmod9$ modulo $3^a$
by successive cubing. Hence with $P=3^{a-2}$ all full periods
of good carries are rotations of the same orbit. Take $c$ equal
to nine times its mean. Summing $10T_{j-1}-T_j$ over a full period
gives (2) outside $o(X)$ exceptional sites. On the exceptions the
bounded part of $r_n$ and the excess in (1) cost $o(X)$ in squared
sum as required.

## Passing from sums to individual difference fibers

Pass to any joint subsequential limit $\mu,\nu$ of the two measures
and $A(N)B(N)/N\to\lambda>0$. Local compactness of the measures
follows from the count bounds. Then
$$
                         \lambda\mu*\nu=c\,dx
                         \quad\text{on }[0,\infty)
$$
by (2), since averaging over fixed shifts disappears on scaling.
We claim that if $\nu$ has no atoms then $\mu$ is singular, and
conversely with the roles exchanged.

Fix an integer $m\ge1$ and put $t=e^{-m/N}$. For every integer $j$
define
$$
 D_{N,m}(j)=\frac1P\sum_{i=0}^{P-1}
            \sum_{a-b+i=j} t^{a+b}.
$$
The step functions taking these values on $[j/N,(j+1)/N)$ converge
**strongly in $L^2(\mathbb R)$** along the subsequence. Indeed their
measures converge weakly to the image of
$\lambda e^{-m(x+y)}\mu(dx)\nu(dy)$ under $x-y$, with no loss of
mass at infinity by polynomial count growth. Write
$U(z)=\sum_A z^a,V(z)=\sum_B z^b,H(z)=P^{-1}\sum_{i<P} z^i$.
The squared norm of the step function is
$$
 \frac1N\int_{|z|=1}|H(z)U(tz)\overline{V(tz)}|^2
       =\frac1N\int_{|z|=1}|H(z)U(tz)V(tz)|^2
       \longrightarrow \frac{c^2}{2m}
$$
with normalized circle measure. In fact (2) gives the limit for
$H(tz)$ by Parseval and exponential summation. Replacing it by
$H(z)$ changes the normalized norm by $o(1)$ since their uniform
difference is $O_m(1/N)$ and $\sum r_n^2 t^{2n}=O_m(N)$.
The limiting difference measure has the same norm since its Fourier
transform has the same modulus as that of the corresponding sum
measure $c e^{-mx}\mathbf1_{x\ge0}dx$ by conjugation. Plancherel
therefore gives an $L^2$ density of exactly this norm. Weak
convergence in $L^2$ follows by testing continuous compactly
supported functions and using bounded norms. Equal limiting norms
give the claim.

After a further subsequence we have almost everywhere convergence
simultaneously for all $m$. For a fixed difference coordinate $w$
consider the measures in the sum coordinate $s$ given by
$$
   \sigma_{N,w}=\frac1P\sum_{i<P}
            \sum_{a-b+i=\lfloor Nw\rfloor} \delta_{(a+b)/N},
             \qquad 0\le i<P .
$$
Their integrals of $e^{-ms}$ converge to the respective limiting
densities at almost every $w$. Thus $e^{-s}\sigma_{N,w}$ pushed
forward by $e^{-s}$ converges weakly on $[0,1]$ to a measure
$\eta_w$, by polynomial approximation using all moments including
the mass. The limit away from zero is purely atomic. Above any
fixed $\epsilon>0$ every nonzero atom before passing to the limit
has mass at least $\epsilon/P$, so only boundedly many points are
available there.

If $\nu$ has no atoms and $\mu$ had a nonzero component $f(x)dx$,
then for almost every $w$, $\eta_w$ would dominate the measure
obtained by sending
$$
                 \lambda e^{-(w+2y)}f(w+y)\nu(dy)
                         \quad\text{to}\quad e^{-(w+2y)}
$$
with $f$ zero on negative arguments. Indeed test first with
nonnegative polynomials with rational coefficients on $[0,1]$,
using the limiting densities for their moments and changing
variables $x=w+y$ in the absolutely continuous component. Extend
to all nonnegative continuous tests by uniform approximation.
The displayed measures are nonatomic and have positive integrated
mass over $w$, impossible. This proves the claim without requiring
a general disintegration theorem.

## Finishing the two assertions

In fact, whenever either limiting measure has a nonzero atom,
the identity for their convolution forces the other to be
absolutely continuous. Then the first is purely atomic, since
the preceding nonatomic argument also works using only its
nonatomic component. In the absence of atoms, both measures
are singular continuous.

If $A$ is regularly varying of exponent $0<\alpha<1$, then
$\mu([0,x])=x^\alpha$. From $A(X)B(X)\asymp X$ we have
$\nu([0,\delta])\gg\delta^{1-\alpha}$ for each fixed $\delta>0$
by passage to the limit. The identity for $\mu*\nu$ rules out an
atom of $\nu$ at any $y$. Pair it with $\mu([0,\delta])$ and
use the mass of $[y,y+\delta]$, then let $\delta$ decrease to
zero. Thus the claim contradicts absolute continuity of $\mu$.
For the two-sided power bounds both limiting measures have the
corresponding lower power bounds near zero, so both are nonatomic
by the same argument. The claim proves singularity of both.

To justify the stated **liminf**, suppose instead that the squared
excess is $o(X)$ only on some sequence $X\to\infty$. The bounds
for $A(X/2)B(X/2)$ and (2) through $X/2$ still hold because both counts
there are $o(X)$ and the geometric tail beyond $X$ is negligible.
In particular (2) through $X/2$ only needs the upper carry bound
outside $o(X)$ positions, for which the marker terms at indices
above $X/2$ cost $O(1)$ by geometric summation.
Choose $K\to\infty$ sufficiently slowly and $N=\lfloor X/K\rfloor$
so that both the squared excess through $X$ and the squared error
in (2) through $X/2$ are $o(N)$. Truncate each marker set at $X/2$
for the scaling argument. Then $A(N)B(N)\asymp N$ as before,
and for $t\ge1$ the truncated counts at $tN$ are $O(t)$ times
the respective counts at $N$ by the same product estimate up to
$X/2$. All fixed scaled intervals eventually precede the cutoff.
In the Parseval step the product coefficients past $X/2$ are
bounded by the original counts through $X$ and vanish thereafter.
Their squared sum is $O(X)$, giving normalized weighted cost
$O(K e^{-mK})=o(1)$. Thus the limit proof is unchanged, and
regular variation is again impossible.

This does not exclude singular scaling limits or arbitrary bounded
representation counts above nine.
