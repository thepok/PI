# Affine dimension at the logarithmic endpoint

**Label** — `proof sketch`. Write $J=\log\log\log H$ and
$W=\sqrt H\,J$, using natural logarithms. There is an absolute
$\delta>0$ and an unbounded sequence of primes $H$ with the
following property. For every integer $1\le d\le\delta J$, put
$$
      T=\left\lceil e^{(H+\delta W)/d}\right\rceil,\qquad
      n=\lfloor\delta W/d\rfloor,\qquad I=[T,16^n T).
$$
In every integer base $b\ge2$ there are $\gg W/\log H$ primes
$\delta W<p\le H$ such that at **every** phase modulo $p$ and for
**every** affine subspace of dimension at most $d$ in $\mathbb R^p$,
more than $\delta^3 J^2/d$ complete $p$-blocks of $\pi$ in $I$
lie outside the subspace. Count starts with multiplicity, indexing
fractional digits from zero. The primes may depend on $b,d,H$.

The same applies to any menu of $d+1$ blocks by taking its affine
hull. This reaches below $d\log T$ along a subsequence in the
[affine dimension](20261228-aligned-rank.md) and
[menu](20261228-growing-menus.md) results. In particular no irrational
of finite irrationality exponent admits at most three aligned blocks of
each size through $2\log T$ on the whole tail at every large $T$.
The case $C\log T$ with fixed $1<C<2$ remains open for three blocks.
This gives no fixed prime or prescribed word for $\pi$.

## The endpoint calculation

By [Caveney, Nicolas and Sondow, Lemma 4, (17)](https://arxiv.org/pdf/1112.6010#page=12),
Littlewood's oscillation gives some absolute $c>0$ and infinitely
many primes $H$ with $\vartheta(H)=\sum_{p\le H}\log p>H+cW$.
Take $0<\delta<\min(1/20,c/10)$. Call a prime $p\le H$ restricted
if some phase and some affine space as above have at most
$E=\lfloor\delta^3 J^2/d\rfloor$ exceptions in $I$. Fix witnesses,
and let $S$ be the sum of the logarithms of the restricted primes.

If $S>H/2$, the marker argument below supplies $n$ distinct
positions in $I$ occupying at most $d$ residues modulo each
restricted prime after deleting at most $E$ positions depending on
the prime. By Cauchy at least $(n-E)^2/d-n$ ordered pairs of
distinct positions agree there. Each pair pays in log primes at
most the logarithm of its distance. Thus
$$
  ((1-E/n)^2-d/n)S\le d\log(16^nT).
$$
The right side is at most $H+(1+\log16)\delta W+o(1)$ and
$(2E+d)/n\le(2\delta^2+\delta+o(1))W/H$, uniformly in $d$.
Hence $S\le H+6\delta W$ in either case. Discarding primes
$p\le\delta W$ costs at most $2\delta W$ by the prime number
theorem. The remaining unrestricted primes have log sum at least
$(c-8\delta)W$, proving the count.

## Producing the positions

Use the [aligned rank proof](20261228-aligned-rank.md#small-dimension-forces-a-local-recurrence)
on the $n$ successive $[P,16P)$ intervals. That part of the proof
needs no fixed $\epsilon$. Its cap $B=\lceil H^{1000\log H}\rceil$
still satisfies $B=T^{o(1)}$ uniformly here. The exclusion of
recurrences on $[2P,15P)$ is unchanged. Each initial segment admits
a stretch of length $\lfloor T^{1/1000}\rfloor$ with buffers avoiding
all exceptional positions, of which there are $O(EH^2)$. If one such
stretch had no required local recurrence, the same pivot reduction
would give $M=T^{1/1000-o(1)}$ starts and
$$
      (1/4-4(d+1)/M)S\le4(d+1)(\log T)/1000 ,
$$
impossible since $S>H/2$ and $d\log T\sim H$. Therefore the first
failures of the continued recurrences produce the claimed $n$ marks.
Discarding intervals with a complete exception costs at most $E$ at
any one prime.

For an arbitrary irrational of finite irrationality exponent take
a strict upper bound $\mu$ on its exponent, replace 16 by a fixed
integer $R>2\mu+2$, and use $[2P,(R-1)P)$ instead. The denominator
bound $b^{2P+o(P)}$ and error at most $b^{-(R-1)P+o(P)}$ give
the same exclusion. Now take $\delta$ smaller so that
$(4+\log R)\delta+2\delta^2<c/2$, absorbing the changes in the
endpoint calculation.
