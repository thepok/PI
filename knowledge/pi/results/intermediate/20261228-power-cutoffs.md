# How early can the two-digit restriction hold across powers?

**Label** — `proof sketch`. Fix an integer base $b\ge2$ and a
nondecreasing positive integer function $M(T)\to\infty$. Put
$$
                 L(T)=\operatorname{lcm}(1,2,\ldots,M(T)).
$$
Number fractional digits in base $b$ from **one**. At cutoff $T$,
require that for each $1\le m\le M(T)$ the aligned blocks
$$
           (d_{jm+1},\ldots,d_{jm+m}),\qquad jm\ge T,
$$
take at most two values. The pair is arbitrary and may depend on $m$.
For an irrational it must be exactly the two recurrent digits in
base $b^m$. Require this at every sufficiently large integer $T$.

* An irrational of **finite irrationality exponent** satisfying these
  requirements exists if and only if $L(T)=O(T)$.
* An irrational satisfying them and
  $$
                -\log_b\|(b^2-1)b^i x\|=o(i)                 \tag{1}
  $$
  exists if and only if $L(T)=o(T)$. In this case the recurrent pair
  can be **0 and 1 in every power**, the irrationality exponent can
  be exactly two, and the full integer Subspace Theorem conclusion
  can hold over $\mathbb Q(x)[i]$ at infinity. Under the input of the
  [sparse Subspace Theorem note](20261227-sparse-subspace.md), one can
  use $F(x)[i]$ for any fixed countable real curve-period subfield $F$
  and take $x$ transcendental over $F$.

Thus (1), which follows for $\pi$ from the
[one-term estimate](20261227-shifted-blocks.md#separation), gives a
necessary condition even with arbitrary digit pairs. By the
[prime number theorem for the Chebyshev function](https://mathworld.wolfram.com/ChebyshevFunctions.html),
$\log L(T)\sim M(T)$ with natural logarithms. For
$M(T)=\lfloor c\log T\rfloor$ at large $T$, every $0<c<1$ works
with the joint estimates, while $c>1$ is impossible even at finite
irrationality exponent. The exact conditions distinguish schedules
with the same leading term. For instance, take the largest $m$ with
$\operatorname{lcm}(1,\ldots,m)\le T$. Then $L(T)\le T$ with
equality infinitely often. Replacing $T$ in this schedule by
$T/\log T$ gives $L(T)=o(T)$ and still $M(T)\sim\log T$.

This treats one family of powers in
[MathOverflow 484996](https://mathoverflow.net/questions/484996/).
The construction gives no simultaneous assertion for bases 3 and 4
and no curve-period representation of $x$.

## Necessity for arbitrary pairs

Use the [classification for powers](20261228-power-patterns.md). We spell out
how to make the congruence conclusion uniform in the cutoff.
Write $m_*=\min(M(T),T)$ and $D=\operatorname{lcm}(1,\ldots,m_*)$.
In each case there is a set of exceptional sites in $[2T+1,\infty)$
all lying in one residue class modulo $D$, up to omitting a fixed
finite list of small moduli. Omission does not change $D$ for large
$T$, since each omitted modulus has a retained multiple.

* For constant or alternating runs, mark the boundaries $n$ between
  $d_n$ and $d_{n+1}$ where the applicable rule breaks. For every
  retained $m$ both recurrent blocks obey the rule internally. If
  $n\ge2T+1$ and $m\nmid n$, the two letters lie in an aligned
  block after $T$, an impossibility.
* For isolated copies of $1$, $11$ or $101$ in the binary coding
  with background 0, mark their starts. Their gaps tend to infinity.
  For each $m\ge3$ the recurrent blocks are $0^m$ and one block
  with the fixed shape at a fixed offset. Indeed sufficiently late
  copies are isolated on scale $m$. A split copy with two marked
  digits would yield two distinct nonzero singleton blocks, since
  their separation is 1 or 2. Hence no split occurs recurrently.
  Now the cutoff condition guarantees this same menu immediately
  after $T$ for $3\le m\le m_*$. A marked start $n\ge2T+1$
  must be the first marked digit of its aligned block, since the
  preceding copy is more than two places away. Its residue modulo
  each retained $m$ is fixed.

Consequently any sufficiently late stretch avoiding exceptional sites,
trimmed by two digits at each end, has period dividing two. A stretch
of $h$ such periodic digits following position $i$ gives
$$
                \|(b^2-1)b^i x\|\le(b^2-1)b^{-h}
$$
by periodic continuation. Under (1) this forces $h=o(i)$.
At finite irrationality exponent it forces $h=O(i)$, since the
continued expansion is rational with denominator at most
$(b^2-1)b^i$ and error at most $b^{-i-h}$.

The first exceptional site beyond $2T$ is therefore $O(T)$ in
either case. The next is at least $D$ places farther on. Thus
$D=O(T)$ or $D=o(T)$ respectively under the finite-exponent or
the stronger hypothesis. If $M(T)\ge T$ infinitely often then
$D\ge T(T-1)$ there, impossible. Hence $D=L(T)$ eventually.

## Finite exponent at the boundary

Suppose $L(T)\le CT$ eventually. Start at a large $n_1$ and let
$n_{j+1}$ be the least integer at least $2n_j$ congruent to
$n_j$ modulo $L(n_j)$. Then
$$
  2n_j\le n_{j+1}<(2+C)n_j,\qquad
  x=\sum_{j\ge1} b^{-n_j}.
$$
For any $T$, all $n_j>T$ agree modulo $L(T)$ by divisibility.
In every tested aligned block a marker can occur only at the
one permitted offset. Thus the rule holds, and diverging gaps
give irrationality. For a large denominator $q$ take the first
$j$ with $B=b^{n_j}>4q$. The truncation through $n_j$ has reduced
denominator $B$, and its tail is at most $2/B^2$. Therefore every
$p/q$ is at distance at least $1/(2qB)$ from $x$, with
$B\le(4q)^{2+C}$. This proves finite exponent.

## The full joint estimates

Suppose $L(T)=o(T)$. On each late band $2^j\le n<2^{j+1}$
allow a base-$b$ digit 1 only at multiples of $L(2^{j+1})$.
All other digits are zero. Every permitted $n>T$ is divisible
by every $m\le M(T)$, so only the last position in a tested
block can be nonzero. The longest gap between allowed sites through
$X$ is $o(X)$, since the mesh in each band is $o(2^j)$ and a
crossing gap costs at most two adjacent meshes.

The sites are eventually even. Group digits in pairs to work
in base $B=b^2\ge4$ with allowed sites $n/2$, still with
sublinear maximal gaps. Apply the
[prescribed-site construction](20261227-sparse-subspace.md#arbitrary-prescribed-sites).
Its proof works verbatim with radix $B$ in the truncation,
cylinder and interpolation estimates. The first differing bit
at place $u$ dominates the remaining tail by at least
$(1-1/(B-1))B^{-u}$. In the final exclusion of algebraic values
the tail length is $B^{-u}/(B-1)$. The integer part 3 may be
removed since the coefficient field is unchanged.

For $F=\mathbb Q$ the only arithmetic specialization in that proof
has algebraic coefficients. The classical
[Schlickewei theorem, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1)
suffices with as many forms as variables. See also
[Adamczewski and Bugeaud, Theorem E](https://arxiv.org/pdf/math/0511674#page=8)
over the rationals with algebraic coefficients. Its primitive-vector
statement covers all integer vectors by division by the gcd, since
the product of the absolute values of that gcd at the listed places
is at least one. For larger $F$ the indicated curve-period input
is used at the specialization.

For clarity, the integer theorem obtained over $F(x)[i]$ implies
irrationality exponent two by applying the forms $u,xu-v$ at
infinity to $(u,v)=(q,p)$, together with Dirichlet approximation.
It gives (1) by taking $u=(b^2-1)b^i$, nearest integer $v$ to
$xu$, and the two coordinate forms at all primes dividing $b$.
The finite-place product is at most $b^{-i}$. In either argument
an infinite sequence violating the claimed exponent would have
rational slopes tending to $x$ in a finite union of rational lines.

## Retaining the extra decimal band estimates

For $b=10$ and $0<c<1/2$ one may additionally retain the band
estimates and distinct positive differences in the
[marker tree](20261227-distinct-differences.md#a-tree-of-marker-choices)
with $M(T)=\lfloor c\log T\rfloor$ at large $T$. In a band
$[P,2P)$ restrict each candidate zero-based marker $n$ by
$L(2P)\mid n+1$. The middle third of a tile still supplies
$P^{1-c+o(1)}$ candidates since $V=P^{1+o(1)}$. The original
exclusions remove only $O(\sqrt V\log P+(\log P)^{9/2})$ candidates
per tile. Keep two choices as before. The tile lengths and the
conditional cylinder mass bounds are unchanged, so the same
almost-every-branch Subspace Theorem proof applies.
