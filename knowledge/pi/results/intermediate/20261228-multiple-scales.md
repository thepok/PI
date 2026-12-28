# Quadratic combinations of one-sided square sums in different scales

**Label** — `proof sketch`. There is a test for a possible representation of
$\pi$, and an obstruction to representing its digit coefficients themselves.
No representation of $\pi$ is assumed to be known.

Fix integers $b\ge2,D\ge1$. Use finitely many pairs $h\le k$ of positive
squarefree integers, with a rational periodic weight $c_{hk}(x,y)$ for
each pair (one common modulus $M$ divisible by $D$). For $h=k$ always
symmetrize under interchange of $x,y$. Put
$$
 S(a)=\sum_{h,k}\sum_{\substack{x,y>0\\hx^2+ky^2=a}}c_{hk}(x,y),
 \qquad Y=\sum_{a>0} S(a)b^{-\lfloor a/D\rfloor}.
$$
Every finite rational combination of products of two unilateral sums
$\sum_{m>0}u(m)b^{-\lfloor m^2/d\rfloor}$ with rational periodic $u$
is of this form, even with **different** $d$'s. Take a common multiple
$D$ of the denominators, write $D/d=h e^2$, put $x=em$ and impose
$e\mid x$. The change from separate floors to the joint floor costs a
periodic factor of $1$ or $b$, invariant under the coordinate signs.

* If even one symmetrized weight changes under either coordinate sign,
  $Y$ contains every fixed word at least $\gg N(\log\log N)^l/\log N$
  times through $N$ for every fixed positive integer $l$. The same
  conclusion holds when all signs are invariant but the full-plane
  weighted sum at some positive norm $a$ is nonzero.
* In the remaining case $Y$ is a linear combination of **bilateral**
  unary square sums and a rational constant. Indeed at each positive
  norm the first-quadrant sum is minus a quarter of the total axis
  weight. In the first case arbitrary additive errors with the sparse
  coefficient hypothesis of [quadratic words](20261228-quadratic-words.md)
  are allowed, and its lag and morphic comparison conclusions hold too.

Consequently under the [algebraic-nome input](20261227-modular-digits.md),
**any** identity expressing $\pi$ in this class plus rational constants
and bilateral unary square sums with rational periodic weights
and exponents of the form $\lfloor h x^2/D\rfloor$ would force every word. The exceptional
case would be algebraic over the modular field at $1/b$, forbidden by
that input. Bilateral unary summands in the first case are sparse errors.
This implication does not show that such an identity exists.

There is also a direct exclusion for the coefficients of $\pi$ under
that input. No nonzero finite constant linear combination of shifts of its digits can eventually
equal
$$
       p(n)+\sum_{a=Dn}^{Dn+D-1}S(a)
$$
with $p$ periodic. The first case gives arbitrarily large absolute values of individual
coefficients of the grouped series by the isolation below, contradicting
boundedness. In the remaining case apply [modular digits](20261227-modular-digits.md)
to the bilateral unary series. For the floors split the root into classes
modulo $D$, absorbing the constant residue correction in the quadratic.
This argument works even if the symbol of the filter vanishes at $b$.

## Rotating several forms at once

For a pair write $g=\gcd(h,k)$, $d=hk/g^2$, and regard a point as
$z=\sqrt h\,x+i\sqrt k\,y$. For each of the distinct $d$ one can prescribe
an arbitrary open interval of angles modulo $2\pi$. Then $\gg T/\log T$
rational primes $p\in(T,2T]$ admit, simultaneously for each $d$, an element
$$
   \gamma_d=A+i\sqrt d\,B,\quad A,B\in\mathbb Z,\quad
   A\equiv1,\ B\equiv0\pmod M,\quad |\gamma_d|^2=p,
$$
with argument in the prescribed interval for $d$.

Indeed form the compositum $K$ of the imaginary quadratic fields
$K_d=\mathbb Q(i\sqrt d)$, with group $G$ of order $r$. For one embedding
from each conjugate pair specify the argument $u_\sigma$ of a prime
element $\beta$. The argument of $\gamma_d=N_{K/K_d}\beta$ is
$\sum_\sigma\chi_d(\sigma)u_\sigma$, where $\chi_d$ is the sign of the
action on $i\sqrt d$. The rows are orthogonal since the characters on
$G$ are distinct and all odd under complex conjugation. Thus one may
choose the angles in all fields independently. Use
[Mitsui's theorem as stated by Kai, Theorem 1.2.1](https://arxiv.org/pdf/2209.11816#page=2)
for $\beta\equiv1\pmod{2M\mathcal O_K}$ in a product of small open rectangles
around those directions, scaled by $T^{1/r}$ so $T<N\beta<2T$.
The relative norms are $1$ modulo $2M\mathcal O_{K_d}$, giving the
desired integral coordinates. Each prime ideal has boundedly many
generators in these boxes because the quotient is a unit with all
conjugates bounded by a fixed constant. Norms of residue degree $>1$
contribute $O_K(\sqrt T)$ ideals, and each rational prime accounts for
at most $r$ prime ideals.

For $p\nmid 2ahk$ every point of norm $ap$ has a unique factorization
as a point of norm $a$ times $\gamma_d$ or $\bar\gamma_d$. Multiplication
acts on coordinates by
$$
 (x,y)\longmapsto (Ax-(k/g)By,\ Ay+(h/g)Bx)
$$
and preserves residues. Conversely $\sqrt h\,z=h x+i\sqrt d\,g y$ is an
algebraic integer of norm $hap$, divisible by exactly one of the two
prime factors of $p$. Division gives coordinates of denominator dividing
$p$ by the displayed matrix and its conjugate divided by $p$. Integrality
in the quadratic field clears that denominator since $p\nmid 2hk$.
With $p^J$ in place of $p$, the same argument gives the $J+1$ choices
$\gamma_d^i\bar\gamma_d^{J-i}$ for $0\le i\le J$.

## Detecting a nonzero norm

Let $F_{a,d}(\theta)$ sum $c_{hk}(x,y)$ over all points on the **full**
norm-$a$ shells for this $d$ for which $e^{i\theta}z$ is in the open
first quadrant. Away from the finitely many boundary angles,
$$
     S(ap)=\sum_d(F_{a,d}(\theta_d)+F_{a,d}(-\theta_d)).
$$
Suppose a coordinate sign changes some weight. By periodicity take
$x,y>0$ witnessing the change and $a=h x^2+k y^2$, $\phi=\arg z$.
For $h<k$ the jumps of $F_{a,d}(\theta)+F_{a,d}(-\theta)$ at
$-\phi$ and $\pi/2-\phi$ are respectively
$$
       c_{hk}(x,y)-c_{hk}(x,-y),\qquad
       c_{hk}(-x,y)-c_{hk}(x,y).
$$
Indeed at the first angle $z$ enters and $\bar z$ leaves, and at
the second $z$ leaves and $-\bar z$ enters. No other form can put a
point at these directions on this circle. Equality of a nonzero
coordinate $\sqrt h\,x=\sqrt{h'}\,x'$ forces $h=h'$ by squarefreeness.
A perpendicular point would require the reversed pair $(k,h)$.
When $h=k$ the perpendicular points double both jumps by symmetry
of the weight. Thus at least one jump is nonzero. Vary this angle
alone, holding all others off their boundaries, and select regular
angles giving a nonzero sum.

If all weights are invariant under sign changes, the two sectors at
opposite angles together receive half the full weight at regular angles,
by grouping the four sign choices (two on the axes). Thus a nonzero
full sum likewise supplies regular angles giving a nonzero sum.
In either case choose a sufficiently large prime as above to obtain
$a_0=ap$ with $S(a_0)\ne0$ and **no axis point** on any shell at $a_0$,
since the prime divides $a_0$ to exponent one and divides no $hk$.

## Isolation and carries

Use the [quadratic word argument](20261228-quadratic-words.md#choosing-the-coefficient-that-forces-a-word)
with $a_0$ in place of $a_*$, $D$ in place of its floor denominator,
and the simultaneous primes above with all angles small positive.
Use a common positive integer $B_0$ to clear the weights and
all sparse error denominators. With one fixed prime $P$
to exponent $J$, a product $p$ of $l$ distinct small primes and one
large prime $q$, the norm $a_0 P^J pq$ contributes exactly
$$
                 2^{l+1}(J+1) B_0 S(a_0)
$$
at $n=\lfloor a_0P^Jpq/D\rfloor$ to the cleared series.
Choose the angle intervals after $J$ so that all $(J+l+1)$ rotations
preserve the open quadrants of all the original points. As in that argument, write $H=a_0P^J$, take the $l$ primes
in $(2HM,X^{1/(20l)}]$ beyond all excluded primes and take
$X<pq\le 2X$. Unique factorization of the rational integers and
the distinguished large factor $q$ give distinct norms. All primes
are $1\bmod D$, so the floor indices are distinct too. One may prescribe $J$
arbitrarily large, or choose it to place this coefficient divided by
$B_0 b^w$ in the common arc for all carry residues, as in the cited proof.

Here are the changes required to the off-center estimates in that proof.
Fix a form and exclude from the candidate prime factors all primes
dividing $2hk$. At any fixed nonzero offset $j$, the norm
$a_0P^Jpq+j$ cannot be represented if it has valuation one at a prime
inert in $K_d$ and coprime to $2hk$. Indeed the corresponding binary
form modulo that prime has only the trivial zero. The same fixed
progression argument applies since the inert primes have divergent
reciprocal sum by the prime number theorem in arithmetic progressions.
Take the finite union over the forms and offsets, including nonzero
offsets in the same floor cell. This leaves arbitrarily large isolated
coefficients as claimed.

For the average-tail estimate (3) there, replace $u^2+v^2$ by
$hu^2+kv^2$ and include $2hk$ among the excluded prime factors.
There are still at most $2^l p$ residue pairs modulo $p$. At sieve
primes $r$ the local density is
$(r-(\frac{-hk}{r}))/r^2$ by the same split-product or field-norm
count. The lower bound on $r\omega(r)$ and the lattice error estimates
are unchanged. There are boundedly many forms and offsets for each
cell and the individual and cumulative absolute coefficient bounds
remain $O(\sqrt{n+1})$ and $O(N)$. This proves the asserted carry,
lag and morphic conclusions, with the same sparse error tolerance.

## An independence consequence without a period conjecture

Fix $D,M$ and take the numbers
$$
  L_{h,r}=\sum_{x>0}(\mathbf1_{x\equiv r\bmod M}-
             \mathbf1_{x\equiv-r\bmod M})b^{-\lfloor h x^2/D\rfloor},
  \qquad 0<r<M/2
$$
for distinct positive squarefree $h$. Every rational polynomial of
degree exactly two in a finite subfamily has every word. Its quadratic
part gives a nonzero odd-in-each-coordinate weight, since the residue
supports are disjoint up to sign and the floor factor is even and
nonzero. Its linear and constant parts are sparse errors. In particular
the distinct quadratic monomials are linearly independent over the
rationals even modulo the space of sparse errors allowed above.
