# Polynomial relations for the digit series in many characteristics

**Label** — `proof sketch`. Use the classical approximation measure for
$\pi$ of Fel'dman as stated by [Roy–Waldschmidt, pp. 382–383](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/xq22667638726378.pdf#page=5).
No December preprint is needed. Fix an integer base $b\ge2$ and let
$F(z)=\sum_{n\ge0}x_n z^n$ be the fractional digit series of $\pi$
indexed from zero, so $F(1/b)=b(\pi-3)$.

Take positive integer bounds $h,d$ and large $N$ such that
$$
          d\log(2d)\big(h+d\log N\big)\le c_b N.                \tag{1}
$$
For sufficiently small $c_b>0$ the $(h+1)(d+1)$ columns
$$
        z^i F(z)^j\bmod z^N,\qquad 0\le i\le h,\quad 0\le j\le d
$$
are independent over $\mathbb Q$. For each prime $p$ take the largest
$a_p\ge1$ for which some polynomial of these bidegrees, with at least
one coefficient a unit modulo $p$, satisfies
$$
                P(z,F(z))\equiv0\pmod{p^{a_p},z^N}.
$$
Set $a_p=0$ if none. Then
$$
                        \sum_p a_p\log p\ll_b d\log N .        \tag{2}
$$
The polynomial may depend on the prime. Over a finite field extension
of $\mathbb F_p$ the same independence holds when $a_p=0$, since
matrix rank is invariant under field extension.

For example take $h=\lfloor\sqrt N\rfloor$ and
$d=\lfloor c\sqrt N/\log N\rfloor$. Outside primes of total log
weight $O_b(\sqrt N)$, the first $N$ terms cannot even satisfy a
truncated algebraic equation of total degree $\le d$. This is within
a logarithm of the universal upper bound, since more than $N$
monomials are available by total degree $\lceil\sqrt{2N}\rceil$.
The same exceptional primes work for **all** starts $0\le u\le\log N$
using the next $N$ digits, by decreasing $c$ if necessary. Indeed,
substitute $z^{-u}(F-F_{<u})$ for the tail series and clear $z^{ud}$.
The degree in $z$ increases by at most $ud$, and a nonzero polynomial
over the residue field stays nonzero. The same proof allows arbitrary
replacement of the first $u$ coefficients. At fixed $d$ one may instead
take $h\asymp_{b,d} N$ and allow starts up to a sufficiently small
constant times $N$, testing the enlarged box once. Now only $O_{b,d,\delta}(1)$ primes $p\ge N^\delta$
can be exceptional, for any fixed $\delta>0$.

## The arithmetic input

For any nonzero integer polynomial $B$ of degree $\le m$, $m\ge1$,
and maximum coefficient modulus $H$, one has
$$
  -\log|B(\pi)|\ll m\log(2m)\big(\log(2H)+m\log(2m)\big).       \tag{3}
$$
Here are details from the cited approximation measure. For each
nonconstant primitive irreducible factor $A$ of degree $l$ and Mahler
measure $M$, take its root $\alpha_1$ nearest to $\pi$. Its absolute
logarithmic height is $(\log M)/l$. Fel'dman's bound gives
$$
    -\log|\pi-\alpha_1|
       \ll l\log(2l)\big(\log M+l\log(2l)\big),
$$
raising the degree and height parameters to the fixed minima if needed.
The nonzero integer discriminant and
$|\alpha_i-\alpha_j|\le2\max(1,|\alpha_i|)\max(1,|\alpha_j|)$
for $i,j>1$ give
$\prod_{j>1}|\alpha_1-\alpha_j|\ge 2^{-l^2} M^{1-l}$.
Use $|\alpha_1-\alpha_j|\le2|\pi-\alpha_j|$. Summing over factors
with multiplicity proves (3), since Mahler measure is multiplicative
and $M(B)\le H\sqrt{m+1}$.

## Multiplying a small relation before taking determinants

Suppose first a rational relation exists in the stated box.
In the doubled box of bidegree $(2h,2d)$ there are at least
$(h+1)(d+1)$ independent relations by multiplying it by the original
monomials $z^iY^j$. The rank is thus at most $3/4$ of the number
$U=(2h+1)(2d+1)$ of columns. All entries through index $N-1$ have
absolute value at most $(bN)^{2d}$. Pigeonholing vectors of integers
in $[0,M]^U$ by their images on independent rows, with
$M=\lceil(3U(bN)^{2d})^4\rceil$, gives a nonzero relation $A(z,Y)$
of height $\le M$. Indeed there are at most
$(3U(bN)^{2d}M)^{3U/4}<(M+1)^U$ images.

Divide out every common factor $1-bz$ from the coefficients in $Y$.
This preserves order of contact at zero, integrality by primitivity,
and the height bound by division from the top degree. Hence
$B(X)=b^{2h} A(1/b,b(X-3))$ is nonzero integral with
$\log H(B)\ll_b h+d\log N$. On $|z|=b^{-1/2}$ the digit series is
bounded in terms of $b$. The zero of order at least $N$ and the
maximum principle give
$$
          |B(\pi)|\le b^{-N/2}\exp(O_b(h+d\log N)).
$$
This contradicts (3) and (1) with $c_b$ small enough.

Apply this characteristic-zero conclusion also to the doubled box,
decreasing $c_b$ once. Fix a nonzero $U$-row minor $\Delta$ there.
Its log modulus is $O_b(Ud\log N)$ by the entry bound. A witness
modulo $p^a$ has $(h+1)(d+1)$ monomial multiples in the doubled box
independent modulo $p$ as polynomials, since multiplication by the
reduction is injective. Complete their coefficient vectors to an
integer matrix invertible modulo $p$. Right multiplication of the
minor matrix by this matrix makes those columns divisible by $p^a$.
Hence $p^{a(h+1)(d+1)}$ divides $\Delta$. Summing proves (2).

## Actual word indicators and the three-pair alternative

Fix $k\ge1$ distinct nonnegative offsets $s_1,\ldots,s_k$. Let $R$
be the number of recurrent digit tuples at this shape and set $r=R-k$.
Here $r\ge1$ since a rational affine relation on all recurrent labels
would give a linear recurrence on a tail and hence eventual periodicity.
For each large $N$ one can choose $k+1$ affinely independent **recurrent**
labels such that the series of their individual occurrence indicators
all have no relation through precision $N$ of bidegrees $(e,e)$, with
$$
                 e=\left\lfloor c
                    (\sqrt N/\log N)^{1/r}\right\rfloor .
$$
This holds over $\mathbb Q$ and simultaneously modulo every prime
outside **one set of log weight $O(e\log N)$**. The chosen labels
are independent of the prime. Constants may depend on the fixed shape
and base. The tests use $N$ starts and may read beyond position $N$.

First work over $\mathbb Q$, testing bidegrees $(2e,2e)$. Suppose
the recurrent labels passing the independence test fail to span.
Enlarge them within the recurrent set to affine dimension $k-1$
and choose a nonconstant rational affine form vanishing there.
Evaluated at the digit tuples its series $S$ is a fixed polynomial
from transient labels plus a linear combination of at most $r$ other
indicator series, each satisfying a truncated equation. On the other
hand
$$
             S(z)=A(z)F(z)+B(z)
$$
with fixed rational functions of bounded degrees and $A\ne0$, by the
distinct offsets and the nonzero linear part. The form may be taken
from a finite list.

Two series satisfying nonzero truncated equations with bidegrees
$(h_1,d_1),(h_2,d_2)$ have a sum satisfying one of bidegrees at most
$(h_1d_2+h_2d_1,d_1d_2)$. Take the resultant in $Y$ of the first
polynomial at $Y$ and the second at $Z-Y$. It is nonzero over
$\mathbb Q(z)$ since $Z$ is an indeterminate. The degree bound in $Z$
follows by factoring over an algebraic closure, and the degree bound
in $z$ by the determinant. The Bézout identity preserves vanishing
modulo $z^N$, even with a nonunit leading coefficient. Constant
nonzero scalings preserve the bounds. Thus $S$ satisfies an equation
of both degrees $O(e^r)$, including its polynomial correction.
Substituting $A F+B$ and clearing denominators gives the same order
of bounds for $F$, contradicting (1) for small $c$. This proves the
affine basis assertion over $\mathbb Q$. Apply the minor argument
of (2) to each chosen indicator separately, using the independence
already obtained in its doubled box. This gives the asserted common
exceptional set.

If exactly three adjacent pairs recur, all three indicators therefore
reach $e\asymp\sqrt N/\log N$. In fact **every** function on pairs
nonconstant on the recurrent triple, with values chosen arbitrarily
in the residue field, reaches this bound with the same exceptional
primes of total log weight $O_b(\sqrt N)$. Indeed the triple has
the form $aa,ac,ca$ with $a\ne c$ by strong connectivity and
irrationality. Over any characteristic $p>b$ these points are
affinely independent. Such a function is affine on them, so its
series is $A F+B$ as above with $A\ne0$, even for varying field
coefficients. The finitely many earlier positions cost bounded degree
in $B$. Thus (1)–(2) for $F$ suffice simultaneously. This includes
the binary change mask and either oriented change. For instance,
an infinite sequence of scales violating this log-weight bound for
the change mask alone would force a fourth recurrent pair.

## Controls and scope

The three-pair stream with single ones at $j!$ for $j\ge3$ and
zeros elsewhere fails the independence conclusion under (1) already
in degree one. Through precision
$N=(j+1)!$ its digit series is a polynomial of degree $j!$.
In contrast, concatenate the independent equiprobable decimal blocks
$11,12$. Almost every such real satisfies (3) in place of $\pi$
and hence passes these tests while having exactly three recurrent
pairs. Indeed any interval of length $\eta$ has probability
$O(\eta^{(\log_{10}2)/2})$ by counting fixed blocks. The number
of integer polynomials of degree $l$ and height at most $e^u$
is $\le\exp(O(l(u+1)))$ for integers $l,u\ge1$. The sum of the
probabilities of approaching any of their roots within
$\exp(-C l(u+1))$ is finite for sufficiently large $C$.
Borel–Cantelli and almost sure transcendence thus give the nearest-root
bound needed above, since height is at most $2^l$ times Mahler
measure. The harmless integer part changes only the affine substitution.

This excludes families of finite-field algebraic comparisons even
when their equations vary with both the field and the precision.
It does not settle a fixed small characteristic, rule out arbitrary
polynomial-growth morphisms, or supply a fourth pair for $\pi$.

## A finite test with no exceptional primes

**Label** — `experiment`. Run
`python workflows/experiments/pi_digit_polynomials.py` from the repository root
with Python 3.10 or later. Machin's formula and alternating series
bounds certify the first 129 fractional digits. At $N=128$ and
$h=d=9$ there are 100 columns. For the digit series itself two
maximal minors have gcd one. For the indicator of a strict rise
$x_i<x_{i+1}$ the gcd reaches one after eight minors. Hence for
these finite tests the columns are independent in **every**
characteristic. The determinants use fraction-free integer elimination.

The indicator $C$ of any change starts with 23 ones. Consequently
$(1-(1-z)C)^6$ vanishes through this precision in every characteristic.
This shows the cost of a long initial run even on actual digits.
The Thue–Morse parity control instead has an exact relation in
characteristic two by splitting even and odd indices, checked here
through the same precision. Neither the finite ranks nor their
failure identifies any recurring pair of $\pi$.
