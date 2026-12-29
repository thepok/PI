# Signed polynomial expansions of π and its reciprocal

**Label — proof sketch, conditional on the collision estimates below.**
Fix an integer base $b\ge2$ and let $R(k)$ count the different
length-$k$ words occurring infinitely often in a digit expansion.
If $\pi$ and $1/\pi$ are both morphic in this base, **at least one**
has
$$
                     R(k)\gg k^{1+\epsilon}
$$
for some fixed $\epsilon>0$. This also holds for two fixed
nonconstant rational fractional linear images with distinct poles.
The conclusion allows both to be morphic. It makes no prediction
of an individual digit or a fourth adjacent pair.

We use the integer Subspace Theorem and the morphic classification
as in [quadratic locations](20261229-quadratic-locations.md#exclusion-of-morphic-pairs-with-few-recurrent-words).
In particular the [recurrent language dichotomy](20261228-sparse-progressions.md#a-dichotomy-for-the-recurrent-language)
reduces the task to excluding two polynomial-growth expansions
with $R(k)=O(k)$. We show that for any two irrational numbers
$x,y$ with such expansions the expression
$$
                 w=Axy+Bx+Cy+F,\qquad A\ne0
$$
cannot vanish for rational $A,B,C,F$. The two proposed images
would violate this by their nonaffine rational relation.

**Dependencies.** When both degrees are two this follows from
[growing quadratic words](20261229-growing-quadratic-words.md),
including for signed profiles and sparse digit substitutions.
In the remaining cases the estimates use
[polynomial volume](20261228-polynomial-volume.md) in degrees
at least five, and [polynomial collisions](20261228-polynomial-collisions.md)
in degrees three and four, including its **unaudited**
four-polynomial and local trace arguments. The last two sections
on mixed leading coefficients extend those arguments and inherit
their qualification. We do not regard those inputs as verified.
No such collision input is needed for two quadratic degrees or
for degree two paired with a higher degree.

## Unequal degrees and the remaining equal-degree cases

Assume now that both morphic expansions have $R(k)=O(k)$.
Use [quadratic locations](20261229-quadratic-locations.md#exclusion-of-morphic-pairs-with-few-recurrent-words)
for the exclusion of exponential growth and the polynomial row
description. As there, each input has a rational constant plus a
series
$$
                    \sum_{i,m} c_{i,m} b^{-\lfloor P_i(m)\rfloor},
$$
where $i$ ranges over a finite list, $m$ runs through sufficiently
large positive integers, the rational weights are periodic in $m$,
and the rational position polynomials for that input have a common
degree and positive leading coefficient. This follows by assigning
the signed discrepancy coefficient to each row cluster. We use
$d,e$ for the degrees of the two presentations in this section.

As in [polynomial volume](20261228-polynomial-volume.md#a-transcendental-count),
merge polynomials differing by a rational affine change of argument
with positive slope and an additive constant. In unequal degrees
merge within each list. In equal degrees merge jointly and retain
two weights on each label, allowing either to be zero. In detail,
use one representative $P$ per class. Replace it by $P(T/m_0)$
with $m_0$ clearing all argument denominators. A term from
$P(rT+s)+t$ goes to the progression $m_0(rT+s)$ and the difference
of floor exponents gives a periodic rational factor. Bounded initial
adjustments are rational. If all leading coefficient ratios in a list
are $d$th powers of rationals for the common degree $d$, first rescale
the arguments of the representatives rationally to make all
leading coefficients equal. This applies within each separate
list, and also to the joint list when the leading ratio is a
rational $d$th power. In all cases choose a common $m_0$.
Irrationality prevents either weight list from vanishing eventually.

Use the following within-list estimate in degree $d\ge3$.
For any fixed shift $j$ the count of
$$
             P_i(a)+P_k(c)=P_l(s)+P_t(v)+j
$$
through index $X$, except identical unordered pairs of labels
(polynomial and index), is $o(X^2)$. In degrees three and four
use [polynomial collisions](20261228-polynomial-collisions.md)
with the common leading coefficient just arranged. Its integer
translations force identical labels by the merging and the
nonzero degree. In higher degrees use
[polynomial volume](20261228-polynomial-volume.md#several-polynomials-of-the-same-degree-dge5).
All applications to floors use only finitely many rational shifts,
by clearing fixed denominators, and are unchanged by constant
multiples of the index bound.

For $2\le d<e$ write $X=N^{1/d},Y=N^{1/e}$. The claim is that
among cross pairs of labels with indices $O(X),O(Y)$, all but
$o(XY)$ have exponent sum at distance greater than any prescribed
fixed constant from every other cross pair in these boxes. The two
labels are ordered by input. Write $T(t)$ for the number of ordered
pairs of **different** first-list labels having floor difference
$t$, and $S(t)$ likewise for the second list. The contribution with
one label unchanged is $O(X+Y)$ because different labels within
one list have only finitely many bounded differences. Indeed their
common leading term forces indices within bounded distance, and a
fixed index displacement leaves a nonconstant polynomial unless
the labels coincide.

For any fixed integer shift $j$ the remaining count is
$\sum_t T(t)S(t+j)$. When $d\ge3$ the within-list estimate gives
$$
       \sum_t T(t)(T(t)-1)=o(X^2),\qquad
       \sum_t S(t)^2=O(Y^2).
$$
Indeed two distinct representations of one difference give a
nontrivial equality of pair sums, since neither difference uses
the same label twice. The support of the shifted $S$ has size
$O(Y^2)=o(X^2)$. On this support the sum of $T(t)^2$ is
$o(X^2)$ using $T^2\le 2T(T-1)+1$. Cauchy–Schwarz proves the claim.
For $d=2$, complete squares at the common leading coefficient.
Each fixed difference gives finitely many equations $u^2-v^2=k$
with positive affine integer arguments and $|k|=O(N)$.
The zero case requires equal centered arguments and hence
equivalent position polynomials, forcing the same label after
merging. Otherwise the divisor bound gives
$T(t)\ll_\epsilon N^\epsilon$, enough since
$Y^2N^\epsilon=o(XY)$ for sufficiently small $\epsilon$.

When $d=e\ge3$ with the common-leading normalization available,
or $d=e\ge5$ regardless of leading coefficients, use the within-list
estimate on the joint list. It directly gives the same isolation
conclusion for **unordered** pairs with $X=Y$. The case $d=e=2$
uses the separate word argument linked above. For degrees three
and four with distinct leading power classes, the sections below
supply the same isolation for ordered cross pairs.

## Detecting one isolated term

In every case with isolation, clear the fixed rational denominators
in $w$. The terms from the two individual series and the rational
constant contribute $O(X+Y)$ sites through $2N$, with bounded
integer coefficients. There are $\gg XY$ pairs with sum in
$[N/3,2N/3]$ and nonzero integer product coefficient. Indeed in
unequal degrees take a positive-density residue class of active
indices on each side and individual exponents between $N/6$ and
$N/3$. In equal degrees use two distinct labels from one joint
residue type with both weights nonzero if possible, giving twice
their product. Otherwise choose one active type from each disjoint
support. All combined pair coefficients are bounded by a fixed $M$.

Take a sufficiently large fixed separation $3L$ and boxes large
enough to include all pair sums through $2N$. Discard every pair
through $2N$ near another pair, at total absolute coefficient cost
$o(XY)$. Retain nonzero terms separated by more than $3L$ and
put all remaining terms, including the individual series, in an
error series. As in [polynomial volume](20261228-polynomial-volume.md),
the sum of absolute future-error tails over shifts $0\le i<N$ is
$o(XY)$ by geometric summation and polynomial growth beyond $2N$.
At a retained exponent $n\in[N/3,2N/3]$ of coefficient $c$, use
$i=n-1-\max\{a\ge0:b^a\mid c\}$. This term alone has distance
at least $1/b$ from an integer after multiplying by $b^i$.
The earlier retained terms are integral and all later retained
terms cost less than $1/(3b)$ for $L$ large in terms of $M,b$.
The $\gg XY$ shifts are distinct, so at some such shift the error
tail also costs less than $1/(3b)$. Thus $w$ cannot vanish.

In particular the nonaffine rational relation of the two proposed
streams is impossible once isolation is available.
This argument uses the full signed discrepancy profiles, without
a one-sidedness assumption.

## Further exclusion of the common cubic degree

Here is a further argument conditional on the cubic local facts in
[polynomial collisions](20261228-polynomial-collisions.md#the-two-local-facts).
It removes the remaining cubic case, leaving just the quartics.
Let the two common leading coefficients $a,b'$ be in different
rational cube classes. We need the qualitative collision estimate
for an equality
$$
          P_1(x)+Q_1(y)=P_2(x')+Q_2(y')+j
$$
for fixed $j$, the two $P$'s having leading coefficient $a$ and
the two $Q$'s leading coefficient $b'$. We may take the families
unchanged by any joint merging across the two lists, since such
equivalences are impossible. Remove the identical cross pairs.

Following the linked proof, write $W_i(t)$ for normalized additive
sums and $T_i=|W_i|^2$ on nonzero frequencies. Use primes
$p\equiv1\bmod3$ where $a/b'$ is not a cube, a set with divergent
sum of reciprocals. Indeed the splitting field of $X^3-a/b'$ has
group $S_3$ by irreducibility and the negative discriminant.
Its three-cycles have positive Dirichlet density by
[Chebotarev](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=6)
and fix the cube roots of unity but no root.

For **every cross pair of polynomials**, $\mathbb E(T_i-T_k)^2\gg1$
on these primes.

* A depressed polynomial $a x^3+A x$ with $A\ne0$ has the nonpure
  local law in the linked proof, since one only changes $t$ by the
  factor $a$ in the monic law with parameter $A/a$. Its adjoint
  wild parameters are $0,\pm2v$ with $v^2=-4A^3/(27a)$ by this
  same scaling. These sets cannot agree between the two leading
  coefficients at large primes since equality of the rational
  invariants would require $a/b'$ to be a cube. Thus the same
  orthogonality of irreducible adjoints applies. Nonpure versus
  pure is separated by their means.
* For two pure cubics let $\chi$ be a cubic character. Apart from
  a unit phase, $W_a(t)$ is the sum of $u\chi(at)$ and its conjugate
  for a unit $u$ independent of $a,t$, by the two normalized Gauss
  sums and $\chi(-1)=1$. Thus $T_a=2+2\Re(u^2\chi(at)^2)$.
  Multiplying the phase by a nontrivial cube root yields mean
  squared difference six.

For clarity, these cross comparisons suffice in the qualitative
sieve of the linked proof. For a signed pair from the same list,
the integer value counts have $\ell^2$ norm $O(X)$ and, after
removing identical-label cancellations in differences, differ
from bounded counts by $o(X)$ in $\ell^2$, by the same-list
collision bound above. For a cross pair apply the modular affinity
test to the two self-difference laws. The displayed lower bound
gives (2) there by Parseval. The overlap of their integer supports
has size $o(X^2)$ by the fixed-modulus sieve. Off zero their counts
may be replaced by indicators up to $o(X)$ in $\ell^2$ by the
single-polynomial bound, omitting bounded initial arguments for
injectivity. Thus every signed cross-pair count is itself within
$o(X)$ of indicators in $\ell^2$, by counting ordered distinct
representations of the same integer. Omitted bounded initial
arguments cost $o(X^2)$ as in the linked proof.

It remains to separate supports in some partition of the four
polynomials. If all are nonpure, or both pure and nonpure occur,
the three-partition limiting-law proof there works unchanged, using
one cross comparison in the first case and the finite pure laws
in the second. If all are pure, use the partition of the two $P$'s
against the two $Q$'s. The two products of square roots of the
$T_i$ are exactly $T_a$ and $T_{b'}$, which have mean squared
difference six. Thus some partition works on a set of primes with
divergent reciprocal sum. Shifts affect only phases. Identical-label
cancellations in this partition cost $o(X^2)$ unless both pairs
cancel, since a bounded count plus $o(X)$ in $\ell^2$ is pointwise
$o(X)$. Double cancellation at a balancing shift is precisely the
excluded identical cross pair. The support bound and Cauchy–Schwarz
now give $o(X^2)$ surviving solutions. This supplies the remaining
isolation estimate for degree three.

## Mixed quartic leading coefficients

Take two finite lists of rational quartics with common positive
leading coefficients $a$ and $b$ respectively, with $b/a$ **not**
a rational fourth power. The letters $a,b$ here are coefficients,
not the digit base. As in the preceding argument, merge distinct
polynomials within each list that agree after a positive rational
affine change of argument and a shift of the output. A label means
a polynomial and a positive integer index. For fixed $j\in\mathbb Q$
we claim that
$$
          P_1(x)+Q_1(y)=P_2(x')+Q_2(y')+j                       \tag{1}
$$
has $o(X^2)$ solutions in $[1,X]^4$ after removing identical
cross pairs. Here $P_i$ are in the first list, $Q_i$ in the second.
Clearing denominators and a finite number of shifts also treats
the floor exponents. This gives exactly the isolation estimate for
the ordered cross pairs. There is no cross-list equivalence by the
leading ratio.

We use the qualitative version of the support sieve in
[polynomial collisions](20261228-polynomial-collisions.md#a-quantitative-sieve-for-mixed-shapes).
For two sums or differences, take their laws $\mu_p,\nu_p$ on
independent uniform arguments modulo $p$, including any specified
shift. If $\sum_y(\mu_p(y)-\nu_p(y))^2\gg p^{-2}$ on primes
of divergent reciprocal sum, their integer supports in the boxes
have intersection of size $o(X^2)$. Indeed every atom is $\le4/p$,
so the affinity $\sum_y\sqrt{\mu_p(y)\nu_p(y)}$ is at most
$1-c/p$. For a fixed finite product of the primes the upper
limit of the normalized intersection size is bounded by the
product of the affinities, by counting input pairs per residue
and using the Chinese remainder theorem. Then enlarge the product.
Fixed rational coefficients are cleared first. This also applies
to a fixed enlargement of the boxes, and removing pairs can only
decrease support.

## Pure quartics

A quartic is pure if after centering the argument it is a fourth
power times its leading coefficient, plus a constant. For a pure
cross pair and either sign the integer value counts, after dropping
bounded initial indices, are within $o(X)$ in $\ell^2$ of indicators.
Indeed center the arguments and clear fixed denominators, obtaining
the form
$$
                  F(u,v)=A u^4\pm B v^4
$$
on positive indices in a box of side $O(X)$, $A,B$ positive integers
with $B/A=b/a$. We may enlarge to all such positive integers for the
count of collisions. For
$F(u,v)=F(u',v')$ the number of integral solutions off lines of the
corresponding projective surface is $o(X^2)$ by
[Stewart and Xiao, proof of Lemma 2.4, pp. 10–11, bound on $N_2$](https://arxiv.org/pdf/1605.03427#page=11).
The form has nonzero discriminant and the surface is smooth.
The bound counts nonprimitive points as well.

For clarity the lines contribute only the diagonal on a positive
box. On a line the four coordinates are linear forms in two
parameters. Fourth powers of at most four pairwise nonproportional
nonzero forms are independent by Vandermonde, so terms in each
proportionality class must cancel. There must be two classes to
give a line, hence two pairs and no identically zero coordinate.
At a positive integral point the ratios in each pair are positive
rationals. Thus they cannot mix the $A$ and $B$ terms and both
ratios are one. This proves the claimed approximation, since
$\sum (r-\mathbf1_{r>0})^2\le\sum r(r-1)$ for value counts $r$.

If all four polynomials in (1) are pure, use a common denominator
for their centered arguments. Up to the fixed constants (1) then
compares the same positive form $F=A u^4+Bv^4$ with itself at a
fixed integer shift $h$. At $h=0$ the diagonal just found gives
identical labels by merging. At $h\ne0$ take primes splitting
completely in the splitting field of $A T^4+B$, excluding the
finitely many bad primes and divisors of $h$. They have divergent
reciprocal sum by
[Chebotarev](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=6).
At residue zero the first count is $4p-3$. The shifted count is
$p+O(\sqrt p)$ by Hasse–Weil, since the nonzero level has smooth
projective closure $A u^4+Bv^4=\pm h z^4$. Thus the support sieve
applies. Cauchy–Schwarz and the preceding approximation give
$o(X^2)$ solutions.

## Comparisons with at least one nonpure quartic

We verify the following for each cross pair with at least one
nonpure polynomial. There is a set of primes $p\equiv3\bmod4$ of
divergent reciprocal sum on which
$$
                 \mathbb E(T_P-T_Q)^2\gg1,\qquad
  T_f(t)=\left|p^{-1/2}\sum_{x\bmod p}e_p(tf(x))\right|^2,       \tag{2}
$$
where $t$ is uniform and nonzero. On these primes every subsequential
limiting law of any of the four $T$'s has no mass at zero.
For this last assertion one simply rescales $t$ by the leading
coefficient to use the monic local facts of the linked proof.
A pure quartic gives $T=1$ on these primes, since the distribution
of fourth powers is that of squares.

Write the centered forms, ignoring constants, as
$$
         P=a x^4+A x^2+B x,\qquad Q=b x^4+C x^2+D x .
$$
For each individual trace argument we use its monic version at
frequency $at$ or $bt$ respectively. This dilation multiplies the
wild parameters by the same scalar and preserves irreducibility,
conductor bounds and individual moments.

* If $B,D$ are both nonzero, the two irreducible adjoint sheaves
  used in [the local facts](20261228-polynomial-collisions.md#the-two-local-facts)
  are inequivalent for all large primes. Indeed the projective
  comparison, removal of a linear twist, Fourier inversion and
  equivalence of the two polynomial covers in that proof would
  give $Q(x)=\pm P(mx+n)+c$ over $\overline{\mathbb F}_p$.
  These steps apply directly to the scaled polynomials, since
  Fourier transformation at $at$ is the transform for the cover
  with output multiplied by $a$. Centering gives $n=0$, the
  linear coefficients force $m=\pm D/B$, and the leading equation
  $b=\pm a(D/B)^4$ is impossible over the rationals, hence at all
  sufficiently large primes. Trace orthogonality gives (2).
* A non-even quartic has mean $1+o(1)$ and variance $1+o(1)$ by
  the irreducible adjoint. A nonpure even quartic has mean $2+o(1)$.
  These statistics and $T=1$ for pure quartics separate all
  remaining mixed types.
* Suppose both are even and nonpure. In the linked decomposition
  write $W=G+V$ for $P$, where
  $G=p^{-1/2}\sum_y e_p(t(ay^2+Ay))$ and $V$ inserts the quadratic
  character of $y$ in this sum. The rank-two twist $H=V/G$ has
  wild parameters $0,A^2/(4a)$. For $Q$ the corresponding pair is
  $0,C^2/(4b)$. If these invariants differ, they also differ up to
  sign for all large primes since both are positive rational numbers.
  Orthogonality of the rank-two terms and their duals to each
  other and to the irreducible rank-three terms in
  $T=2+\operatorname{tr}(\mathrm{Ad}\,H)+H+\bar H$ gives (2).
* Otherwise put $r=C/A$, so $b/a=r^2$. Neither $r$ nor $-r$
  is a rational square. Choose primes $p\equiv3\bmod4$ with $r$
  a nonsquare. They have positive Dirichlet density by Chebotarev
  in $\mathbb Q(\mathrm i,\sqrt r)$, a biquadratic extension.
  In the decomposition for $Q$ the substitution $y\mapsto ry$
  leaves the untwisted sum equal to $G$ and gives $-V$ for the
  twisted one, since $by^2+Cy=a(ry)^2+A(ry)$. Thus
  $T_P-T_Q=2(H+\bar H)$. The limiting mean square is eight,
  since $H$ and its dual are inequivalent irreducible sheaves
  by their nonzero wild parameter and its negative.

## Completing the sieve

For a cross pair with at least one nonpure member, Parseval and (2) give the support
sieve hypothesis for the two self-difference laws. The counts away
from zero for each self-difference differ from indicators by $o(X)$
in $\ell^2$ by the same-leading estimate, using the single polynomial
in question. For example, two different representations of a nonzero
difference give a collision outside the two trivial pairings of
sums. Take all indices beyond a fixed injectivity threshold.
Cauchy–Schwarz and the small intersection now bound their nonzero
cross-correlation by $o(X^2)$. This counts exactly the ordered
distinct representations of a signed mixed sum, summed over its
values. Hence all signed cross-pair counts are within $o(X)$ of
indicators in $\ell^2$, including the pure pairs by the first
argument.

Within each list the difference counts after deleting identical
labels satisfy the same approximation by the same-leading estimate.
Removing solutions to (1) with identical labels in one list costs
only $O(X)$ outside the trivial pairings. Indeed the other two labels
then differ in value by a fixed constant and admit only finitely many
such nonidentical pairs, since their indices differ by a bounded
amount, and the polynomials were merged. Bounded initial indices can
always be dropped for $o(X^2)$ cost. For instance, with one index
fixed, the other three give $O(X^{3/2})$ by Cauchy–Schwarz against
a signed cross-pair count of $\ell^2$ norm $O(X)$, also before
trimming by the self-difference energy bound.

If not all four polynomials are pure, choose **one** cross pair
with at least one nonpure member and the primes of (2) for this
pair. For the three partitions of (1) into two pairs, the sum of
the three quantities
$$
     \mathbb E(\sqrt{T_iT_j}-\sqrt{T_kT_l})^2
$$
stays bounded below on these primes. Otherwise pass to a limiting
joint law on $[0,9]^4$ by Weil. All four coordinates are positive
almost surely. Equality of every pair product with the complementary
product forces all four coordinates equal, contradicting (2).
Parseval and the reverse triangle inequality give the local sieve
condition for one partition at each prime, regardless of shifts or
signs. Some partition works on a set with divergent reciprocal sum.
Use the support sieve there and the count approximations just proved.
The product of two support indicators sums to $o(X^2)$ and replacing
either by the counts costs $o(X^2)$ by Cauchy–Schwarz. This proves
(1) with the required removals.

## Uniform shifts

The same argument gives $O(X^2(\log X)^{-\kappa})$ for some
$\kappa>0$ uniformly in $j$, using the quantitative form of the
linked sieve and of the equal-leading estimate. Indeed the prime
sets here have positive Dirichlet density, which gives reciprocal
sum $\gg\log\log Z$ through $Z$ by taking exponent $1+1/\log Z$
in the Dirichlet series and bounding the remaining prime tail by
Chebyshev's estimate. Take $Z=X^{1/(10m)}$ with $m$ as in the
linked sieve. Removing primes below $(\log X)^2$ and the prime
divisors of a nonzero shift of size $O(X^4)$ leaves the required
order. Larger shifts give no solutions after fixing the constant
in this cutoff, and shifts outside a fixed denominator grid are
impossible. The three partitions thus supply one partition
meeting the quantitative prime threshold. All support estimates
save a power of $\log X$, as do the count approximations by
Cauchy–Schwarz and the power saving off lines for pure quartics.
For a variable shift, after identical-label deletions the number of
representations of any fixed value by a within-list difference is
at most one plus the $\ell^2$ error. Thus the cost of a cancellation
in one list is still within the stated bound after decreasing
$\kappa$.

## Edit distance from morphic outputs

Take any two irrational numbers $x,y$ with polynomial-growth
morphic expansions of degrees $d,e$ in the same integer base,
each having $R(k)=O(k)$. Under the combined collision estimates,
the first $N$ fractional digits of every rational bilinear
expression $w=Axy+Bx+Cy+F$, $A\ne0$, have **edit distance** from
any prefix of any fixed morphic word of at least
$$
 \gg
 \begin{cases}
 N\log\log N/\log N,& d=e=2,\\
 N^{1/d+1/e},&\text{otherwise}.
 \end{cases}
$$
The implied constants may depend on all fixed data. The comparison
word can have arbitrary growth.

For $1/d+1/e<1$ put $r=1/d$, $s=1/e$. Split each merged grid by
the common period of its weights. A type $i$ has a constant weight
and counting asymptotic $c_i N^r$ or $c_i N^s$ through exponent
$N$, with $c_i>0$ algebraic by polynomial growth on the progression.
In equal degrees use joint types with a pair of weights.
By [polynomial volume](20261228-polynomial-volume.md#products-in-two-different-degrees),
ordered pairs of types $i,j$ from the two lists, counted up to
exponent sum $N$, have leading constant
$$
             c_i c_j\,\mathrm B(r,s)/(d+e)
$$
at scale $N^{r+s}$. This follows by integrating the two limiting
power densities over the unit triangle. Keep precisely the types
with nonzero coefficient. In equal degrees keep ordered pairs with
nonzero **combined** coefficient $a_i b_j+a_j b_i$ where $a_i,b_i$
are the two weights. In equal degrees divide the total by two, omitting identical
labels at lower order. A positive contribution always exists by the
residue-type argument in the signed product proof. The result is a
positive algebraic multiple of $\mathrm B(r,s)$ and transcendental
by the Schneider input in polynomial volume.

As in that note, clearing a fixed common denominator gives a bounded
integer at each isolated pair site. Discarding pairs within any
fixed distance of another pair costs $o(N^{r+s})$ in total absolute
coefficient mass by the isolation estimates. Linear terms cost
$O(N^r+N^s)$. The same last-nonzero test of polynomial volume now
counts one success per retained site up to $o(N^{r+s})$ errors.
Thus the [morphic counting argument](20261228-polynomial-volume.md#all-morphic-outputs)
applies with exponent $r+s$ in place of $2r$, proving the edit bound.

For $d=e=2$ the support of the quadratic convolution has density
zero, since after a fixed dilation it lies in finitely many
translates of values of $em^2+dn^2$ with the local denominator
notation of the quadratic argument. Use
[the quadratic location sieve](20261229-quadratic-locations.md)
and note also that the cumulative absolute coefficient sum is
$O(N)$ by direct pair counting. Thus the
[fixed-lag argument](20261228-quadratic-words.md#lag-disagreements-and-morphic-comparisons)
gives $o(N)$ disagreements at some fixed lag, whereas the nonzero starting shell in
[growing quadratic words](20261229-growing-quadratic-words.md#the-series-and-a-nonzero-starting-shell),
used with one small prime in [the fixed-word estimate](20261228-multiple-scales.md#isolation-and-carries), supplies $\gg N\log\log N/\log N$ at that lag. These counts
differ by at least the latter order from those of a fixed morphic
comparison prefix of the same length by the dichotomy in that
argument. Each insertion, deletion or substitution affects only a
bounded number of occurrences of this fixed-window test. An
arbitrary comparison prefix can be cut or extended to length $N$
at cost at most the original edit distance.
