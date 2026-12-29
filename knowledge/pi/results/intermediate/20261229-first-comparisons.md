# Comparing arbitrary probability laws on offsets

**Label — proof sketch.** Use the [interval rank](20261227-interval-rank.md)
input and the finite-alphabet [period bound](20261227-pi-affine.md#period-bound-using-the-finite-alphabet).
Fix a base $b$, $0<\theta<1$ and index fractional digits from zero.
For either $\pi$ or $1/\pi$ let $d_i$ be its digits. If just three
adjacent pairs recur in a stream one may take $d_i$ to be **any one
of its three pair indicators** instead. All the assertions below
apply simultaneously.

Take $H=\log X$. For sufficiently small $c_b>0$, set
$$
          r=\left\lfloor c_b(\log H)^3/(\log\log H)^2\right\rfloor.
$$
For every sufficiently large $X$, take **any two different probability
distributions** on $0,1,\ldots,r$. Slide them together on $d$ inside
$[X^\theta,X)$. Each weighted mean strictly beats the other somewhere.
There is **no** equality-of-means requirement on the offsets.
This is the first-order version of
[matched moments](20261229-matched-moments.md) on a shorter range.
Equivalently, on the hyperplane of zero-sum real coefficients,
the translated windows give both signs in every nonzero direction.

In fact for each fixed $0<\epsilon<1$, decreasing the constant
in $r$ in terms of $\epsilon$, there are at least $H^{1-\epsilon}$
disjoint intervals on each of which all comparisons work. Thus
there is one strictly positive law on all admissible starts in
any such interval making the expected digit **constant across
all offsets**, by the convex hull argument of matched moments.
One chooses the law separately for each digit or indicator stream.
The result does not force a fourth pair.

Here are three longer-range conclusions. Write $E$ for unit forward
shift, $P=(1-z)Q\ne0$ for the difference of the two laws, with
real coefficients, and $R=\deg P$.

* For any fixed $0<\rho<1$, all $R\le \rho\log_b X$
  work simultaneously if $Q$ has no nontrivial root of unity
  as a zero. This includes generic real comparisons on a full
  logarithmic range. More generally, if any comparison at
  this width, without the root condition, has just one weak sign on the whole tested interval,
  there must be $\omega(H)$ **different digit means of periodic
  stretches**, each with at least $X^\rho$ digits. Here the mean is taken
  over a full period.
  Each nonconstant Fourier mode of each periodic word is killed by
  $Q$. This is a restriction on exact frequencies in actual
  substrings.
* In fact, for $Q$ without nontrivial roots of unity, failure
  at any $R\le X^\rho$ forces a **consecutive interval of
  $\gg_b X$ starts whose length-$R$ words each occur exactly once**
  in the whole test. Thus all these comparisons work through
  $R\le\log_b X-O_b(1)$. On a three-pair tail one may use
  $R\le\log_\varphi X-O_b(1)$, $\varphi=(1+\sqrt5)/2$, by
  counting binary words with no consecutive markers.
* At every width $1\le R\le X^\rho$, even without a root
  condition, either all comparisons of width $R$ work, or the
  interval contains $\omega(RH)$ distinct length-$R$ words.
  Under the three-pair hypothesis, failure also requires
  $\gg X/R$ occurrences of **each** recurrent pair on the
  tested interval. Thus if even one of the three pair counts
  on this interval is $o(X/R)$, arbitrary first-order
  comparisons through width $R$ work for all three indicators
  and for digits.

Under the additional interpolation input of
[asymmetric jets](20261229-asymmetric-jets.md) and
[reciprocal jets](20261229-reciprocal-jets.md), replace
$\omega(H)$ and $\omega(RH)$ by $\gg G$ and $\gg RG$ respectively, where
$G=H^{3/2}/\sqrt{\log H}$, and $H^{1-\epsilon}$ by $G^{1-\epsilon}$.
In the logarithmic range one may then even allow all nontrivial
roots of unity of $Q$ to have orders dividing **one** integer
$q\le H^{5/4}$. The allowed $q$ can depend on the comparison.

## The common intervals used in the proof

Fix $\rho<\sigma<1$ with $\sigma>\theta$. There are $B=\omega(H)$
disjoint integer intervals in $[X^\theta,X)$ of length at least
$X^\sigma$, on each of which every nonzero filter through degree
$X^\rho$ has a nonzero output, with all its readings internal.
Also the starts of length-$R$ words there have full affine rank
for every $R\le X^\rho$.
To see this, take the dyadic bands $[Y,2Y)$ with
$X^{(1+\sigma)/2}\le Y\le X/2$. For any fixed integer $k$
split each into $k$ comparable intervals. Use interval rank on
the first half of each interval with digit columns through
$\lfloor X^\rho\rfloor+2$. For $1/\pi$ the same arithmetic
argument applies since $1/\pi$ is irrational in the same field.
On a three-pair tail the pair indicators are affine in the digit
and its next translate with linear parts proportional to $1,z$
or $1+z$, respectively. Any affine dependence of the indicators
would give a digit dependence by multiplying the coefficient
polynomial by the indicated nonzero factor. Letting $k$ grow
sufficiently slowly proves the claim. Under the jet input, use
instead the $B\gg G$ common tiles in
[matched moments](20261229-matched-moments.md#many-separated-changes-of-sign-for-π-and-its-reciprocal),
taking the lower band threshold sufficiently near one. The
short-window argument there also handles affine dependence
by one extra first difference.

## Monotonicity and the means of long constant stretches

Consider a consecutive group of these intervals, taking its
whole span including intervening gaps. If $P(E)d$ has one weak
sign on this span, using only internal readings, then
$$
                         g_i=Q(E)d_i
$$
is monotone on its admissible starts. For pair readings omit
one position at the right boundary. For a common law through
offset $r$, restrict the starts to leave room for every offset
through $r$, even when the degree is smaller. Trimming at most
$r+1$ starts does not affect the rank witnesses in the first
half of each interval. For the other conclusions test each width
with room for its own readings. There are at most $b^R$
distinct values, so at most $b^R$ maximal constant stretches
of $g$.

In the logarithmic range $R\le\rho\log_b X$ call a stretch
long if it has at least $2X^\rho$ starts. On such a stretch the
digits give a periodic word, after trimming at most $R$ starts
from its ends, and the period has at most $R$ active Fourier
modes. Indeed write $Q=z^e Q_0$ with nonzero constant term of
$Q_0$, and $t=\deg Q_0<R$. The equation
$Q_0(E)d_{i+e}=g_i$ on that stretch determines the next digit
from the previous $t$ and conversely. The $t$-digit states
repeat since there are at most $b^t$ of them. The two
determinations propagate the period throughout the segment
supporting the recurrence and give its periodic extension.
For $t=0$ the digits there are constant. On the cyclic extension,
every nonconstant active frequency is a zero of $Q_0$, by taking
Fourier coefficients. The stretch value of $g$ is
$Q(1)$ times the mean of this periodic word.

Let $D$ be the number of different such means in the group.
By monotonicity there are at most $D$ long stretches. We bound the total
length of the other stretches. For a stretch containing a
repeated length-$R$ word at two of its starts, the same periodicity
argument applies since the two $t$-digit states agree.
The number of such stretches is at most
$$
     b\sum_{q\le T_R}(q+1)\ll_b T_R^2,\qquad
     T_R=\exp\{C_b R^{1/3}(\log(2R))^{2/3}\},
$$
by the cited finite-alphabet period bound and the list of
possible means for a given denominator. Across all remaining stretches
no length-$R$ word occurs twice, since equal words have equal
$g$ values and lie on the same stretch. These stretches together
cost at most $b^R$ positions. Hence the total length of stretches
shorter than $2X^\rho$ is $O_b(b^R+T_R^2 X^\rho)=o(X^\sigma)$
since $T_R=X^{o(1)}$.


Each nonzero output is a strict step of $g$. They are contained
in at most $D+1$ clusters of diameter $o(X^\sigma)$, namely
the transitions before, between and after the long stretches.
Each cluster meets at most two of the common intervals. Thus a
one-sided group has at most $2(D+1)$ intervals. In particular
$D\gg B$ on any one-sided full test. When $Q$ has no nontrivial
roots of unity, $D\le b$. When all such orders divide $q$,
$D\le(b-1)q+1$. This gives the logarithmic-range assertions,
using $B/q\to\infty$ in the jet version.

In general $D\ll_b T_R^2$. For $R\le r$ the constant in $r$
can be chosen so $T_R^2\le H^{\epsilon/2}$ uniformly.
Partition the ordered common intervals into consecutive groups
of $\lceil H^{3\epsilon/4}\rceil$, using their whole spans.
Each group therefore gives both signs simultaneously for all
filters. There are at least $H^{1-\epsilon}$ groups, or
$G^{1-\epsilon}$ with the jet input.

## Arbitrary widths and actual words

First suppose $Q$ has no nontrivial root of unity and the
comparison is one-sided. A stretch containing a repeated
length-$R$ word must have a constant periodic extension on
the supporting segment by the preceding argument, whatever
the value of $R$. Hence at most $b$ stretches can contain
repeated words. Each such stretch has length $o(X)$.
Indeed a stretch of length at least a fixed positive fraction
of $X$ contains an interval of starts of proportional length,
with room for $R+1$ readings, where interval rank forces a
strict step. Hence $X-o(X)$ starts have words unique among
all admissible starts by monotonicity. Removing at most $b$
exceptional stretches leaves a consecutive interval of at least
$(1/(b+1)-o(1))X$ such starts. For the three-pair estimate, length-$R$ words
of a pair indicator are determined by $R+1$ digits, so their
number too is $O(\varphi^R)$.

For the power range use monotonicity directly. The $R$-word
vectors in any common interval span affinely,
so at least $R+1$ distinct words occur there. Two nonadjacent
common intervals cannot share a word, since that would give
the same $g$ value on either side of a strict step in the
intervening interval. Taking every other interval gives
$\gg BR$ distinct words.

For the last pair-count assertion choose three separated
subintervals of proportional length near the right end of the
tested interval. Each contains a strict step by interval rank,
and this rank argument uses only the integer Subspace Theorem.
If a recurrent pair has fewer than $cX/R$ occurrences for small
enough $c$, in each outer interval there is a subword of length
$2R+4$ omitting that pair, by disjoint subdivision. Omitting a crossing in the three-pair
tail leaves constant background after deleting the endpoints,
and omitting the loop leaves period two. Thus the two periodic regions contain identical $R$-letter
words in the tested digit or indicator stream (align parity
in the alternating case). These identical words on opposite
sides of a strict step are impossible.

## Arbitrary real mixtures of powers

There is a simultaneous first-order comparison for each fixed input
filter across **all** real linear combinations of finitely many
streams. Fix distinct nonzero integer powers $\pi^{e_1},\ldots,\pi^{e_d}$
and write $x_i$ for the column of their digits at $i$. Use the
integer Subspace Theorem input of [joint ranks](20261228-joint-ranks.md).
With the first range $r$ above (constant now depending also on $d$),
the same $H^{1-\epsilon}$ disjoint intervals work simultaneously for
every nonzero $\lambda\in\mathbb R^d$, even varying with $X$,
on the sequence $a_i=\lambda^t x_i$. Thus on each interval

* for every fixed $\lambda\ne0$ there is a strictly positive law
  making the expected **mixture** constant across all offsets,
* for every fixed nonzero comparison polynomial $P$ of zero sum
  through degree $r$ there is a strictly positive law making
  $\sum_i w_i P(E)x_i=0$ in **every coordinate at once**.

For the latter fix $P$ and apply the interior convex hull argument
in $\mathbb R^d$ to $P(E)x_i$. The two choices of law need not
coincide. With $P=(1-z)Q$ and $Q$ having no nontrivial root of
unity as a zero, both signs for every mixture, and the second
law on the full test, hold through degree $\log_{b^d} X-O_{b,d}(1)$.
Only the integer input is used here. No quantitative jet estimate
for an arbitrary projection is assumed.

Indeed on each common interval use joint affine rank on the
concatenated digit columns, choosing the same margin as above since
$d$ is fixed. A nonzero scalar filter on $a_i$ has a nonzero
coefficient matrix on these columns. There are at most $b^d$
mixture values. The proof for long constant stretches requires
a period bound when these values are arbitrary reals. We supply
it here.

For a cyclic word $a$ of least period $q$ of this mixture with
at most $R$ active frequencies, take a rational basis of the span
of the $d$ weights. Write each letter in this basis, giving a
rational vector of length at most $d$. For any orbit of frequencies
of order $m\mid q$, form columns of Fourier coefficients of these
rational vector entries. If some column is nonzero, its scalar
mixture might vanish. But the scalar mixtures cannot vanish on
the entire orbit. Otherwise the scalar word polynomial vanishes
modulo the cyclotomic polynomial $\Phi_m$ and, by rational linear
independence of the basis, every component polynomial does too.

Let $t\le d$ be the column rank on such a nonzero orbit. Every
Galois translate of a column basis is again a basis of the same
span, since it is a basis selected from that orbit. At least one
column of each basis survives the scalar mixture. Averaging over
the transitive Galois action gives at least $\varphi(m)/t$ active
frequencies of the mixture there. Therefore the union of active
orbits for all rational components has at most $dR$ frequencies.
Project the rational vector letters to a single rational number
by a rational linear functional separating all the distinct letters.
This preserves the least period and does not add frequencies.
The finite-alphabet period bound applies with parameters $b^d,dR$.

Finally each period $q$ supplies at most $((b-1)q+1)^d$ means,
by taking the original digit totals over one copy of the period.
Thus the bound on their count is now $O_{b,d}(T_{dR}^{d+1})$,
with the constant in $T$ chosen for the larger alphabet. This
only requires reducing the constant in $r$. The monotonicity,
repeated-word and strict-step arguments above then apply to
every such mixture.
