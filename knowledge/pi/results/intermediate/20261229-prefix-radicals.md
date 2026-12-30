# Almost every length forces large radicals, uniformly over suffix edits

**Label — proof sketch, conditional on a uniform binary form inequality.**
Fix an integer base $b\ge2$, $C>0$, and $0<\epsilon<1$.
For $x=\pi$ or $1/\pi$ write
$$
     W_n=\lfloor b^n\{b^s x\}\rfloor
$$
for the integer represented by the next $n$ digits after position
$s$. One may instead include the integer part at $s=0$.
Uniformly in $0\le s\le CN$, the following statements hold on
the lengths $N\le n\le2N$. Write $\operatorname{rad}$ for the
product of the distinct prime divisors of the absolute value.

* For any $H_N\ge1$ with $\log H_N=o(N)$, at all but $o(N)$
  lengths, **simultaneously** for all integers
  $1\le q\le H_N$, $|p|\le H_N$,
  $$
           \operatorname{rad}(qW_n+p)\ge b^{(1-\epsilon)n}.   \tag{1}
  $$
  Thus for any prescribed $h_N=o(N)$ we may take $H_N=b^{h_N}$
  and overwrite the last $h_N$ digits arbitrarily, or prescribe a
  rational continuation of denominator at most $H_N$ and take
  the numerator before cancellation. Even the
  reduced numerator works, by decreasing $\epsilon$ first and
  using the subexponential size of $q$ and the negligible
  base-prime contribution to the radical.
* There is a $\delta>0$ such that with $H_N=b^{\delta N}$ the
  number of exceptional lengths is **bounded** if tests are
  restricted to $\gcd(q,b)=1$ and $b\nmid qW_n+p$.
  In particular all but $O(1)$ lengths ending in a nonzero digit
  allow arbitrary edits to the last $\lfloor\delta N\rfloor$
  digits provided the new last digit is nonzero.
* For every $\eta>0$ a possibly smaller fixed $\delta>0$
  permits $H_N=b^{\delta N}$ with no restrictions and at most
  $\eta N$ exceptional lengths.

The simultaneous conclusions for the two streams follow by union
of the exceptions. The start can vary with $N$, with different
exceptional lengths for different starts. For unedited prefixes
ending in a nonzero digit this gives $O_\epsilon(\log X)$
exceptions through $X$. Taking $q=b-1$, $p=d$, the same bound holds
for the numerator after continuing by a constant digit $d$ when
the last observed digit differs from $d$. At changes the residue is
$d_{n+1}-d_n\not\equiv0\bmod b$ for consecutive digits $d_n,d_{n+1}$
and $d=d_{n+1}$. Thus it applies specifically
at every isolated marker of a three-pair expansion, apart from the
stated exception count. The conclusions do not force a new digit.
On good unedited lengths the entire part of $W_n$ supported on
primes occurring with exponent at least two is at most
$b^{2\epsilon n+O(1)}$ since $a\le2(a-1)$ for $a\ge2$.
Hence primes occurring to the first power alone account for
$n-o(n)$ base-$b$ log weight in density.

## Inputs

Assume the mathematical results in the abc modules at the
[specified GLn commit](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields).
The source comparison at the end identifies the hypotheses used.
Here is the rational specialization. For fixed $k\ge3$ and $\rho>0$ there is $B>0$
such that every integral homogeneous binary form $G$ of degree $k$
squarefree over $\mathbb Q$ and of coefficient maximum at most
$\exp H$, $H\ge0$, satisfies
$$
 \log\operatorname{rad}G(w,1)\ge(k-2-\rho)\log w                \tag{2}
$$
for integers $w>1$ with $G(w,1)\ne0$ and $\log w\ge B(1+H)$.
Indeed take the field $\mathbb Q$, a parameter $1/(j+1)\le\rho$,
and use $\gcd(w,1)=1$. This requires the uniform **moving form**
version.

The input on the actual constants is that for any fixed $\xi>0$
there is $\tau>0$ such that for all large $N$,
$$
      \|q b^j x\|> b^{-\xi N}\quad
      (N\le j\le(C+2)N,\quad1\le q\le b^{\tau N}).           \tag{3}
$$
This follows as in [reciprocal markers](20261229-reciprocal-markers.md#on-which-scales-must-the-reciprocal-contribute)
from the integer Subspace Theorem for curve periods, using forms
$Q,Qx-P$ at infinity, the coordinates at primes dividing $b$,
$Q=q b^j$, $P$ nearest to $Qx$. The product on failure is at most
$q b^{-\xi N}$, exponentially small for $\tau<\xi/2$.
A fixed rational line is impossible by irrationality. In particular
$\log_b W_N=N-o(N)$ uniformly, and all tested numerators are
nonzero for $\delta$ small. Indeed $\alpha N$ initial zero digits
for fixed $0<\alpha<1$ would violate (3) at
$j=s+\lfloor\alpha N/2\rfloor$ with $q=1$, applying (3) at
scale $\lfloor\alpha N/2\rfloor$ with an enlarged fixed upper
ratio and $\xi=1/2$.

## Boundedly many exceptional rational completions

Write $z_n=(W_n+p/q)b^{-n}$ for the rational value obtained by
the proposed continuation. For some sufficiently small fixed
$\delta_0>0$, even with $H_N=b^{\delta_0 N}$, failures of (1)
give just $O_\epsilon(1)$ **distinct values** $z_n$.

Indeed fix an integer $m>4/\epsilon$ and apply (2) with $k=m+1$,
$\rho=1/2$. Partition the lengths into a bounded number of
intervals of width at most $\delta_0 N$. If there are $m$ distinct
failing values in one interval, let $l$ be the smallest of their
lengths. Then $W_n=b^{n-l}W_l+c_n$ with $0\le c_n<b^{n-l}$.
Take
$$
 G(X,Y)=Y\prod_{n,p,q}
     \big(q b^{n-l}X+(q c_n+p)Y\big),
$$
using just these $m$ triples, possibly with repeated lengths.
The finite roots are $W_l-b^l z_n$, hence distinct. The log
coefficient maximum is at most $2m\delta_0 N\log b+O_m(1)$.
Also $\log_b W_l=l-o(N)$ by (3). Taking $\delta_0$ small enough
in terms of $m,B$, inequality (2) forces
$$
       (m-3/2)(l-o(N))
          \le \log_b\operatorname{rad}G(W_l,1)
          \le m(1-\epsilon)(l+\delta_0 N),
$$
a contradiction. This proves the claimed bound, say $K$.

For the restricted tests one value cannot occur at two lengths.
Cross multiplication when $n'>n$ would imply
$b\mid q(W_{n'}q'+p')$, contradicting the restrictions.
Without restrictions, two lengths sharing the value satisfy
$$
              \|q b^{s+n}x\|\le 2H_N^2 b^{-(n'-n)}
$$
by comparing the actual number to the longer continuation.
For subexponential $H_N$, (3) implies $n'-n=o(N)$ uniformly.
There are at most $K$ classes, giving the first assertion. For
the third, take $\xi=\eta/(4K)$ and decrease $\delta$ below
$\min(\delta_0,\tau,\xi/2)$. Each class then occupies at most
$2\xi N+1$ lengths. This proves all three assertions.

## One large radical across the actual reciprocal prefixes

There is a quantitative application without assuming any particular
digit alphabet. Include integer parts and define
$$
     L(X)=\log_b\operatorname{rad}\!
          \prod_{n=1}^{\lfloor X\rfloor}
               \lfloor b^n\pi\rfloor\lfloor b^n/\pi\rfloor ,
$$
omitting the finitely many zero factors. Then
$$
       L(X)\gg X^{9/8}\quad\text{for all large }X,\qquad
       L(X)\gg X^{5/4}\quad\text{for infinitely many }X .
$$
Thus the two lists together have $\gg X^{1/8}$ distinct prime
divisors on every sufficiently large prefix, and $\gg X^{1/4}$
on a subsequence. Here both the radical and the reciprocal inputs
matter. The radical input is still conditional.

Write $D(t)$ for the total number of nonzero fractional digits in
the two streams through $t$. From
[the local reciprocal product inequality](20261229-reciprocal-markers.md#on-which-scales-must-the-reciprocal-contribute)
with both backgrounds zero we have
$$
      D(t)\gg\sqrt t,\qquad
      D(t)(D(t)-D(t/4))\gg t.                                  \tag{4}
$$
This use of the product inequality also works if a zero fails to
recur, since then the nonzero count alone gives both bounds.

Put $J=D(t)-D(t/4)$ for $t\le X$ large. We have
$L(X)\gg t\sqrt J$ whenever $J$ exceeds a sufficiently large
constant. Indeed one stream supplies at least $J/2$ nonzero
endings, of which all but a bounded number pass (1) with
$\epsilon=1/2,q=1,p=0$. Divide the band into
$\lceil 10\sqrt J\rceil$ equal intervals. Some interval contains
at least $k=\lfloor\sqrt J/50\rfloor$ such endings. Take $k$ of
them. The gcd of two prefix integers divides the intervening
digit block as an integer, which is positive by the later nonzero
ending and at most $b^{t/(10\sqrt J)}$. Thus inclusion-exclusion
on prime divisors gives
$$
              L(X)\ge kt/8-\binom k2 t/(10\sqrt J)\gg t\sqrt J.
$$
Since $J\gg\sqrt t$ along infinitely many dyadic bands by (4)
and geometric summation, this proves the second claim.

For the first, $L(X)\gg X$ already follows by one passing nonzero
ending in the last band, available since (3) makes the number of
such endings unbounded there. Consequently $J\ll(L(X)/t)^2$
also for bounded $J$. Summing this and the trivial $J\ll t$
over quarter-scale bands gives
$D(X)\ll L(X)^{2/3}$ by splitting at $t=L(X)^{2/3}$.
Now (4) at $t=X$ gives $X\ll L(X)^{2/3}(L(X)/X)^2$,
as required.

## What ordinary abc already gives

**Conditional only on ordinary abc over the rationals** in addition to
the existing estimates on the actual constants. The exact inequality used
here is [`OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`](https://github.com/openai/math/blob/d8a83e95f278/lean/ComparatorChallenges/ClassicalABC.lean),
independently accepted in the [ClassicalABC verification](https://math.mit.edu/~drew/abc/#ClassicalABC).
Divide by the gcd and order the positive summands before applying it.
The ordinary-abc branch and its suffix application do not depend on
acceptance of the anonymous GLn export. No uniformity over number
fields or hypothesis about slopes is required.

For every fixed $0<\sigma<1/2$, the three dyadic conclusions of
this note hold with threshold $b^{\sigma n}$.
This includes the bound of $O(1)$ exceptions for nonzero endings
with exponentially large suffix edits, and hence at actual change
sites for the numerator $(b-1)A_n+d_{n+1}$, since its residue modulo
$b$ is $d_{n+1}-d_n$. The joint exponents $9/8$ and $5/4$ above hold
unchanged. This does not give a near-full radical on dyadic bands.

Indeed, fix $0<\delta<1/10$ and two moving integral forms
$L_i(X)=u_i X+v_i$ with $1\le u_i\le X^\delta$, $|v_i|\le X^\delta$
and distinct roots. Write $U=u_2L_1(X)$, $V=u_1L_2(X)$,
$D=U-V\ne0$, $g=\gcd(U,V)$. For large $X$, abc on
$U/g,V/g,D/g$ yields
$$
 (X/(2g))^{1-\delta}
 \ll_\delta \operatorname{rad}(L_1(X)L_2(X))\,u_1u_2 |D|/g .
$$
Here primes dividing $D/g$ cost at most $|D|/g$, and $|D|\le2X^{2\delta}$.
Thus the radical is $\gg_\delta X^{1-5\delta}$. This estimate is
uniform over the coefficients.

Choose $1-5\delta>2\sigma$ and then $\eta>0$ with $3\eta<\delta$
and $2\sigma(1+\eta)<1-5\delta$. With $H_N=b^{\eta N}$, on any
interval of length $\eta N$ in $[N,2N]$ two failing tests giving
distinct rational completions are impossible. In the notation of
the main proof take $l$ the smaller length, $X=W_l=b^{l-o(N)}$,
$u_i=q_i b^{n_i-l}$ and $v_i=q_i c_{n_i}+p_i$. These satisfy the
coefficient bounds, and the roots $W_l-b^l z_{n_i}$ are distinct.
The product radical is at most $b^{2\sigma(1+\eta)l}$, a contradiction.
The class-counting argument there now gives all three conclusions.

For the joint application take $\sigma=1/3$. In the band $(t/4,t]$
the selected $k=\lfloor\sqrt J/50\rfloor$ prefix radicals now
contribute at least $kt/12$ on the base-$b$ log scale in place of
$kt/8$. The identical gcd debit $\binom k2 t/(10\sqrt J)$ still leaves
$\gg t\sqrt J$. The summation and the reciprocal product inequality
in the main proof are unchanged, proving both exponents with ordinary abc.

### Fixed spans at the full exponent

Ordinary abc also gives a near-full radical statement for the
actual prefixes $A_n=\lfloor b^n x\rfloor$ with nonzero last digit.
For each fixed $0<\epsilon<1$ there is $k_\epsilon$ such that
**every** interval of $W$ consecutive lengths sufficiently far
out depending on $W$ contains at most $k_\epsilon$ such endings
with $\operatorname{rad}(A_n)<b^{(1-\epsilon)n}$. The exceptional
set has upper Banach density zero. The same holds for
$(b-1)A_n+d_{n+1}$ at changes. Indeed the argument for distinct
rational completions works for fixed $W$, restricted to the indicated
choices of $(q,p)$. Their coefficient lists belong to a fixed finite
family since all lengths differ by at most $W$. It suffices to show
for fixed integral linear forms $L_i$ with nonzero slopes and distinct
roots, $1\le i\le r$, $r\ge2$,
$$
 \log\operatorname{rad}\prod_i L_i(X)\ge (r-1-\delta)\log X
$$
for all large integers $X$ and fixed $\delta>0$.

There exists a
nonconstant rational polynomial $P$ taking all the roots to $0$ or
$1$, with every finite critical value in $\{0,1\}$. Start by
affinely scaling their set into $[0,1]$ including both endpoints.
For an interior rational $a=m/(m+n)$ with positive integral $m,n$,
compose with $z^m(1-z)^n/(a^m(1-a)^n)$. This merges both endpoints,
takes $a$ to one, and has no other finite critical values. The finite
tracked set decreases in size until it has just two elements.
For $d=\deg P$, the polynomial $P(P-1)$ has precisely $d+1$
distinct roots since the total excess multiplicity is $\deg P'=d-1$.
Its squarefree part over the rationals is a scalar times
$\prod L_i$ times an integral polynomial of degree $d+1-r$.
Apply abc to the rational $P(X)$ of log height $d\log X+O(1)$.
Outside a fixed finite set every prime counted divides that
squarefree part evaluated at $X$. Charging the remaining polynomial
at most $(d+1-r)\log X+O(1)$ and taking the abc tolerance sufficiently
small proves the fixed-list estimate.

## Discharging the slope premise

**Proof sketch by source inspection.** At commit 9924a353b78b2920c20fdf585ae0e302d6206451
the needed result follows under the assumption that the imported
declarations of the abc **library** are correct. These modules need
not be part of the checked challenge target. The assembly below has not been compiled or checked here.

Use [Two.formPolylogAt_formFactor](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/AllDegrees/TwoParameters/Main.lean#L115-L131)
and [Two.FormPolylogAt](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/AllDegrees/TwoParameters/Defs.lean#L24-L34).
The [assembly theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/RootDiscriminantBound/Assembly.lean#L51-L55)
proves [Layer.Bounded.SlopeLaws](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/RootDiscriminantBound/UnitChoice.lean#L87-L89)
from nine explicit hypotheses. This is equivalent to
[Two.SlopeLaws](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/AllDegrees/TwoParameters/SlopeStatement.lean#L7-L9).
The slope exponent and factor have identical definitions. In
sumLevel versus level the terms logRootDisc and the power of
one plus log degree are interchanged, so commutativity of addition
alone is required.

The following lists the imports and describes the composition.
It is an **untested** Lean snippet.

~~~lean
import AbcConjecture.Foundations.Places.ArithmeticDataOfModel
import AbcConjecture.NumberFields.LiouvilleRule.Model
import AbcConjecture.NumberFields.AllDegrees.FieldExtension.FrobeniusLaw
import AbcConjecture.NumberFields.AllDegrees.Laws.Main
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.PairCount
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.KernelPrime
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.ResidueMapLift
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.ReducedIntegralBasis
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Main
import AbcConjecture.NumberFields.AllDegrees.ScaleSystems.Level.Main
import AbcConjecture.NumberFields.RootDiscriminantBound.SharpDegreeExistence
import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalExistence
import AbcConjecture.NumberFields.RootDiscriminantBound.Assembly
import AbcConjecture.NumberFields.RootDiscriminantBound.Main
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Main

namespace AbcNumberFields.DegreeFree
open Layer.Bounded

theorem assembledSlope : Two.SlopeLaws := by
  obtain ⟨M⟩ := AbcNumberFields.G.modelExists
  have h : Layer.Bounded.SlopeLaws :=
    Layer.Bounded.slopeLaws_of
      (existsFrobeniusArith (AbcFoundations.arith_of_model M))
      Layer.Bounded.existsSharpDegree_holds
      Laws.numberFieldModelLaws_holds (pairCountOf pairPrime pairLift)
      existsGoodBasis existsRemovalData
      (existsContinuedLevel_of_existsContinued Continued.existsContinued)
      Layer.Bounded.pairIntervalFacts_holds Layer.Bounded.stages
  intro F _ _ T s m J hT h1 hj
  apply h F T s m J hT h1
  simpa only [Layer.Bounded.sumLevel, Two.level, Layer.Bounded.slopeFactor,
    Two.slopeFactor, Layer.Bounded.slopeExp, Two.slopeExp, add_comm] using hj

end AbcNumberFields.DegreeFree
~~~

Apply Two.formPolylogAt_formFactor to assembledSlope, $3\le k$
and $t$ with $1/(t+1)\le\rho$. At degree one over $\mathbb Q$,
the level constant reduces to the coefficient multiplying $H$,
so the threshold is exactly $B(1+H)$ for $B=\text{formFactor}(k,t)$,
which can be increased to at least one. The
[truncated radical](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/AllDegrees/Statement.lean#L24-L28)
at $(w,1)$ is $\log\operatorname{rad}G(w,1)$. This supplies the
moving-form input, with no separate mathematical conjecture beyond
accepting these source declarations.


## Near-maximal multiplicative order of reduced prefix numerators

**Proof sketch (2026-12-30), independent of either abc input.**
This is an actual arithmetic statement for the decimal prefixes,
rather than an assertion about the radical averaged over lengths.
Let $x>0$ be an irrational real curve period (in particular $\pi$),
$b\ge2$ an integer, $Q=b^n$, $A=\lfloor Qx\rfloor$,
$g=\gcd(A,Q)$, $P=A/g$, $q=Q/g$. Then
$$
 \log_b \operatorname{ord}_{q}(P)=n-o(n).
 \tag{5}
$$
In particular the unit represented by the numerator of the reduced
decimal truncation of $\pi$ has order $10^{n-o(n)}$ modulo its
denominator. All statements below use sufficiently large $n$, so
$q>1$. The order concerns the actual truncated numerator, not a
freely selected unit in a residue interval.

**Fixed polynomial valuations.** For every nonzero fixed integral
polynomial $F$ and every fixed finite prime set $S$, the part of
$F(P)$ supported on $S$ has base-$b$ logarithm $o(n)$. This also
holds with $A$ in place of $P$. The only external input is
[the integer curve-period Subspace Theorem](https://github.com/openai/math/blob/0a7d702ba75d/lean/ComparatorChallenges/CurvePeriodSubspace.lean)
(independently checked in the [MIT CurvePeriodSubspace challenge](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)).
Use the corresponding solution
[integer_subspace](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200).
The real coefficients are in the curve-period field, and the
finite-place coefficients below are algebraic over $\mathbb Q$.

First use the integer vector $(Q,A,1)$, real linear forms
$Q,A-xQ,1$, and coordinate forms at all primes dividing $b$.
For any prime $p$ (include it among the finite places even if
$p\nmid b$) replace the $A$ form at $p$ by $A-\alpha$, where
$\alpha$ is a fixed element of $\overline{\mathbb Q}_p$
algebraic over $\mathbb Q$. These are invertible triangular
systems of forms. The real rounding error has absolute value
less than one; the product of the $Q$-coordinates at the radix
primes is $Q^{-1}$, and the remaining unmodified finite factors
have absolute value at most one. Hence the full product is
at most $|A-\alpha|_p$. If this is at most $b^{-\epsilon n}$
infinitely often, the height is $\asymp_x Q$ and the theorem
puts infinitely many vectors in a fixed proper rational
subspace. Dividing a nonzero rational relation by $Q$, then
passing to the limit, gives $c_1+c_2x=0$. Irrationality forces
$c_1=c_2=0$, and the third coordinate forces $c_3=0$, a contradiction.
Factoring $F$ over the algebraic closure of $\mathbb Q_p$
shows that a large positive valuation of $F(A)$ forces
exponential proximity to one of finitely many fixed roots;
the leading coefficient only contributes a constant. This
proves the raw-numerator claim, including $F(X)=X$, which
gives $g=b^{o(n)}$.

For the reduced numerator take the integer vector $(Q,A,g)$
with real forms $Q,A-xQ,g$ and the same finite systems except
for replacing $A$ by $A-\alpha g$ at $p$.
The product is now at most $g|A-\alpha g|_p
\le g|P-\alpha|_p$. Since $g=b^{o(n)}$, the same argument
excludes $|P-\alpha|_p\le b^{-\epsilon n}$ infinitely often:
$g/Q\to0$, while $g>0$ excludes a relation with only the
third coefficient. Again factor $F$ to obtain the assertion.
Both numerators tend to infinity, so zero polynomial values
cause only finitely many exceptional lengths. This argument
does not allow arbitrary moving polynomial coefficients.

**Order transfer.** For every prime $p\mid b$, write
$a_p=v_p(q)=n v_p(b)-o(n)$. The unit $P$ satisfies
$$
 v_p(P^{p-1}-1)=o(n)\quad(p>2),\qquad
 v_2(P^2-1)=o(n)\quad(p=2).
$$
These are the fixed-polynomial estimates just proved. If
$m=\operatorname{ord}_q(P)$, then $P^m\equiv1\bmod p^{a_p}$.
For odd $p$, the binomial lifting-of-exponent identity applied
to $(P^{p-1})^m$ gives
$a_p\le v_p(P^{p-1}-1)+v_p(m)$.
At $p=2$ apply the identity to $(P^2)^m$ (the square of an
odd integer is $1\bmod 8$), with $P^2-1$ replacing the initial
difference. Thus $v_p(m)\ge n v_p(b)-o(n)$ for every radix
prime. Multiplying these prime powers gives the lower bound
in (5); the upper bound $m\le q\le b^n$ is elementary.
In fact no exponent of subexponential size can give a unit
return modulo a radix prime power $p^{cn}$, for fixed $c>0$,
when that prime power divides $q$.

As a small consequence the canonical finite simple continued
fraction of the fractional part of $A/Q$ is not palindromic
once $n$ is sufficiently large. The continuant matrix of
a palindrome is symmetric (cf.
[Adamczewski–Bugeaud, §5](https://arxiv.org/abs/math/0512014));
its determinant is $\pm1$, so its numerator squared is
$\pm1$ modulo its denominator. That would give order at most
four, contrary to (5). Subtracting the integer part of $A/Q$
does not change its numerator residue. This statement concerns
the finite continued fractions of radix truncations, not
palindromes in the infinite continued fraction of $\pi$.

**Separator and limit of transfer.** The conclusion is shared
by a typical continuation of any finite decimal prefix with
independent aligned blocks 11 or 12, which has only the three
recurrent pairs 11, 12, 21. For fixed $p,\alpha,\epsilon$, a
condition $|A-\alpha|_p\le b^{-\epsilon n}$ meets at most one
integer residue class modulo $p^{\lceil\epsilon n\log b/\log p\rceil}$
(by the ultrametric inequality). The same holds for
$|A-g\alpha|_p$ at each fixed integer $g\mid b^n$.
Choose a last-digit block of length proportional to $n$ but
less than $\epsilon n$ and less than $n$; after conditioning
on the preceding digits, at most one permissible suffix can
lie in that residue class. Its probability is exponentially
small for the independent two-choice block law. There are
only polynomially many divisors $g$ of $b^n$. Thus union
bounds and Borel–Cantelli establish the raw and reduced
fixed-polynomial estimates simultaneously for countably
many polynomials, roots and positive rational $\epsilon$
in radix ten (and hence (5) there). This does not claim
that these controls belong to the curve-period field.

**Deterministic order-only control.** Even an order within a
constant factor of the full denominator at every depth does
not force a fourth recurrent pair. Take the irrational decimal
with digit 7 at positions $j^2$ for $j\ge3$ and digit 3
elsewhere. The recurrent pairs are exactly 33, 37, 73.
Its $n$-digit numerator $A$ is coprime to $10^n$. For $n\ge5$
the final two digits give $A\bmod25\in\{8,12,23\}$, each of
order 20 modulo 25, hence order $4\cdot5^{n-1}$ modulo $5^n$.
An ending 3 gives $A\equiv5\bmod8$ and $v_2(A^2-1)=3$.
An ending 7 has suffix 33337, giving $A\equiv25\bmod32$ and
$v_2(A^2-1)=4$. As $A\equiv1\bmod4$, its order modulo $2^n$
is $2^{n+1-v_2(A^2-1)}$. Taking the least common multiple
gives exact order $10^n/20$ (ending 3) or $10^n/40$ (ending 7).
All 508 depths 5–512 passed exact valuation tests and
1,524 modular-power assertions for order and minimality.
This is a separator for the order conclusion only, not a
claim that the number satisfies all the auxiliary polynomial
bounds or is a curve period.

Finite exact controls used the [T173 certified prefix](../../../../TheoryLib/PiQuantitativeBlockHitting/T173T173MachinIntegerCertificate10015.lean)
for the fractional part of $\pi$, at depths $2\le n\le256$:
255 reduced fractions and exact order computations by
successive factor removal from $\varphi(q)$; 1,856 successful
modular-power tests and final minimality checks, and 255
divisibility checks against
$2^{\max(0,v_2(q)-v_2(P^2-1))}
 5^{\max(0,v_5(q)-v_5(P^4-1))}$
(omit a factor when its prime is absent from $q$).
For example at depth 256 the reduced denominator is
$2^{256}5^{255}$ and the order has 254 decimal digits.
Finite arithmetic checks validate the formulas, not the
unbounded assertion. No local Lean formalization.
The new input restricts the multiplicative orbit of the
actual numerator; it does not identify a member of that
orbit with a prescribed later decimal digit of $\pi$.
Stop order/valuation variants unless there is a separate
label-preserving connection from this orbit to the next
actual decimal block.

Research funded by Marcel Richter (thepok).


## Palindromic blocks in the infinite continued fraction

**Proof sketch (2026-12-30).** Unlike the finite truncation
observation above, this is a restriction on factors of the actual
infinite simple continued fraction. It uses the real-place
integer curve-period Subspace Theorem, without any modular-order
or abc hypothesis. The classical mirror-matrix argument is
motivated by [Adamczewski–Bugeaud](https://arxiv.org/abs/math/0512014);
here we keep both errors in a symmetric matrix after arbitrary
prefixes, not only palindromic prefixes.

Let $x=\pi-3=[0;a_1,a_2,\ldots]$, with convergent denominators
$q_s$ ($q_0=1$, $q_{-1}=0$). Write $K(W)$ for the continuant
of a nonempty word of positive partial quotients $W$. For every
$\epsilon>0$ there is $C_\epsilon$ so that *every* palindrome
$W=a_{s+1}\cdots a_{s+l}$ satisfies
$$
 K(W)\le C_\epsilon q_s^\epsilon.                         \tag{6}
$$
In particular for each fixed start there are only finitely many
palindromic blocks, and uniformly over palindromic blocks with
$s\to\infty$ we have $\log K(W)=o(\log q_s)$. Their lengths
are therefore $o(\log q_s)$, since $K(W)$ is at least the
$(l+1)$st Fibonacci number. No claim of $o(s)$ is made.

For a word $V$ put
$M(V)=\prod_{a\in V}\begin{pmatrix}a&1\\1&0\end{pmatrix}$
in reading order, with the identity for the empty word.
Let $A=M(a_1\cdots a_s)$ with rows $r_0,r_1$, $B=M(W)$,
and $v=B_{00}=K(W)$. The tail
$t=[0;a_{s+1},a_{s+2},\ldots]$ satisfies
$x=(p_s+p_{s-1}t)/(q_s+q_{s-1}t)$.
Consequently
$$
 r_1-xr_0=\lambda(-t,1),\qquad
 |\lambda|=(q_s+q_{s-1}t)^{-1}\le q_s^{-1}.
$$
The two convergent error inequalities of the tail give absolute
values at most $1/v$ for **both** entries of $(-t,1)B$,
also for $l=1$. The palindrome makes $B=B^{\mathsf T}$.
Construct the symmetric integral matrix $C=ABA^{\mathsf T}$.
Its entries have sup norm at most $4q_s^2v$, with
$q_s^2v\le C_{00}\le4q_s^2v$. The three independent real forms
on the three entries can be taken as
$$
 C_{00},\quad C_{01}-xC_{00},\quad
 C_{11}-2xC_{01}+x^2C_{00}.
$$
The second is bounded in absolute value by $2/v$, and the
last by $2/(q_s^2v)$, by the row identity twice. Their product
is therefore at most $16/v$. In particular the *double*
residual cancels both prefix-denominator losses; replacing it
by only a single residual would give a weaker bound.

If (6) fails for a fixed $\epsilon$, there are offending
palindromes with $v\to\infty$ and $q_s\le v^{1/\epsilon}$.
The product is then below a fixed negative power of the
integer-vector height. Apply the real-place case of the
independently checked integer Subspace Theorem used in the
preceding section, with coefficients $1,x,x^2$ in the actual
curve-period field. One proper rational subspace contains
infinitely many such vectors. But dividing by $C_{00}$ and
using the two error estimates shows the normalized vectors
converge to $(1,x,x^2)$. This contradicts the transcendence
of $x$. Bounded $v$ only changes the constant in (6).

**Reversed words in two actual streams.** The same argument
applies to $x=\pi-3$ and $y=\pi^2-9$. More generally take
irrational real curve periods $0<x,y<1$ for which
$1,x,y,xy$ are rationally linearly independent. If the word
$W$ starts after position $s$ in the continued fraction of
$x$ and the reversed word after position $j$ in that of
$y$, let $r_j$ denote the convergent denominator for $y$.
Then for every $\epsilon>0$,
$$
 K(W)\le C_{x,y,\epsilon}(q_s r_j)^\epsilon.               \tag{7}
$$
Indeed use the two prefix matrices $A,D$ and the same $B=M(W)$.
The reversed word has matrix $B^{\mathsf T}$. Put
$C=ABD^{\mathsf T}$ and let $t,u$ be the two actual tails.
As above, the two row errors are proportional to $(-t,1)$
and $(-u,1)$ with factors bounded by $q_s^{-1}$ and $r_j^{-1}$;
both $(-t,1)B$ and $B(-u,1)^{\mathsf T}$ have entries of
absolute value at most $1/v$. The four triangular forms
$$
 C_{00},\quad C_{10}-xC_{00},\quad C_{01}-yC_{00},\quad
 C_{11}-xC_{01}-yC_{10}+xyC_{00}
$$
have respective bounds $4q_sr_jv$, $2r_j/(q_sv)$,
$2q_s/(r_jv)$, $2/(q_sr_jv)$. Their product is at most
$32/v^2$; the height is at most $4q_sr_jv$ and
$C_{00}\ge q_sr_jv$. With $q_sr_j\le v^{1/\epsilon}$
the fixed proper-subspace conclusion contradicts independence
of the limiting ratio vector $(1,x,y,xy)$. For the stated
pair involving $\pi$, independence is exactly transcendence
through degree three. This argument would not establish (7)
for a pair having a rational bilinear relation.

**Separator and next boundary.** Both statements follow from
the same archimedean integer Subspace Theorem property
$P(z)$ on a [sparse three-pair decimal control](20261227-sparse-subspace.md):
take $x=z-3$, $y=z^2-\lfloor z^2\rfloor$ there. Its coefficient
field is $\mathbb Q(\pi,z)[i]$, and $z$ is transcendental
over $\mathbb Q(\pi)$, so exactly the same proofs apply to
the replacement values. No curve-period representation of
that control is asserted. Thus strong palindromic and reversed
word exclusion in continued fractions does not select a
decimal hit. Reopen this approach only with a bridge between
the actual continued-fraction block and a prescribed decimal
cylinder, not a further symmetric matrix identity.

Finite exact arithmetic used 1,024 palindromic and 1,024
reversed-word matrix instances with arbitrary prefix matrices
(including empty prefixes), rational tails inside the word
cylinders and integer comparisons after clearing denominators:
12,288 symmetry, height and residual/product checks.
This verifies the estimates in finite controls, not the
unbounded statements by itself. No local Lean formalization.

Research funded by Marcel Richter (thepok).


## Prefix gcd with moving polynomial radix moduli

**Proof sketch (2026-12-31).** Fix a nonconstant monic polynomial
$F\in\mathbb Z[X]$ of degree $d$, an integer base $b\ge2$,
and an irrational positive real curve period $x$ (in particular
$\pi$). For every $0<\rho\le1$ and
$0<\delta<1/(\lfloor1/\rho\rfloor+2)$, uniformly for large
$n$ and $\rho n\le k\le n$, we have
$$
 \gcd(\lfloor b^n x\rfloor,\ |F(b^k)|)
       \ll_{x,F,b,\rho,\delta} b^{(d-\delta)k}.             \tag{8}
$$
In particular even the full moving divisors $b^k-1$ and
$b^k+1$ cease dividing the actual prefixes for proportional
$k$. Unlike the fixed-polynomial valuations above, this
controls a polynomial of the **radix power** with a growing
set of possible prime divisors. No abc, GRH or GLn assumption
is required beyond the independently checked integer
curve-period Subspace Theorem already specified above.

Put $B=b^k$, $A=\lfloor b^n x\rfloor$, $n=Lk+r$, $0\le r<k$,
$t=k-r$, and $Z=F(B)>0$ for large $k$. Set $g=\gcd(A,Z)$,
$h=Z/g$, $u=A/g$, $P=b^t u$. Then $L\le\lfloor1/\rho\rfloor$,
$b^{n+t}=B^{L+1}$, and $hA=uZ$. The target (8) follows
from the exclusion of $h\le B^\delta$ at sufficiently large
scales.

When $d>L+1$, $h\ge Z/A\gg_{x,F} B^{d-L-1}\gg B$,
which suffices. Otherwise divide the polynomial $X^{L+1}$
by $F(X)$ over the integers: $X^{L+1}=F(X)S(X)+R(X)$,
$\deg R<d$, $S$ monic of degree $m=L+1-d\ge0$. There are
only finitely many possible $S,R$ since $L$ is bounded.
Writing $b^nx=A+\theta$, $0<\theta<1$, gives the *exact*
real relation
$$
 xhS(B)-P=\frac{h(b^t\theta-xR(B))}{F(B)}.                 \tag{9}
$$
In particular its absolute value is
$O_{x,F,L}(h(B^{-1}+b^tB^{-d}))$.

Use the integer vector consisting of $hB^j$ for the
$M$ distinct exponents $j$ in the support of $S$, and $P$.
At infinity use the first $M$ coordinates and the one
form $xhS(B)-P$ (invertible triangular row system);
at every prime dividing $b$ use all coordinate forms.
The product of the archimedean coordinate factors
$h^M B^{\sum j}$ cancels the entire radix factor
$B^{-\sum j}$ at those finite places. Crucially, the
remaining coordinate $P$ is divisible by $b^t$, giving
the additional factor at most $b^{-t}$. The complete
product is thus
$$
 \ll h^{M+1}(b^{-t}B^{-1}+B^{-d})
 \ll h^{M+1}B^{-1}.                                      \tag{10}
$$
This avoids a loss when $n$ is close to a multiple of $k$.
Since $M+1\le L+3-d\le L+2$, the assumed
$h\le B^\delta$ makes (10) a fixed negative power of $B$.
The integer-vector height is $O(h B^m)$ (also when $m=0$),
hence the product falls below a fixed negative power of
that height. Apply the integer Subspace Theorem with
archimedean coefficients in the curve-period field and
finite-place coordinate forms. Along an infinite set of
exceptions, pass to one fixed $L$ and fixed proper rational
subspace. Dividing a nonzero rational relation by $hB^m$
and taking the limit gives $c_m+c_P x=0$: indeed (9) gives
$P/(hB^m)\to x$, since $S$ is monic and $d+m=L+1\ge2$.
Irrationality gives $c_m=c_P=0$. The remaining relation,
after division by $h$, is an integer polynomial in $B$
with fixed coefficients, vanishing on infinitely many
distinct integers. All coefficients are zero, contradiction.
This proves (8). Fixed nonmonic polynomials and arbitrary
moving coefficients are not needed for this assertion.

For $F(X)=X-\sigma$, $\sigma=\pm1$, the quotient in (9)
is $S(X)=\sum_{j=0}^L\sigma^jX^{L-j}$, and
$R(X)=\sigma^{L+1}$. These are the moduli encoding ordinary
or alternating sums of consecutive blocks of $k$ decimal
digits. The mechanism bounds their *large common divisor*
with the actual prefix, not its distribution across
individual residues. The recent
[Wu–Zhu cyclotomic factorization](https://arxiv.org/html/2612.46863v1)
addresses efficient factorization and power labels over finite
fields; it supplies no missing residue-selection step here.

**Separator first and limit.** The proof only uses the same
integer Subspace Theorem property $P(z)$ on the previously
constructed [sparse three-pair decimal control](20261227-sparse-subspace.md);
the forms for that replacement have coefficients in its
allowed enlarged field. Thus even power savings in these
gcds for every fixed monic $F$ are compatible with only
three recurrent decimal pairs. No membership of the control
in the curve-period field is claimed. In particular
divisibility by $10^k\pm1$ is not known to be required by a
three-pair tail. Reopen this approach only with a
target-specific implication giving actual late digit
occurrence, not a further choice of moving modulus.

Finite exact controls used the [T173 certified prefix](../../../../TheoryLib/PiQuantitativeBlockHitting/T173T173MachinIntegerCertificate10015.lean):
at depths $1\le n\le128$, $\lceil n/4\rceil\le k\le n$
and both $F=X\pm1$, checked 12,544 triples, 25,088
enclosure residual bounds and 25,088 integer identities.
Five additional monic polynomials
$X^2+X+1,X^2+1,X^2-X+1,X^3-1,X^3-2X+1$
gave 31,360 triples, 62,720 quotient and integer identities,
and 46,080 endpoint inequalities from (9) when $d\le L+1$.
The residual checks used the rational enclosure by the first
140 certified decimal places. One small full divisibility
case $n=3,k=1,F=X-1,A=3141$ confirms that the eventual
quantifier cannot simply be dropped. No local Lean
formalization; finite checks do not prove the asymptotic
statement or any novel recurrence.

Research funded by Marcel Richter (thepok).
