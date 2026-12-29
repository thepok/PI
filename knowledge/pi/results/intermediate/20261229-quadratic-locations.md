# Quadratic locations in the digits of π and its reciprocal

**Label — proof sketch.** Fix any integer base $b\ge2$ for the digits of
$\pi$ and $1/\pi$.
In each expansion independently choose either the smallest or the
largest recurrent digit as background, and call every deviation a
mark. Use fractional positions starting at one. Thus in a three-pair
tail we may use the isolated digit as mark. Fix $K,D\ge1$.

There are constants $c,c'>0$ such that at **every sufficiently
large $N$**, at least one of the two expansions has
$$
                  \ge c'\sqrt{N/\log N}                         \tag{1}
$$
marks through $N$ at distance **greater than** $c\sqrt{\log N}$
from the union of **any** $K$ quadratic value sets
$$
               \{a m^2+u m+v:m\in\mathbb Z\},\qquad
                   1\le a\le D,\qquad a,u,v\in\mathbb Z.
$$
The linear and constant terms are unrestricted, even depending
on $N$. The stream may depend on $N$. If both mark counts are
$O(\sqrt N)$, the lower bound in (1) increases to $c'\sqrt N$.
Fixed positive rational quadratics with floors are allowed as well
after splitting indices into residue classes modulo the denominators and adjusting
the constants.

In particular **the two streams cannot both have three-pair tails
with the isolated letters confined to boundedly many quadratic
sequences with $o(\sqrt{\log N})$ location errors**, even with
arbitrary omissions and bounded local decorations. The same holds
for a background equal to an extreme recurrent digit without any
pair hypothesis. The conclusion follows from the integer carries
of [reciprocal markers](20261229-reciprocal-markers.md#carries-after-removing-the-backgrounds)
and a uniform bound for translates of binary quadratic forms.
A consecutive interval about each sum absorbs its whole short
carry range, which keeps the square-root logarithm in the width.

More precisely, for **every** pair of covers let $A,B$ be the two
numbers of marks through $N$ and $E_A,E_B$ the numbers missed,
using the stated width. Then
$$
                       E_A B+E_B A\gg N.                         \tag{2}
$$
This gives (1) since for a fixed choice on each side the covered
counts are $O_{K,D}(\sqrt{N\log N})$ by the count below.
Minimize the two error counts separately to allow the choice of
the successful stream before the covers. All conclusions extend
to two fixed nonconstant rational fractional linear images of
$\pi$ with distinct poles, with infinity allowed. The two values
are nonaffinely related and have finite irrationality exponent.
In that extension the separation argument below uses the value
of each image directly in the integer Subspace Theorem.

## Exclusion of morphic pairs with few recurrent words

Write $R(k)$ for the number of different length-$k$ words that
occur infinitely often. **If both streams are morphic, at least
one satisfies $R(k)\ge 2k-O(1)$ for every sufficiently large
$k$.** This covers periodic backgrounds and changes of phase.
A related argument below excludes simultaneous morphic descriptions when both
streams have gaps tending to infinity between deviations from
an extreme digit. In degree two we will give another exclusion
using just frequency one of a background digit.

Here use also the [integer Subspace Theorem input](20261229-lag-clusters.md#arithmetic-input-for-the-basic-count).
The exclusion of [exponential growth](20261228-morphic-powers.md#exponential-growth-and-the-digits-of-pi)
only needs two-block separation. For the reciprocal a match of
length $L$ at starts $i<i+d=O(L)$ gives
$|b^{i+d}-b^i-\pi a|\le\pi b^{-L}$ for an integer $a$.
Use this form and the last two coordinates on $(a,b^i,b^{i+d})$
at infinity, with coordinate forms at primes dividing $b$.
The product is exponentially small and the height is $b^{O(L)}$.
For unbounded $d$ pass to $d\to\infty$ and divide the resulting
fixed rational relation by $b^{i+d}$, impossible by irrationality.
For fixed $d$ use the same argument in two variables on $(a,b^i)$
with forms $(b^d-1)b^i-\pi a,b^i$. Bounded heights are impossible
by irrationality. This supplies separation in both streams.
Equivalently apply the two-shift proof to each image in
$\mathbb Q(\pi)$, since each is irrational and belongs to the
same field.

Apply the [recurrent language dichotomy](20261228-sparse-progressions.md#a-dichotomy-for-the-recurrent-language)
to each expansion. Unless one already gives the desired bound,
each has polynomial growth degree $d\ge2$ and $R(k)=k+O(1)$.
Take the fixed shift $m$ supplied by that proof separately for
each stream. Past a finite prefix, the discrepancies
$d_i-d_{i+m}$ between fractional digits occur in bounded clusters
whose starting sites form a finite union of rational polynomial
sequences of degree $d$. Gaps between clusters tend to infinity.
The coefficient of $k$ counts the nonperiodic two-sided profiles
up to translation. Hence when it is one, centering each cluster
at its first discrepancy gives **the same signed list**
$e_0,\ldots,e_l$ of discrepancies, including any internal zeros.

Let $S$ be the set of cluster starts after the cutoff. The value
of this expansion therefore has the form
$$
      u+\alpha\sum_{s\in S} b^{-s},\qquad
      \alpha=\frac{\sum_{i=0}^l e_i b^{-i}}{1-b^m},
      \qquad u,\alpha\in\mathbb Q,\quad \alpha\ne0 .
$$
Indeed subtract the $m$-step shift of the fractional digit series,
absorbing the prefix into $u$. The leading nonzero discrepancy
has magnitude at least one while the remaining finite terms have
total magnitude strictly less than one. This calculation is
important because discrepancies of both signs can occur even
within a single cluster.

Use these two sets $S$ as the mark sets in the proof below.
The rational factors $\alpha$ may have either sign independently.
Clear denominators in the nonaffine relation and choose its sign
so the cross term is positive. Both sets meet $[H/4,H/2]$ for all
large $H$ by polynomial growth of their positions. These are all
the inputs needed for the nonzero-carry count. Quadratic sites
are covered exactly after splitting into residue classes. Higher
degrees cost $O(N^{1/3})$ exceptions. The proof of (1) gives a contradiction for these cluster sets.

More generally if both morphic streams have $R(k)=O(k)$, at
least one must have two profiles with **opposite first discrepancy
signs**. Indeed evaluate the same rational coefficient for each
of the finitely many profiles. Its sign is always opposite to
the first discrepancy. If these signs were constant separately
in each stream, clear the finitely many denominators and use
the same argument with fixed positive bounded weights on the
two cluster sets, choosing the sign of the relation as before.
Each recurring profile in the row description appears at
$\asymp N^{1/d}$ starts through $N$, with $d$ the growth degree
of that stream.

If deviations from an extreme digit have divergent gaps, every
recurrent word has at most one deviation, so $R(k)=O_b(k)$.
Thus the polynomial row description from the same dichotomy holds
even if there are several cluster profiles. Each growing periodic
tape must consist entirely of the background letter, since
otherwise it supplies infinitely many bounded gaps. At degree
two the row description holds automatically. There frequency one
of the background suffices since any unbounded tape has linear
length in the row index, hence positive frequency in the rows
combined. In either case all marks are within bounded distance
of finitely many rational polynomial sequences of degree $d$,
and the proof of (1) gives the same contradiction.

## The uniform arithmetic count

For fixed positive integers $a,a'\le D$, any translate of the
values of $a'X^2+aY^2$ occupies $O_D(N/\sqrt{\log N})$ integers
in **any** interval of length $N$. This holds uniformly even for
intervals far from zero. We give details to record that uniformity.

At odd primes $p\nmid aa'$ with $(-aa'/p)=-1$ a represented
integer divisible by $p$ must be divisible by $p^2$. Thus $p-1$
residue classes modulo $p^2$ are forbidden. Write $g(p)=(p-1)/p^2$,
$w(p)=g(p)/(1-g(p))$, extending multiplicatively to squarefree
products of these primes. For $R=N^{1/10}$ put
$G=\sum_{e\le R}w(e)$ on these products, including 1.
Then $G\gg_D\sqrt{\log R}$.

Here is an elementary justification. The indicated primes have
$\sum_{p\le z}1/p\ge\tfrac12\log\log z-O_D(1)$ with this sum
restricted to them. Indeed the symbol is a nonprincipal real
Dirichlet character $\chi$ away from finitely many primes by
quadratic reciprocity. At $s=1+1/\log z$ its $L$-series is
positive by the Euler product and bounded above by periodicity
and summation by parts. Taking logarithms of $\zeta(s)/L(s,\chi)$
gives the claimed lower bound, since $\sum_{p>z}p^{-s}=O(1)$ by
the elementary Chebyshev bound. Thus the product of $1+w(p)$
through $z=R^\epsilon$ is $\gg_D\sqrt{\log z}$. In its expansion
the weighted mean of $\log e$ equals
$\sum_{p\le z} g(p)\log p=O(\log z)$, again by Chebyshev.
For small fixed $\epsilon>0$ at least half the weight has $e\le R$.

For completeness choose real weights $\lambda_e$ by
$$
 \sum_{e\le R,\ f\mid e}g(e)\lambda_e=\mu(f)w(f)/G.
$$
Inversion gives $\lambda_1=1$ and
$|\lambda_e|\le w(e)/g(e)\le e$. Sum the square of the weighted
sum over $e$ for which all constituent primes forbid a given
integer. This majorizes the indicator of surviving all tests.
For $l=[e,e']$ the joint test count is $Ng(l)+O(l)$ by the
Chinese remainder theorem, as at most $l$ classes modulo $l^2$
are involved. The main term is $N/G$ by
$1/g((e,e'))=\sum_{f\mid(e,e')}1/w(f)$.
The error is $O(R^6)$, proving the uniform estimate.

Completing squares, the sum $s$ of two quadratic centers satisfies
$$
 4aa'(s-v-v')+a'u^2+a(u')^2
       =a'(2am+u)^2+a(2a'm'+u')^2.
$$
Hence only $O_{K,D}(N/\sqrt{\log N})$ center sums lie in
$[-N,3N]$. A single quadratic has $O_D(\sqrt N)$ distinct
values in that range by the same completion and the spacing of
squares. No bounds on $u,v$ entered.

## Carries and the width of the neighborhoods

Use fixed tail cutoffs as in reciprocal markers. In the notation
of that proof there is an integer series $\sum f_i b^{-i}=0$
whose coefficients are fixed multiples of the convolution of the
two nonnegative weighted mark indicators plus fixed linear terms
and a constant. The individual mark weights are between 1 and
$b-1$, and $|f_i|=O(i+1)$. If the total number of marks through
$N$ is $o(N)$, then for some fixed $\eta>0$ at least $\eta N$
of the carries
$$
                     t_j=\sum_{i>j} f_i b^{j-i}
$$
for $0\le j<N/2$ are nonzero integers. This is the long-gap
argument in that note, using the finite irrationality exponent of
$\pi$ and its reciprocal. In particular it holds along any sequence
with the stated sparsity.

Set $W=\lfloor c\sqrt{\log N}\rfloor$ with $0<c\le1$ fixed.
Suppose $E_A B+E_B A\le c'N$ with $c'$ small. Both $A,B$
tend to infinity. Thus the exceptions in each stream total
$o(N)$, as do the covered counts by the single quadratic bound.
Consequently the two linear terms through $N$ have total absolute
mass $o(N)$ and the convolution terms involving any exception
have total absolute mass $O(c'N)$ with implied constant independent
of $c,c'$. Every unit of mass costs at most $1/(b-1)$
in the sum of absolute contributions to all the carries. Terms
beyond $N$ cost $o(1)$ in the range $j<N/2$.

Remaining convolution terms through $N$ are within $2W$ of the
listed center sums. Discard all $j$ within $3W$ of any such sum.
This removes $O_{K,D}(cN)$ sites by the uniform estimate. At the
other sites each remaining future coefficient is more than $W$
places ahead, so the sum of their absolute contributions from covered pairs is
$O(b^{-W}N\log N)=o(N)$. Nonzero integer carries therefore
number at most $O(cN)+O(c'N)+o(N)$. Fixing the constants
sufficiently small contradicts the preceding lower bound.
