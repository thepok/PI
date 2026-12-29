# Joint word indicators on π and powers of a moving tail

**Label** — `proof sketch`. Fix the base $b\ge2$ and $t,k\ge1$.
Let $M=4^m$, choose $0\le s,h_1,\ldots,h_t\le C M$, set
$x=\{b^s\pi\}$ and use the ordinary powers $x^j$. Alternatively
use $x=\pi$. Write $d_i^{(j)}$ for fractional digit $h_j+i$ of
$x^j$, counting from zero. In the first stream this is digit
$s+h_1+i$ of $\pi$ for the tail choice. For a joint word of length
$k$, its indicator is the vector indexed by $0\le i<M$ which is one
exactly when that word occurs at $i$ on the $t$ streams together.
Words can cross the right boundary. All assertions are uniform in
the allowed choices for fixed $b,t,k,C$ as $m$ tends to infinity.

Arrange any vector into a $2^m$ by $2^m$ matrix by separating the
even and odd binary places of $i$, as in
[index bits](20261228-index-bits.md). For any fixed integer $R\ge1$:

* At least $tk+1$ joint word indicators have rank greater than $R$
  **over every field**, simultaneously for all sufficiently large $m$.
* Suppose only the length-$k$ word in the first stream is visible.
  Let $E$ be the number of these observed words and $V$ the number
  of their length-$(k-1)$ prefixes. If $E-V<t$, no tables of these
  words predict the other current digits with all error matrices
  of real rank at most $R$. Tables can be arbitrary real functions,
  even chosen after seeing all the digits.
* For $t=2$, if the first stream has at most three adjacent
  pairs in the sample, some pair admits **two distinct current
  digits of the square**, with both triple indicators of rank
  greater than $R$ over every field. This need not supply an
  additional digit in the original stream.

### Adaptive predictions and exceptions

For $s,h_j\le C M^\alpha$ with fixed $0\le\alpha<1$ there is
a stronger joint conclusion. Call a vector representable at bound
$R$ if, with at most $Rm$ individual errors, it is the sum of

1. a matrix of complex rank at most $R$, and
2. a linear combination of adaptive branching programs on the
   $2m$ bits of the index, with total $\sum q_\ell\le Rm$ over
   all programs and labels, using the query counts of
   [adaptive access](20261229-adaptive-index.md).

Coefficients can be complex. There is no prescribed number of
programs. A sum of a bounded number of such vectors with arbitrary
scalar factors has another fixed bound. For read-once programs
the query count is simply the number of internal nodes.

Under this smaller range of offsets, all three conclusions can
require **at the same time** that the indicated word or triple
indicators, or some prediction error, are not representable at
bound $R$. For example, even allowing a bounded-rank correction
and $O(\log M)$ errors, at least $k+1$ length-$k$ words of $\pi$
require more than any fixed multiple of $\log M$ nodes to detect
on the prefix by adaptive read-once programs. The selected words
may depend on $M$. The conclusion applies to mixed sums even
when none of the summands alone approximates an indicator.

## Polynomial separation at shifted powers of a moving tail

Let $L\to\infty$, $0\le s\le C'L$ and let $u_1<\cdots<u_D\le C'L$
be positive integers with $u_1$ and all gaps at least $\epsilon L$,
for fixed $C',D,\epsilon>0$. Write
$$
     X=x,\qquad Y_{ij}=\{b^{u_i}x^j\}.
$$
Every nonzero integer polynomial $P(X,Y)$ of bounded total degree
and height $b^{o(L)}$ satisfies $|P(x,Y)|\ge b^{-o(L)}$.
This includes replacing $Y_{ij}$ by the normalized first $L$
digits, by rounding.

Here is the change required to the
[Taylor argument](20261228-index-bits.md#polynomial-separation-at-distinct-late-starts).
First assume $P$ has degree at most one jointly in the variables
at each row $i$ (no restriction on the degree in $X$).
Write $p=\lfloor b^s\pi\rfloor$, $q_{ij}=\lfloor b^{u_i}x^j\rfloor$.
For $x=\pi$ take $s=p=0$.
Use independent variables $Z_0,\ldots,Z_D$ and form
$$
 Q(Z)=P\left(b^sZ_0-p,\
      \big(b^{u_i}(b^sZ_i-p)^j-q_{ij}\big)_{ij}\right).
$$
For each multi-index $a$, the coefficient of $Z^a$ is divisible
by $b^{w_a}$ where
$$
               w_a=s|a|+\sum_{i\ge1:\ a_i>0}u_i.
$$
The corresponding Taylor coefficient at all $Z_i=\pi$ is bounded
by $b^{w_a+o(L)}$. Indeed whenever $a_i>0$ the row is differentiated
through a single factor, giving just one $b^{u_i}$. Untouched factors
are evaluated at bounded fractional parts. The integer coefficient
vector has height $b^{O(L)}$. As in the linked argument, on a minimal
rational supporting subspace choose coordinate forms greedily in
descending total degree. Their Taylor forms are again a basis by
triangularity. Replace one by evaluation when nonzero and use the
selected coordinates at primes dividing $b$. The product is at most
$|P(x,Y)|b^{o(L)}$, as the matching powers cancel. The [integer Subspace Theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200)
or the product formula in dimension one excludes an exponential
saving for a nonzero value.

The nonzero estimate holds at arbitrary fixed degree. Replace each row
by boundedly many formal copies, assigning repeated factors of the row in
each monomial to distinct copies. Evaluate all copies at the same row
but use separate $Z$ variables in the Taylor proof. Repeated values of
$u_i$ do not affect that proof. Now return to the original polynomial.

To rule out zero, differentiate a vanishing identity in
$\mathbb Q(\pi)$ with respect to the transcendental $\pi$, keeping
integer parts constant, and divide by $b^s$. This gives
$$
   P_X+\sum_i b^{u_i}D_i P=0,\qquad
   D_i=\sum_{j=1}^t jX^{j-1}\partial_{Y_{ij}}
$$
at the same point. Every coefficient in this sum still has bounded degree and height $b^{o(L)}$. The separation of the $u_i$ and the nonzero
estimate force each coefficient to vanish eventually along any
sequence of zeros. This iterates for fixed words in $\partial_X,D_i$.
Taking repeated commutators with $\partial_X$ isolates all coordinate
derivatives by descending induction on $j$, since the $(t-1)$st
commutator gives $t!\partial_{Y_{it}}$ and multiplication by powers of
$X$ preserves vanishing. All partial derivatives through the bounded
degree would vanish, impossible for a nonzero polynomial.

## Compressing a predicted sequence

Let $c\in\mathbb C^t$ be nonzero and $v_i$ take at most $K$
complex values, with $K$ fixed. The vector
$$
          \sum_{j=1}^t c_j d_i^{(j)}+b v_i-v_{i+1}                \tag{1}
$$
has complex rank tending uniformly to infinity. In the smaller
offset range it is not representable at any fixed bound. Neither
the entries of $c$ nor the values of $v$ have size restrictions.

First consider the rank-only claim on a hypothetical failing
subsequence, with rank at most $R$. Take an even integer $f$
large and fixed. Select $f/2$ labels of each parity among the
$2m$ input bits, in a fixed-width band near the top. Let $L=2^p$
where $p$ is the lower endpoint of the band. Set all unselected
bits above the bottom $p$ to zero except the bit just above the
band, which is one. The $2^f$ selected patterns give intervals of
length $L$ starting at $z$ with $L\le z\ll L$ and gaps between
starts at least $L$. Compress the bottom bits in each interval with
weights $b^{-1-i'}$ for relative position $0\le i'<L$. These
factor over the bits, so the resulting matrix has rank at most $R$,
with at most $2R\,2^{f/2}$ parameters by matrix factorization.

The compressed entries of (1) are
$$
                         \sum_j c_j W_{zj}+v_z-b^{-L}v_{z+L},
$$
where $W_{zj}$ is the normalized $L$-digit block at $z+h_j$.
For any fixed $f$, the collection of all these blocks satisfies
no nonzero polynomial relation of bounded degree and height from
a fixed finite list, with the following choice of band.

Pass to limits of $h_j/M$ on a subsequence and group the streams
with equal limits. Put the band a sufficiently large **fixed**
number of places below the top so that the range of $z/M$ is
less than half any positive gap between distinct limits. Then
$L\asymp M$, and the starts $z+\min_{j\in G} h_j$ over patterns
and groups $G$ are all separated by $\gg L$. Within a group a
stream starts an extra $d_j=o(L)$ places later. Its exact tail
is $b^{d_j}Y_{ij}$ minus an integer of size at most $b^{d_j}$,
where $i$ denotes the combined group and pattern. These are
independent affine changes of distinct formal variables. Hence any
proposed relation gives a nonzero polynomial of height $b^{o(L)}$
evaluating to $O(b^{-L})$ on the unrounded tails. This contradicts
the separation estimate above.

Normalize one $c_j$ to one by rescaling the entire expression.
Regard the other $t-1$ block streams as free variables. Solving
for the remaining stream expresses all $t2^f$ entries using only
$$
          (t-1)2^f+2R\,2^{f/2}+(t-1)+K+1
$$
parameters. The last one absorbs $b^{-L}$. The maps are polynomial
over the rationals and come from a finite list for fixed parameters,
including the assignments of endpoint values. For $f$ large this
is too few variables. There is a nonzero integer polynomial relation
on each image by algebraic dependence, contradicting separation.

### Adding adaptive programs

Assume now the smaller offset bounds and a representation of (1)
at bound $R$. Take $\alpha<\beta<1$. Use disjoint bands of width
$2f$ within the $2m$ labels above position $\lceil2\beta m\rceil$
and below the top bit. For each band set the bit immediately above
it to one and all higher bits to zero. This uses disjoint intervals
of indices for different bands.

By averaging there is a band with at most $O_{\beta,R}(f)$
total query count there plus errors in its interval. Choose $f/2$
labels of each parity in it, fixing the other band bits to zero.
Again the bottom bits have length $p$ and $L=2^p$. This time
$s,h_j=o(L)$ so one group suffices in the separation argument.

After compression the program contribution has a polynomial
parametrization in $O_{\beta,R}(f^2)$ further parameters by
[the path argument](20261229-adaptive-index.md#compressing-paths-even-with-repeated-queries).
Here the bottom-bit law is proportional to $b^{-i'}$ instead of
$10^{-i'}$, still a product. For multiple programs take their
disjoint lists of states with a common source and scalar sink,
absorbing the scalar weights into the source. Contributions passing
through no kept state just add to its constant output. There are
only finitely many maps for fixed $f,R,\beta$.
At most $O_{\beta,R}(f)$ compressed entries have errors. Give
each such entry one further free parameter. For sufficiently large
fixed $f$ the preceding parameter count is still strictly below
$t2^f$, a contradiction.

## From the compressed sequences to words

Call an edge small if its indicator has real rank at most $2^R$,
or, when the smaller offset bounds apply, if it is representable
at bound $R$. Otherwise keep the edge. For a binary matrix,
rank at most $R$ over **any** field implies at most $2^R$
distinct rows by projection on independent columns. Thus every
kept edge meets all the indicated conclusions.

Use a finite directed graph whose edges specify the $t$ current
digits. The path has one edge for each position in order. Write
$E_*$ for the number of kept edges and $V_*$ for the number of
their initial vertices. Then
$$
                              E_*\ge V_*+t.                       \tag{2}
$$

On the kept edges the functions $b v(\mathrm{initial})-
v(\mathrm{terminal})$ have dimension $V_*$ when $v$ is zero off
those initial vertices. Injectivity follows at a vertex of maximal
absolute value. If (2) fails there is a real dependence between
these columns and the $t$ digit columns with some digit coefficient
nonzero. Evaluating it on the path gives (1) as a linear combination
of the discarded edge indicators. Since the graph size is bounded,
the sum has bounded real rank in the first case, or a representation
at another fixed bound in the second. This contradicts (1).

For joint words use the two length-$(k-1)$ ends as vertices.
An initial vertex indicator is a sum of at most $b^t$ extension
indicators. If all those extensions are small at $R$, the vertex
is small at a fixed larger bound. Starting with length one, where
(2) forces at least one initial vertex and $t+1$ kept edges, induct
at the larger bound on length $k-1$ and apply (2) at $R$ to obtain
$tk+1$.

For prediction use the first stream's words as edges, again using
the two ends as vertices. Each observed word specifies the predicted
tuple including its true first digit. If $E-V<t$ the same real
dependence argument on **all** the observed edges gives (1) as a
linear combination of prediction errors. The coefficients may vary
with the window. Thus the errors cannot all have bounded real rank,
or all be representable at a fixed bound in the stronger setting.

Finally take just the first two streams and use the first-stream
pair and the current square digit as the edge, with the two
first-stream digits as vertices. At least two initial vertices
must be kept. Otherwise all but at most one first-digit indicator
are sums of small indicators, and the remaining one is too up to
a constant, contradicting (1) with just the first digit. Thus at
least four edges are kept. With only three input pairs one of them
occurs with two different square digits on kept edges. Every
digit-valued prediction rule fails on at least one such edge.
This includes nonlinear rules and modular computations with
outputs lifted to ordinary digits. These are restrictions on
joint predictions. The fourth pair of $\pi$ alone is still open.
