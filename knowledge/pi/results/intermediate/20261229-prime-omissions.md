# Absolute normality after sparse omissions at prime odd degrees

**Label — proof sketch.** Use either of the two convergent series
$$
 \pi=4\sum_{j\ge0}(-1)^j\frac{w(2j+1)}{2j+1},\qquad
 w(d)=2^{-d}+3^{-d}\quad\text{or}\quad w(d)=1.
$$
The first is the paired arctangent series of
[sparse omissions](20261229-sparse-omissions.md).
The second is the Gregory–Leibniz series.

* In the paired arctangent series one can omit $O(\log\log n)$
  terms through index $n$ and obtain an **absolutely normal**
  number.
* In the Gregory–Leibniz series $O(\log^* n)$ omissions suffice,
  where $\log^*$ counts iterated binary logarithms to reach at
  most one. There is just one omission per stage.

In each case there is a computable choice, and almost every choice
in the construction works in **every** integer base at once,
including multiples of six. One may leave any prescribed initial
segment intact and make the total absolute size of the omissions
arbitrarily small. The omitted subseries converges absolutely in
both cases. No generalized Riemann hypothesis is needed.
The positions are selected specially. This does not address the
empty mask, and absolute normality of any finite modification
by omissions would already imply that of $\pi$.

## Prime choices with separate factors in the orders

For large integer $X$ choose $16M$ primes $p$, $M=\lfloor X^{1/4}\rfloor$,
satisfying the following conditions.
$$
 X^{0.99}<p\le X,\qquad q_p\mid p-1,\qquad
 q_p>X^{0.64}\text{ prime},\qquad q_p\text{ all distinct},
$$
$$
   q_p\mid\operatorname{ord}_p(B)\quad(2\le B\le X^{0.1}).
                                                               \tag{1}
$$
In particular $q_p\nmid p'-1$ for each other chosen $p'$,
since $q_pq_{p'}>X$.

To prove availability use [Baker–Harman as stated by Kurlberg
and Pomerance, Lemma 19](https://math.dartmouth.edu/~carlp/PDF/par11.pdf#page=13).
There are $\gg X/\log X$ primes through $X$ with a prime factor of
$p-1$ greater than $p^{0.677}$. Discard the primes through $X^{0.99}$,
so these factors exceed $X^{0.64}$. As in their Lemma 20, failure
at base $B$ gives order at most $X^{0.36}$, hence $p$ divides
$$
             \prod_{1\le s\le X^{0.36}} (B^s-1).
$$
The logarithm is $O(X^{0.72}\log X)$, excluding $O(X^{0.72})$
primes for each $B$. Even the union over these bases costs
$O(X^{0.82})$. Each remaining $q$ accounts for at most $X^{0.36}$
primes by counting $p\equiv1\bmod q$, proving availability.
Take the first admissible list by finite search. A stage may
be skipped if there is no such list, which happens at most
finitely often.

## Two choices at one stage

Split the list into sixteen groups of $M$ primes. In the first
series choose one prime independently and uniformly in each
group, omitting the sixteen terms with these odd degrees.
In the second series use only the first group. Write $g=16$ or
$g=1$ accordingly. The stage choices are independent.

Condition on all other stages. Write $z,z'$ for two resulting sums
and let $D$ be the set of primes chosen in exactly one of the
two alternatives at the present stage. For $1\le h\le X^{0.1}$,
the reduced denominator of $h(z-z')$ is
$$
              2^a3^b\prod_{p\in D}p, \qquad 0\le a,b\le X,
$$
where $a=b=0$ in the second series. Each prime survives because
it occurs only once, and in the paired series Fermat gives
$2^{-p}+3^{-p}\equiv 5/6\bmod p$.

For $B$ as in (1), discard at most $X$ initial shifts clearing
any denominator factors dividing $B$. Take $P$ to be the order
of $B$ modulo the remaining denominator, using 1 for modulus 1.
Then
$$
                P\le 6^X X^{32}\quad\text{or}\quad P\le X^2
$$
respectively. For $e(t)=\exp(2\pi i t)$, the absolute value of the average of
$e(h B^u(z-z'))$ over any full period after clearing is at most
$$
                       \prod_{p\in D}\frac{\sqrt p}{q_p}
                      \le X^{-0.14|D|}.                       \tag{2}
$$

Indeed by the Chinese remainder theorem the phase factors into
additive characters on the remaining prime powers, nontrivial
at each $p\in D$. In $P$ the prime $q_p$ occurs to exponent one
since $q_p^2>X$. It comes only from the order at $p$ by (1)
and the orders at the powers of two and three have no prime
factor above three. Average the exponent $u\bmod P$ over shifts
by $t_pP/q_p$ independently for $0\le t_p<q_p$. Each affects
only the character at $p$, traversing a coset of a subgroup
of order $q_p$ modulo $p$. Such a sum has absolute value at
most $\sqrt p$. To see this, the additive sums over the subgroup
at frequencies $v\bmod p$ have total squared modulus $p q_p$
by orthogonality. Every nonzero frequency lies in a coset of
$q_p$ frequencies giving the same sum. This proves (2).

## Averaging the second moment

Write $F_{B,h,L}(z)=L^{-1}\sum_{u<L}e(hB^uz)$.
Its expected squared modulus, conditional on all other stages,
is at most the maximum, over one fixed stage choice, of the average absolute inner product against the other choices. Indeed, let $U$ have the normalized vectors of phases over these $L$ shifts as columns, divided further by the square root of the number of stage choices. Testing $UU^*$ on the normalized all-ones vector gives this second moment. Its norm equals that of $U^*U$, bounded by the largest absolute row sum.
Here all stage choices are equally likely, and every row has
the same upper bound below. In each group the choices agree
with probability $1/M$ and otherwise give two distinct primes.
Thus (2), after discarding the initial shifts and an incomplete
period, gives for every row and hence for the second moment
$$
 \left(\frac1M+X^{-0.28}\right)^g+O((X+P_{\max})/L)
          \ll X^{-g/4}+O((X+P_{\max})/L),                    \tag{3}
$$
where $P_{\max}$ denotes the respective upper bound for $P$.

Take the stages starting at any sufficiently large integer $X_0$.

* For the paired series use $X_{r+1}=X_r^2$. Apply (3) at $X=X_r$
  when $2^{6X}\le L<2^{6X^2}$. The bound is $O((\log L)^{-2})$.
  There are $O(\log\log n)$ stages with $X^{0.99}\le2n+1$.
* For the second series take $X_{r+1}=2^{\lfloor X_r^{1/10}\rfloor}$.
  Apply (3) when $X^4\le L<X_{r+1}^4$. The bound is
  $O((\log L)^{-5/2})$. Eventually $X_{r+2}>2^{X_r}$,
  giving the iterated-logarithm bound.

In both cases the intervals of possible primes are disjoint
when $X_0$ is large. For fixed $B,h$ the conditions in (1) hold
eventually. Summability along $L_{k,t}=\lfloor(1+1/k)^t\rfloor$
for each positive integer $k$ now gives almost sure convergence
to zero on all these sequences simultaneously for every $B,h$.
Interpolate and take $k\to\infty$. Weyl's criterion proves
absolute normality.

## Computable choices

For all $B\ge2$ and $h,k,t\ge1$, the bounds above give
$$
   \mathbb E|F_{B,h,L_{k,t}}|^2
            \ll k^2(1+B+h)^{40}t^{-2}.
$$
Indeed when $t\ge4k$ we have $\log L\ge t/(4k)$.
If $\max(B,h)>X^{0.1}$, use $\log L\ll X^2$ and the trivial
bound. Finitely many skipped stages and small lengths only
change the implied constant. With $Z$ the sum of the squares
weighted by $2^{-B-h-k}/(k^2(1+B+h)^{40})$, its tail after
restricting all four indices to at most $R$ has expectation
$O(1/R)$.

At decision depth $d$ let $A_{d+1}$ be the product of the
numbers of choices through the next decision, known by finite
search. Use $R=2^{2d+2}A_{d+1}$ so the conditional expectation
of the omitted tail in each child is $O(2^{-2d})$. Compute the
finite conditional expectations to accuracy $2^{-d-2}$ and
choose the least approximate value with a fixed tie rule.
These finite expectations are computable by further finite
enumeration. The omitted coefficients in all stages from $X$
on have total absolute value $O(X^{-0.99})$ with an effective
constant by geometric comparison, and the initial $\pi$ is
computable. Conditional expectations of $Z$ on the selected
path stay bounded by summability of the errors. Those for any
fixed finite subsum tend to its value by continuity. Hence
$Z$ is finite there, proving the computable assertion.

The estimates use $\pi$ only as the common translation. Replacing
it by any fixed real has no effect on the probabilistic argument,
and any computable real works for selection. The new input is
the independent variation in the prime order factors, which
persists in bases where the powers of two and three both clear.


## One omission set for both series, and a surviving projection

The first stage rule, with sixteen groups, also makes the
Gregory–Leibniz result absolutely normal using the **same**
omissions. Its pair periods are then at most $X^{32}$ and
(3) is unchanged. The computable selection works by adding
the two nonnegative costs.

For a separate statement with arbitrarily sparse opportunities,
take one prime $p_r$ satisfying (1) at each $X_r$, allowing
$X_{r+1}\ge 2^{2^{10X_r}}$, and choose whether to omit degree
$p_r$ from **both** series. Skip unavailable initial stages.
Denote the two resulting numbers by $x_A,y_A$, respectively.
Apart from countably many binary masks, some common subsequence
of lengths $L_r=2^{6X_r}$ has the properties below in every base $B$. The subsequence may depend on the mask.

* If $6\nmid B$, the pairs $(B^u x_A,B^u y_A)$ modulo one
  become uniform on the two-dimensional torus.
* If $6\mid B$, the joint limiting law is uniform on the fibres
  $6x-5y=t$ modulo one with $t$ distributed as the limiting
  law of $B^u\pi$ modulo one along exactly that subsequence.
  In particular both marginals are uniform. The projection
  can retain the entire unknown distribution of the unmodified
  number.

To prove this, first truncate at stage $r$. The tail of each
omitted series is $O(X_{r+1}^{-0.99})$, negligible after
multiplication by $B^{L_r}$ for fixed $B$. Fix a nonzero
integer character $(a,b)$ of the pair. For two binary masks
inequivalent modulo finite changes the largest differing
degree $p_s$ through stage $r$ tends to infinity. If $5a+6b\ne0$
the prime $p_s$ survives in the reduced difference denominator
by the same Fermat calculation. Its $q_{p_s}$ exceeds every
earlier chosen prime, so the proof of (2) gives an absolute
complete average at most $X_s^{-0.14}$. Earlier stages need
no other order conditions here. After at most $X_r$ clearing
steps a full period is bounded by
$6^{X_r}\prod_{i\le r}p_i=\exp((\log6+o(1))X_r)=o(L_r)$.

Otherwise $(a,b)=k(6,-5)$ with fixed $k\ne0$. All the odd
prime denominators $p_i$ cancel. Each omitted term in this
projection has denominator supported on two and three only.
For $6\mid B$ the projection thus agrees modulo one with
$k B^u\pi$ after at most $X_r$ shifts of the truncated sum.
For $6\nmid B$, choose $v\in\{2,3\}$ not dividing $B$.
The largest differing degree contributes a denominator exponent
$p_s-O_k(1)$ at $v$, strictly larger than all previous ones.
After base clearing the other prime's power, if present, has
order with bounded $v$-valuation, since the order divides the
totient of that prime power. Thus the complete average is zero
by the coset argument of [sparse omissions](20261229-sparse-omissions.md#robustness-across-bases-and-the-finite-deletion-barrier),
again using a period $o(L_r)$.

For all base-character tests except the retained projections,
the normalized phase vectors of any fixed collection of pairwise
inequivalent masks are therefore asymptotically orthogonal.
For a list of $H$ such tests, at most $Hm^2$ inequivalent masks
can have maximum Fourier modulus at least $1/m$ at every
sufficiently large stage. Indeed the sum of squared moduli over
any fixed finite collection is at most $1+o(1)$ per test by
the Gram bound. Take the countable union over lists and $m$,
noting that each finite-change class is countable. Diagonal
selection gives the asserted subsequence with all tested means
vanishing. Refine by compactness to obtain the one-dimensional
limits for $\pi$ in each base. The Fourier coefficients just
computed determine the claimed laws, since uniform measure on
the fibre is obtained from $(x,y)=(t+5z,t+6z)$ with uniform
$z$ modulo one. In particular this argument does not force the
remaining projection to be uniform.
