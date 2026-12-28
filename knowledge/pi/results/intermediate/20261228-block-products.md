# Products of overlapping digit blocks of π

**Label** — `proof sketch`. Fix an integer base $b\ge2$ and $C>0$.
Let $L$ tend to infinity and read blocks of $L$ fractional digits
of $\pi$ at arbitrary zero-based starts $0\le s\le CL$. Write
$$
 Q=b^L,\quad p_s=\lfloor b^s\pi\rfloor,\quad
 x_s=b^s\pi-p_s,\quad W_s=p_{s+L}-Q p_s=\lfloor Q x_s\rfloor .
$$
Thus $W_s$ is the block integer, with leading zeros allowed. There
are **no restrictions on overlaps**. In the statements below all
list lengths and polynomial degrees are bounded by fixed constants.
Repetitions are allowed.

## What the actual blocks determine

* On starts where the **last digit is nonzero**, every product of
  $k$ blocks determines the multiset of starts, for all sufficiently
  large $L$. This includes $W_iW_j=W_u W_v$ with arbitrarily
  close or arithmetically related starts. The same uniqueness holds
  for the whole family of integers $bW_s+a$, with one freely chosen
  appended digit $1\le a\le b-1$ on each factor. In this case the
  product also determines the appended digits.
* On starts where the **first digit is nonzero**, different
  multisets of $k$ starts give products separated by
  $b^{kL-o(L)}$. This stronger spacing holds on **all** starts for
  the integers $Q+W_s$ obtained by prepending the digit one.
* For the unmodified integers, all equalities of products come
  from matching blocks by radix shifts across zero digits at both
  ends. The precise rule and a lower bound for unequal products
  are given below.

These conclusions use [the polynomial estimate on the actual
tails, (3)](20261228-cauchy-rank.md#arithmetic-estimate-at-the-actual-tails)
and hence the [integer Subspace Theorem for curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200).
The statements concern products of actual contiguous blocks. They
are compatible with a [sparse word-avoiding expansion](20261227-sparse-subspace.md)
satisfying the same arithmetic hypothesis. There is no prescribed
digit conclusion or effective first valid length.

## Lifting small polynomial relations

At $t$ starts $s_i$, let $P$ be an integer polynomial of total
degree at most $d$, of maximum coefficient $H\le b^{\alpha L}$,
where
$$
       M=\binom{2t+d}{d},\qquad 0\le\alpha<1/M .
$$
For all sufficiently large $L$, uniformly in those choices,
$$
  P((W_{s_i})_i)=0
  \quad\Longleftrightarrow\quad
  P\big((b^{s_i}X+p_{s_i}Y+p_{s_i+L})_i\big)\equiv0             \tag{1}
$$
as a polynomial in two indeterminates. Thus a relation at a single
tuple with small enough coefficients must actually hold on an
entire affine image of the plane.

Indeed expand
$$
         R(U)=P\big((U x_{s_i}-x_{s_i+L})_i\big).
$$
Each coefficient has absolute value $O_{d,t}(H)$. If nonzero,
it has absolute value at least $H^{1-M}b^{-o(L)}$ by the cited
estimate, since it is an integer polynomial of degree at most
$d$ and height $O_{d,t}(H)$ in at most $2t$ tails. The starts are
bounded by $(C+1)L$. Repeated tails may be combined. If $R$ has
degree $j$, the leading term at $Q$ dominates all lower terms
since $H^M b^{o(L)}=o(Q)$. In particular
$$
               |R(Q)|\ge Q^j H^{1-M} b^{-o(L)}.                 \tag{2}
$$
Therefore a zero requires $R\equiv0$. Replace $\pi$ in the tails
by $T$, keeping all integer prefixes fixed. Since $\pi$ is
transcendental, the identity holds in $\mathbb Q[U,T]$. It is
exactly the right side of (1) with $X=(U-Q)T$ and $Y=-U$.
This substitution is injective by considering the top power of $T$.
The reverse implication follows by $X=0,Y=-Q$.

One may reduce $M$ to the maximum size of the coordinatewise
downward closure of the support of a coefficient of $R$ as a
polynomial in the formal tails. This is the more precise form of
the cited estimate.

## Multiplicative collisions

For products of $k$ terms on either side take
$$
                         M_k=2^{k+1}-1 .
$$
Fix $0\le\alpha<1/M_k$ and positive integers $p,q\le b^{\alpha L}$.
Then
$$
               p\prod_{i=1}^k W_{s_i}=q\prod_{i=1}^k W_{t_i}     \tag{3}
$$
holds exactly under the following two conditions, for all large $L$.

1. $p b^{\sum_i s_i}=q b^{\sum_i t_i}$.
2. There is a matching of the lists in which a match $s<t$
   requires **all zeros** in each of the two digit intervals
   $[s,t)$ and $[s+L,t+L)$. Use the symmetric rule for $t<s$.

To attain the indicated multiplier range, first use only the top
coefficient of $R$, namely
$p\prod_i x_{s_i}-q\prod_i x_{t_i}$. Its downward closure has size
at most $M_k$ since each monomial contributes at most $2^k$
submonomials and the constant is shared. Thus if nonzero its
contribution dominates the lower powers as before. If (3) holds,
this coefficient vanishes. Replace $\pi$ by $T$ in it and factor.
Writing
$$
                    A_s=p_s/b^s,\qquad B_s=p_{s+L}/b^s ,
$$
we obtain condition 1 and equality of the multisets of $A$ values.
Matched starts with $A_s=A_t$ have $|s-t|=o(L)$, since $x_s$
and $x_t$ are both at least $b^{-o(L)}$ by the same small-value
estimate and $x_t=b^{t-s}x_s$. This also shows that $W_s$ is
positive and $b^{L-o(L)}$ throughout the range. Condition 1 now
makes $p/q$ a power of $b$ with exponent $o(L)$. Reduce the
fraction so both multipliers are $b^{o(L)}$.

Now (1) lifts (3) to equality of products of linear polynomials.
After taking out $b^s$ from a factor the monic linear polynomial is
$X+A_sY+B_s$. Unique factorization gives both conditions, since
$A_s=A_t$ and $B_s=B_t$ are exactly the two zero tests. The
converse follows by substitution. A strict match would give
$W_t=b^{t-s}W_s$, impossible if the last digit of $W_t$ is nonzero.
For the appended integers $bW_s+a$ the top test is unchanged up to
a common factor $b^k$. An analogous strict match would give
$bW_t+a'=b^{t-s}(bW_s+a)$, impossible modulo $b$. At equal starts
the appended digits must coincide.

For products of different bounded numbers of factors, (3) is
impossible already by size since each block is $b^{L-o(L)}$ and
$\alpha<1$. The argument for whole prefixes uses a different
scale and is [given separately](20261228-prefix-products.md).

In particular for two distinct multisets of $k$ blocks ending
in nonzero digits, the ratio of their products in lowest terms
has maximum numerator or denominator at least $b^{(1/M_k-o(1))L}$.
This follows by fixing $\alpha$ arbitrarily close to $1/M_k$.

## How close can unequal products be?

First take $p=q=1$. The top coefficient of $R$ in the product
difference is $\prod_i x_{s_i}-\prod_i x_{t_i}$. It can vanish
only when the multisets of $A$ values agree and the index sums
agree, by factoring over $\mathbb Q$ after replacing $\pi$ by $T$.
If every selected block starts in a nonzero digit, no two distinct
selected starts can have the same $A$. Thus different multisets
give the lower bound $b^{kL-o(L)}$ by (2). For $Q+W_s$ replace
$x_s$ by $1+x_s$ in $R$. The roots are now $(p_s-1)/b^s$, strictly
increasing in $s$, so the same bound holds without digit conditions.

Even allowing arbitrary leading and trailing zeros, let $r$ be the
least positive integer with $b^{r(r-1)/2}\ge k$. Unequal products
of $k$ blocks differ by at least
$$
                          b^{(k-r)L-o(L)} .                       \tag{4}
$$
This is useful for large $k$ since $r=O(\sqrt{\log(2k)})$.
By (2) it suffices to show that if the top $r+1$ coefficients of
$R$ vanish, the products agree. If $r\ge k$ this is immediate.

Replace $\pi$ by $T$ in the coefficients as before. By top-degree
matching, the $A$ multisets and the sums of starts agree. Divide
by the common leading term including $U^k$ and take formal logarithms
in $U^{-1}$ over $\mathbb Q(T)$. Equality through order $r$ gives
equality of the sums of
$$
          \left(\frac{B_s-QT}{T-A_s}\right)^j,\qquad 1\le j\le r .
$$
For each fixed $A$, the coefficient of $(T-A)^{-j}$ gives equality
of the $j$-th power sums of $B_s-QA$ within that class. By the
equal counts this also gives equality for the $B_s$ themselves.

The $B_s$ are truncations of the **same** number $Q\pi$ to $s$
fractional places. Cancel equal values in a class and suppose the
remaining distinct values are $y_1<\cdots<y_m$. There must be at
least two, by the equal counts. Consider
$$
             f(Y)=\prod_{j=2}^{\min(m,r+1)}(y_j-Y).
$$
If $m\le r+1$ the sums of $f$ cannot agree. Otherwise let $a$ be
the first fractional position where $y_1,y_2$ differ, starting
at one. For $j\ge2$,
$$
 y_j-y_1\ge b^{-a},\qquad y_m-y_j<b^{-a-j+2},
$$
since $y_j$ contains at least $a+j-2$ fractional places. Hence at
every point beyond $y_{r+1}$ the value of $f$ has the same sign
and magnitude strictly below $f(y_1)b^{-r(r-1)/2}$. The excess
from one side over the other there has modulus less than $f(y_1)$
since each side has at most $k$ terms. This cannot compensate
even one copy of $y_1$. Thus each $A$ class matches in $B$ as
well, proving (4).
