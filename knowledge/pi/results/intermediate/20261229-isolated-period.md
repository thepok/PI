# Binary linear recurrences on a three-pair tail

**Label** — `proof sketch`. Suppose the fractional digits of $\pi$
in a fixed base $b$ have just three recurrent adjacent pairs.
Relabel the tail $0,1$ so $1$ is the isolated digit. For every
sufficiently large $n$ and every window of $n$ digits starting at
$i\le Cn$ within that tail, any nonzero binary linear recurrence
$$
      \sum_{j=0}^r c_j u_{m+j}=0\quad\text{in }\mathbb F_2
                \quad (i\le m<i+n-r)
$$
on the marker bits $u_m$ satisfies
$$
                      r\ge 2\log_2 n-O(1).                    \tag{1}
$$
This allows zero end coefficients. The same lower bound holds
for affine recurrences over $\mathbb F_2$, for either single-digit
indicator, and **separately for the indicator of each of the three
pairs** on $n-1$ starts. This tests exact parity relations, which
may survive full Hankel rank in characteristic zero.

The proportional-window version uses the integer Subspace Theorem
input of [interval rank](20261227-interval-rank.md). With the
[Anderson determinant input](20261228-mask-bases.md#a-short-digit-window),
(1) holds simultaneously on **every** $i/h\le n\le i$ at starts $i$
outside $O_b(h^2\log^2 h)$ exceptional dyadic bands, for all large
integers $h$. This uses the exponential identity $e^{2\mathrm i\pi}=1$. Hence on $[X^\theta,X)$,
$0<\theta<1$, for every fixed $0<\epsilon<2$, any binary linear
recurring sequence of order at most $(2-\epsilon)\log_2 X$
differs from each indicated mask in
$\gg_{\theta,\epsilon}(\log X)^{3/2}/\log\log X$ places, under that
input. The predictor may depend on $X$. The same lower bound
counts failures of any fixed nontrivial affine parity relation
of this order where its shifts fit entirely in the range.

The improvement over counting legal states comes from a period bound.
There are about $\varphi^r$ legal binary states of length $r$ without
consecutive ones, where $\varphi=(1+\sqrt5)/2$. For **linear**
recurrences the period of a legal orbit is $O(2^{r/2})$.
The factor two in (1) is sharp for a deduction from period alone.

## A period bound in characteristic two

Consider a bi-infinite periodic binary sequence $u$ with
$u_nu_{n+1}=0$ at every index. Let its minimal recurrence over
$\mathbb F_2$ have degree $r$. Then its least period is at most
$$
                            C_0\,2^{r/2}                     \tag{2}
$$
with an absolute constant $C_0$. We prove this below, including
the elementary estimate on odd orders used in the proof.

We may assume $u$ is nonzero. Factor its minimal polynomial for
the shift operator over $\mathbb F_2$ into powers of distinct
irreducible factors, indexed by $j$, of degrees $d_j$ and
multiplicities $l_j$. The roots in one factor form one squaring
orbit of nonzero elements of odd order $m_j$ dividing $2^{d_j}-1$.
Write $P=\operatorname{lcm}_j m_j$ and $l=\max_j l_j$.
The polynomial divides $(X^P-1)^{2^k}=X^{P2^k}-1$ for
$k=\lceil\log_2 l\rceil$. It suffices to bound $P$ by a constant
times $2^{r_*/2}$, where $r_*=\sum_j\min(l_j,2)d_j$.
Indeed $r-r_*\ge l-2$ pays for $2^k$ up to an absolute factor.

Over the splitting field decompose $u$ into its generalized root
components $\lambda^n f_\lambda(n)$, where $f_\lambda$ has period
dividing $2^k$. This follows by the direct sum decomposition into
generalized eigenspaces of the shift on the space spanned by its
translates. On the $\lambda$ component the $2^k$-th power of the
shift acts by $\lambda^{2^k}$. At a simple root $f_\lambda$ is
a nonzero constant by minimality. Distinct odd-order frequencies
$\lambda^n$ are independent even with $2^k$-periodic coefficients,
by restricting to each residue modulo $2^k$ and using Vandermonde.

Consequently, for each simple root $\lambda$, there are two roots
$\mu,\nu$ other than the pair $\lambda,\lambda$ with
$$
                         \lambda^2=\mu\nu.                    \tag{3}
$$
Otherwise the frequency $\lambda^2$ in $u_nu_{n+1}$ has nonzero
constant coefficient $\lambda f_\lambda^2$. The new roots must
be distinct because squaring is injective.

At degree $d_j\ge3$, (3) holds for a pair other than
$\{\lambda^2,1\}$ as well. Indeed, squaring the expansion of $u$
pointwise gives $u$ again, so uniqueness implies
$f_{\lambda^2}=f_\lambda^2$ and $f_1(n)\in\mathbb F_2$, with
$f_1=0$ if the root is absent. If the diagonal and this one pair
were the only contributions, dividing the vanishing coefficient
by $f_\lambda^2$ would give
$$
          \lambda+ f_1(n+1)+\lambda^2 f_1(n)=0,
$$
impossible for degree at least three.

Call an index $j$ exposed if $m_j$ does not divide the lcm of
the other orders. First account for every exposed index.
For $l_j\ge2$ its entire order costs at most $2^{d_j}$, as
permitted. The lcm for exposed simple indices of degree below
three is at most three, so take the remaining exposed simple indices of
degree at least three. Choose (3) for one root $\lambda$ of each,
excluding the pair $\{\lambda^2,1\}$. At least one of $\mu,\nu$ in (3) belongs to that
same factor. Otherwise the order of $\lambda^2$ divides the lcm
of the other orders.

* If both are from that factor, write $m=m_j,d=d_j$. Dividing
  the exponent congruence by two gives
  $1\equiv 2^u+2^v\bmod m$, with $0,u,v$ distinct modulo $d$.
  Indeed neither summand can be 1 modulo $m>1$, and the roots
  are distinct. By the estimate proved below,
  $m\le 2^{d/2}+1$ for $d\ge20$. At a given degree $d$,
  if there are at least two such indices, their lcm is already
  at most $2^d$. Thus the total loss compared to the budget
  $2^{\sum d_j/2}$ here is bounded by an absolute constant, using
  the convergence of $\prod_{d\ge20}(1+2^{-d/2})$ and allowing a
  fixed loss at each smaller degree.
* Otherwise exactly one, say $\mu=\lambda^{2^v}$, belongs to that
  factor. Again put $m=m_j,d=d_j$. The other root has order
  $b'=m_{j'}$ dividing $m$, so
  $j'$ is not exposed. We have
  $$
           m/b'=\gcd(m,2^v-2)\mid 2^f-1,\qquad
           f=\gcd(d,v-1)<d .
  $$
  Here $v\not\equiv1\bmod d$ since $\nu\ne1$, and the displayed
  formula follows by taking the order of $\lambda^{2-2^v}$.
  Set $e=d_{j'}$, a divisor of $d$ since $\nu$ belongs to the field
  with $2^d$ elements. We claim
  $$
           m\le 2^{(d+e)/2}(1+2^{-e/2}).                         \tag{4}
  $$
  This holds immediately for $e=d$. If $f,e\le d/3$ it follows
  from $m\le(2^f-1)(2^e-1)$ and $f+e\le(d+e)/2$.
  Otherwise one divisor is $d/2$ and the smaller one is $w$.
  Since $m$ divides both $(2^{d/2}-1)(2^w-1)$ and $2^d-1$,
  $$
      m\le(2^{d/2}-1)\gcd(2^{d/2}+1,2^w-1).
  $$
  The gcd is 1 if $w\mid d/2$. Otherwise $w$ is even and
  $d/2\equiv w/2\bmod w$, so the gcd is at most $2^{w/2}+1$.
  This proves (4).

Group the indices in the second case by their chosen partner
degree $e$. If at least two distinct partner indices occur for
that degree, their joint lcm divides $2^e-1$, within the bound
$2^{\sum d_{j'}/2}$ over these distinct partners. Each exposed
index in this group contributes a further factor at most
$m/b'\le 2^{d/2}$. If there is a single partner, apply (4)
to one exposed index, thereby also covering the partner, then
use just the ratio for all others. Thus each partner is charged
once. The losses have bounded product because
$\prod_{e\ge1}(1+2^{-e/2})$ converges.

Let $P_0$ be the lcm of all orders covered so far, including the
chosen partners. Then $(P/P_0)^2$ divides the product of the
remaining orders. For every prime whose exponent in $P$ exceeds
that in $P_0$, the full exponent must occur at least twice among
the remaining orders, since a sole index attaining it would be
exposed. Hence the remaining contribution is bounded by
$2^{\sum d_j/2}$ over the remaining indices. This proves (2)
subject to the next elementary estimate.

## A congruence with three powers of two

Suppose $d\ge20$, $m\mid 2^d-1$, $m>1$ and
$1\equiv 2^u+2^v\bmod m$ with $0,u,v$ distinct modulo $d$.
Then $m\le 2^{d/2}+1$. Write $a\le b\le c$ for the three cyclic
gaps of these exponents, so $a+b+c=d$. Rotating all exponents
modulo $d$ preserves the signed relation. With $c$ the wraparound
gap and the first exponent zero, put $Y=2^{a+b}$ and let $Z$ be
the middle power, either $2^a$ or $2^b$. We obtain
$Y\equiv s+tZ\bmod m$ with $s,t\in\{1,-1\}$, not both negative.

* If $c\ge d/2+1$ then $0<Y-s-tZ\le2Y+1\le 2^{d/2}+1$.
  If $c=d/2+1/2$ the conclusion still follows for $Z\le Y/4$.
  When $Z=Y/2$, the only potentially excessive value is $3Z-1$,
  but then $m$ divides both $9Z^2-1$ and $2^d-1=8Z^2-1$,
  impossible.
* If $c=d/2$ we have $Y^2\equiv1\bmod m$, so
  $m\mid Z(Z+2st)$ and $m$ is odd. This suffices unless
  $Z+2st=0$, when $Y\equiv\pm1\bmod m$ suffices instead.

Let $c<d/2$. Rotate to make $a$ the first gap, and write $A=2^a$
and $B,C$ for the remaining two powers of gaps in cyclic order.
Then $ABC\equiv1$ and $1\equiv sA+tAB\bmod m$ with fresh signs
$s,t$ not both negative. Thus $AB\equiv t(1-sA)$ and
$AC\equiv s(C-t)$. It follows that $m$ divides the integer
$$
          \frac{sB(C-t)-tC(1-sA)}{\min(B,C)} .
$$
The denominator is a power of two. For $(s,t)=(1,1),(1,-1)$
the numerator is positive, using $B\ge A$, and for $(-1,1)$ it
is negative. Its absolute value **after division** is at most
$2^c(1+2^{a-b}+2^{-b})+1$. This suffices for $c\le d/2-3/2$
or $b\ge a+2$, since the parenthesis is at most $5/2$ in
general and at most $11/8$ in the second case.

It remains that $d-2c\in\{1,2\}$ and $b-a\in\{0,1\}$. Return
to the rotation with wraparound gap $c$ and its signs $s,t$.
Write $D=2^{d-2c}$ and $L=Z^2/Y\in\{1/2,1,2\}$. We have
$D\equiv Y^2\equiv1+2stZ+LY\bmod m$, where 2 is invertible.
Substituting for $Y$ gives
$$
             m\mid 2\big[t(2s+L)Z+1+Ls-D\big].
$$
If $2s+L=0$ the constant term inside the brackets is $-1-D$.
Otherwise $|2s+L|\ge1$, $|1+Ls-D|\le5$ and
$2^{d/4-1}\le Z\le2^{d/4+1}$. Thus the integer is nonzero
and its absolute value is at most
$8Z+10\le 2^{d/4+4}+10\le2^{d/2}+1$, as claimed.

## Passing to actual digits

An irrational expansion with just three recurrent pairs eventually
has two digits, both crossings and one loop. Indeed the graph
of the recurrent pairs is strongly connected. With three or more
vertices it would be a directed cycle, giving eventual periodicity.
With two vertices one digit has no loop and its indicator is the
marker $u$.

For either arithmetic input above we use only that the $n$ raw
digits admit no real linear recurrence of degree at most $n/3$
holding wherever it fits. Suppose a binary recurrence as in (1)
exists with $r\le2\log_2 n$. Delete its zero end coefficients,
say $a$ on the left and $b'$ on the right, and trim these same
ends from the word. The remaining recurrence has degree
$q=r-a-b'$ and nonzero end coefficients. At $q=0$ the trimmed
word is all zero. Otherwise it extends uniquely to a bi-infinite
periodic binary word by the reversible recurrence on $q$-bit
states. This extension still has no consecutive ones. Indeed
the product of neighboring bits is a linear observable of the
tensor square of the state, with invertible transition on a space
of dimension $q^2$. By Cayley–Hamilton, the $n-a-b'-1\ge q^2$
consecutive zero products within the trimmed word imply that
every product vanishes, in both directions.

By (2) the extension has period $t\le C_0 2^{r/2}$, taking
$t=1$ for the zero word. If $t\le n/4$, equality at distance $t$
on the trimmed word supplies a real recurrence on the whole
raw word of degree $a+b'+t\le n/3$, using coefficients $-1,1$
at offsets $a,a+t$ and zeros elsewhere. Hence $t>n/4$, proving
(1). Substituting $u,1+u$ for the digit masks, or
$u_m,u_{m+1},1+u_m+u_{m+1}$ for the masks of $10,01,00$,
respectively, reduces any indicated affine recurrence to a
recurrence on $u$ after differencing away the constant. Its degree
increases by at most two and the polynomial stays nonzero since
$\mathbb F_2[X]$ has no zero divisors. This proves all local claims.

For $10$, use one trailing zero coefficient after differencing,
so the declared width increases by two and only the $n-r-2$
available rows are required.

For the discrepancy bound, choose
$\max(\theta,1-\epsilon/2)<\eta<\beta<1$. Take
$h=\lfloor c\sqrt{\log X}/\log\log X\rfloor$ with $c>0$
sufficiently small. Then $\gg\log X$ good dyadic bands
$[P,2P)$ lie inside $[X^\eta,X^\beta]$. In each pack
$\gg h$ disjoint windows of length $n=\lceil 3P/h\rceil$.
The bound $2\log_2 n-O(1)$ exceeds $(2-\epsilon)\log_2 X$
uniformly. Each window must contain a mismatch, using the
$n-1$ internal starts for pair masks. The same argument forces a
violation of the parity relation in each window. This gives the stated
bound. The proportional-window input alone gives
$\omega(\log X)$ by first fixing $h$ arbitrarily large.

For sharpness of the period argument, let $\alpha$ generate the
nonzero multiplicative group of the field with $2^k$ elements and
$L$ be a nonzero binary linear functional on that field. Then
$v_n=L(\alpha^n)$ obeys a recurrence of degree at most $k$ and
has least period $2^k-1$, since a period $t$ would force
$L((\alpha^t-1)\alpha^n)=0$ for every $n$. Interleave zeros
by $u_{2n}=v_n,u_{2n+1}=0$. This word has no consecutive ones,
period $2(2^k-1)$ and a recurrence of degree at most $2k$ by
substitution $X\mapsto X^2$. Thus the exponent $1/2$ in (2)
cannot decrease. The argument leaves open whether $\pi$ has a
three-pair tail.



## A statement without a tail assumption

For **the actual raw digits of $\pi$** the disjoint-window proof
gives the following under the same short-window input. No choice
of codewords can generate $[X^\theta,X)$ at cost
$o((\log X)^{3/2}/\log\log X)$ if each edit or restart costs one
and each codeword is a binary word without $11$ satisfying an
affine parity recurrence of width at most $(2-\epsilon)\log_2 X$
(where width means largest allowed shift). Replace the two letters
by any two distinct digits of the base. Both digits, the coefficients
and the starting state may change at each restart. Edits may insert,
delete or substitute a single digit. The lower bound is uniform
and of order at least $(\log X)^{3/2}/\log\log X$ up to a constant
depending on the fixed parameters.

Indeed each disjoint test window left intact inside a single
codeword would violate (1). The argument there only needs the
two-letter relabeling and isolation within the window, and the
recurrence restricts to any sufficiently long contiguous factor.
At most two disjoint windows can be affected by a single edit or
join. The weaker arithmetic input again gives cost $\omega(\log X)$.
This leaves all three-pair streams with sufficiently high binary
recurrence order as possibilities.
