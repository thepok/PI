# Repetitive covers and a reflection test for degree-two morphic tilings

## Quantitative cost of covering by powers

**Label** — `proof sketch`, using the [varying-cofactor estimate](20261228-mask-bases.md#exceptional-scales-with-independent-cofactors)
and, for pieces longer than their starting index, the qualitative
[two-term separation](20261227-shifted-blocks.md#separation).
Fix an integer base $b\ge2$ and index fractional digits from zero.
Cover the first $N$ digits of $\pi$ by intervals, allowing overlaps.
An interval of length $l$ costs $l$. If it has a period $p<l/2$,
allow instead the cost
$$
    w(\gamma)=\gamma^{-3/2}(1+\log(1/\gamma)),
    \qquad \gamma=1-2p/l.
$$
Then the total cost is
$$
                    \gg_b G(N)=\frac{(\log N)^{3/2}}{\log\log N}.
$$
In particular any cover by singletons and powers of exponent
at least $2+\tau$ takes $\gg_{b,\tau}G(N)$ pieces for fixed $\tau>0$.
More generally cost $o(G(N))$ covers $o(\log N)$ harmonic mass,
where position $i$ has mass $1/(1+i)$.

There is a separate error-tolerant version. Fit each of $M$ intervals
covering the prefix by a periodic sequence of arbitrary period at most
$$
               1+C i\frac{\log\log N}{\sqrt{\log N}}
$$
at start $i$, with fixed $C$. If the total mismatch count is $D$,
then $M+D\gg_{b,C}G(N)$. Periods and templates may vary independently.

### A uniform bound as the exponent approaches two

For any large $h$, outside $O_b(h^2\log^2 h)$ dyadic bands $[P,2P)$,
every piece of length $l\le i$ starting at $i$ in the band and
having period $p<l/2$ satisfies
$$
                  l/i\le w(\gamma)/h .                          \tag{A}
$$
Indeed let $u,v$ be powers of two with
$u\le\gamma<2u$ and $v\le l/i<2v$. Failure requires
$$
                v\gg \frac{1+\log(1/u)}{h u^{3/2}}.
$$
Repeat the $p$ digits forever to get an approximation of error
at most $b^{-i-l}$ with written denominator $q=b^i c$,
$c=b^p-1$. We have $P\le\log_b q\le 4P$. Round
$\delta_*=(\log c)/\log q\le v$ upwards on a mesh of width $uv/8$,
capping the result $\delta$ at one. Use $h'=\lceil K/(uv)\rceil$
with a sufficiently large absolute constant $K\ge4$. Then
$$
 (1+\delta+1/h')\log_b q
 \le i+2p+(uv/8+uv/4)\,2i\le i+l .
$$
Thus the varying-cofactor bound applies. There are $O(1/u)$ grid
choices and the band count at these $u,v$ is
$O_b(u^{-3}v^{-2}\log^2(2/(uv)))$. On the failure range the logarithm
is $O(\log h)$. Summing first over $v$ gives
$O_b(h^2\log^2 h/(1+\log(1/u))^2)$, summable over dyadic $u$.

Take $J=\lfloor\log_2 N\rfloor$ and $h=\lfloor c\sqrt J/\log J\rfloor$.
By choosing $c>0$ small enough, fewer than any prescribed fraction
of the first $J$ bands are exceptional. Discard these bands, their
immediate successors and the $O(\log h)$ bands below $4h$.
A periodic piece with $p<l/2$ and $l>i$ has bounded length depending
only on $b$. Otherwise it contains identical blocks of length $l-p$
at $i,i+p=O(l-p)$, contradicting two-term separation. Hence any
such piece meeting the retained bands starts in a good band and
has $l\le i$, once $N$ is large. Its harmonic mass is at most
$w(\gamma)/h$ by (A). For pieces charged $l$ count just the
retained positions, of mass at most $1/h$ each. The retained mass
is $\gg J$ and the discarded fraction can be arbitrarily small.
This proves both covering statements.

For the periodic fits, split at each mismatch, leaving at most
$M+D$ exact pieces and $D$ singletons. The period bound still
holds at later starts. A piece with $l\ge4p$ has bounded cost.
Each other piece meeting the retained bands has $l<4p$ and so
has harmonic mass $O_C(1/h)$ by the period bound, since $i\gg h$
there. The same count proves the claim. The single-marker
[sparse construction](20261227-distinct-differences.md) illustrates the
scale, with $O(G(N))$ singleton markers and zero runs, or one
constant fit with $O(G(N))$ errors. No exclusion of three recurrent
pairs follows from these cost bounds.

## The square endpoint and small affine relations

**Proof sketch (2026-12-31).** Research funded by Marcel Richter (thepok).
[Maity, Theorem 3.4](https://arxiv.org/html/2612.48291v1) characterizes
ultimately periodic infinite words by bounded square length of all their
finite factors. Here a piece is one letter or $XX$, and the square
length is the minimum number of pieces. That characterization alone
says only that the square lengths of factors of $\pi$ are unbounded.
The preceding quantitative power cover requires exponent strictly
greater than two. The exact square endpoint admits a different,
qualitative but uniform strengthening for the actual $\pi$.

Fix a base $b\ge2$ and $0\le\alpha<1/3$. For a length-$2L$
piece beginning at zero-based index $i$, let $W_1,W_2$ be the
integers encoded by its two length-$L$ halves, including initial zeros.
Allow a piece if there exist integers $p,q,m,c$ with
$$
 (p,q)\ne(0,0),\qquad \max(|p|,|q|,|c|)\le b^{\alpha L},
 \qquad p W_1+q W_2=m b^L+c.                    \tag{B}
$$
This includes squares and complementary squares ($W_1+W_2=b^L-1$),
as well as many bounded-cofactor relations with a small residual.
Singletons are allowed separately. The conclusions are:

* For every $C>0$, no such length-$2L$ piece with $i\le CL$
  exists for all sufficiently large $L$, uniformly in the
  coefficients in (B).
* Every cover of the first $N$ digits by these pieces and
  singletons, even with overlaps, requires $\omega(\log N)$ pieces.
  More generally the minimum number covering any proportional
  window $[S,(1+\lambda)S)$, for fixed $\lambda>0$, tends to infinity
  as $S\to\infty$.
* The restriction $\alpha<1/3$ cannot be relaxed even to
  $\alpha=1/3$ at every length: if $3\mid L$, every pair of
  base-$b$ blocks of length $L$ satisfies (B) with $\alpha=1/3$.
  For $\alpha>1/3$ this holds for all sufficiently large $L$.

The plain square-length statement follows by restricting the
permitted pieces to letters and exact squares.

**Arithmetic argument.** This uses the
[independently checked integer Subspace Theorem for curve periods](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
(the same source underlying the two-term separation above).
Write $B=b^L$, $H=b^{\alpha L}$, $x=\pi$,
$R_1=\{b^i x\}$ and $R_2=\{b^{i+L}x\}$.
Then $0\le R_j-W_j/B<1/B$ and (B) implies
$$
 |pR_1+qR_2-m|< 3H/B .
$$
Let $U=q b^{i+L}$, $V=p b^i$ and
$P=q\lfloor b^{i+L}x\rfloor+p\lfloor b^i x\rfloor+m$.
Suppose both $p,q$ are nonzero and there are violations for
unbounded $L$ with $i\le CL$.
On $(U,V,P)$ use the independent real forms
$U,V,x(U+V)-P$ and coordinate forms at all primes dividing $b$.
Cancellation of the factors $b^{i+L}$ and $b^i$ in the product gives
$$
 \prod_{v,j}|L_{v,j}(U,V,P)|_v
 \le |x(U+V)-P|\; |p q|
 <3 b^{-(1-3\alpha)L}.
$$
Here the finite absolute values of $P$ are at most one.
The height in the integer theorem is at most
$O_x(b^{(C+1+\alpha)L})$. The product therefore decays as a
negative fixed power of height. A fixed proper rational
hyperplane contains infinitely many of these vectors.
But $|V/U|\le H/B\to0$, $|U|\ge B$ and $P/U\to x$.
Dividing its rational equation by $U$ forces the coefficients
of $U,P$ to be zero by irrationality of $x$; the remaining
coefficient of $V$ cannot vanish since $V\ne0$.
This is a contradiction.

If just one of $p,q$ is nonzero, use the two-coordinate
vector $(A,P)$ where $A$ is that coefficient times its actual
power of $b$. The real forms are $A,xA-P$; the same cancellation
gives product $<2H^2/B$, again exponentially small.
At bounded heights the residual cannot tend to zero since
$xA-P\ne0$; at unbounded heights the fixed rational line from
the theorem contradicts $P/A\to x$. Thus these cases are also
excluded. This proves the first assertion.

**Cover length.** For any $\delta>0$, every allowable piece
starting at sufficiently large $i$ has $2L<\delta(i+1)$:
otherwise $i\le2L/\delta$ and $L$ is large, contradicting
the first assertion. Pieces at the finitely many earlier
starts have uniformly bounded lengths by the same assertion.
A singleton has the same relative length bound at large $i$.
The harmonic mass $\sum_{j\in I}(1+j)^{-1}$ of a late piece
$I$ is then at most $\delta$. Ignore a fixed prefix large
enough to exclude every early piece. Covering the remaining
prefix up to $N$ requires at least
$(\log N-O(1))/\delta$ pieces, including for overlapping covers.
Let $\delta\downarrow0$. For a proportional window the same
estimate has numerator tending to $\log(1+\lambda)>0$;
again the number of pieces diverges. No effective onset or
power improvement in $\log N$ at the square endpoint follows.

**Sharp coefficient scale.** Put $H_0=\lceil B^{1/3}\rceil$.
The $(H_0+1)^2$ vectors $(a,d)\in\{0,\ldots,H_0\}^2$
give residues $aW_1+dW_2\bmod B$.
Partition $[0,B)$ into at most $H_0^2$ intervals of length
at most $H_0$ (since $B\le H_0^3$).
Two distinct vectors land in one interval. Subtract them
to get (B) with $|p|,|q|\le H_0$ and $|c|<H_0$.
This proves the claimed endpoint and larger-exponent
obstructions to any cover-cost conclusion there.

**Checks and separator.** Exact rational arithmetic on bases
2, 3 and 10 (lengths 1 through 8, starts 0 through 7, five
numerators and four denominators, coefficient bound
$\min(5,\lfloor B^{1/5}\rfloor)$) checked 73,600
two-coefficient residual identities, including 4,612 accepted
small residues with their product bound, plus 20,480
one-coefficient identities, 1,635 with accepted residues.
The pigeonhole construction was checked on all 21,916 block
pairs for $B=2,3,4,8,9,10,16,27,64,81,100$.
These are finite algebra checks, not tests of the asymptotic
onset. The proof uses only the integer subspace property
with coefficient $x$ and irrationality, so the existing
[three-pair field control](20261227-sparse-subspace.md)
satisfying $P(x)$ has the same cover bounds (without being
claimed to be a curve period). Thus even the endpoint and
its sharp cofactor generalization do not force a fourth
recurrent pair. Further cover-cost variants need an actual
digit-label restriction not shared by that control.
No local Lean formalization or new decimal recurrence is claimed.

## A different obstruction for quadratic growth

**Label** — `proof sketch`. The assertions about $\pi$ are conditional on
the [algebraic-nome corollary of Goel](https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel/blob/d6591488d029b86265fe9037ffc07b39081257b1/paper/nesterenko_five_number_conjecture_v3.tex#L897-L907)
in the scope of [modular digits](20261227-modular-digits.md). We use the
statement and do not verify its chain of inputs. Fix an integer base $b\ge2$.
Consider an arbitrary prefix followed by the rows
$$
       U_0 V_1^n U_1 V_2^n U_2\cdots V_s^n U_s,\qquad n=0,1,\ldots,
       \qquad A=\sum_j |V_j|>0,\quad C=\sum_j |U_j|.
$$
The words are fixed and each $V_j$ is nonempty. The following are
impossible for the fractional digits of $\pi$, even with finite changes.

* **Every** such tiling with $A=1$ or $2$.
* Any $U_0 V^n U_1 W^n U_2$ with $|V|=|W|$ dividing $C$.
* On a constant background, one fixed exceptional digit with successive
  positions differing by $An+C$ whenever $A\mid 2C$. More generally one
  fixed finite decoration at each such position is impossible.

These are special cases of a finite test for arbitrary $A$ below.
It also bounds the number of positive integer powers $\pi^j$ with such a tiling at
the **same** $A$ by $\lfloor(A-1)/2\rfloor$. This leaves open
whether $\pi$ has any degree-two morphic expansion.

### Which substitutions this covers

Every morphic word with a substitution of polynomial growth degree
two has this form. Use the normalization in
[morphic powers](20261228-morphic-powers.md), writing the output as
$\rho(a)\prod_{n\ge0}\rho\sigma^n(u)$ where $\sigma(a)=au$.
Every reachable cyclic component is a singleton with a single
self-loop, and lengths are eventually polynomials. Since the row
length is the first difference of a quadratic, every letter reachable
from $u$ has growth degree at most one. For a bounded letter the
output stabilizes by prefix stabilization. For a self-loop letter
$c$ growing linearly, write $\sigma(c)=lcr$. The output lengths
of the iterates of $l,r$ are bounded since their sum is the first
difference of the length for $c$. After a fixed level the output
is therefore $V^n U W^n$ on reindexing, allowing empty powers.
Transient letters reduce to these cases by substitution to bounded
depth. A common reindexing only adds fixed copies to the $U_j$.

### Computing the test

Write $D_W(z)=\sum_{i=0}^{|W|-1}W_i z^i$. For a single row expand
its polynomial as $\sum_{j=0}^A R_j(z) z^{jn}$ by concatenation
and $D_{V^n}(z)=D_V(z)(1-z^{n|V|})/(1-z^{|V|})$. Only the cumulative
lengths $j=0,|V_1|,\ldots,A$ can contribute. Put
$$
 \gamma=A/2,\qquad t_j=(C+j)/A-1/2,\qquad
 B_u(z)=\sum_{\{t_j\}=u} R_j(z) z^{-\gamma t_j^2}\quad(0\le u<1),
$$
where braces denote fractional part, and indices $u$ are taken modulo one.
At $z=1/b$ use positive real roots. A necessary condition for $\pi$ is
$$
          B_u(1/b)\ne B_{-u}(1/b)\quad\text{for some }u.        \tag{1}
$$
Indeed after removing the prefix the digit series is, up to a finite
sum of rational functions in fractional powers of $z$,
$$
 \sum_j R_j(z)\sum_{n\ge0} z^{A n(n-1)/2+(C+j)n}
   \equiv \sum_u B_u(z)H_u(z),\qquad
 H_u(z)=\sum_{n\ge0} z^{\gamma(n+u)^2}.
$$
The correction comes from shifting the index by $\lfloor t_j\rfloor$.
Each $H_u+H_{-u}$ is a bilateral theta series, up to a constant at
$u=0$. Such series are algebraic over
$K=\mathbb C(z,E_2(z^2),E_4(z^2),E_6(z^2))$ and their values at
$1/b$ are algebraic over
$K_b=\overline{\mathbb Q}(E_2(b^{-2}),E_4(b^{-2}),E_6(b^{-2}))$.
For clarity, split $n$ into classes modulo $2$ so that the quadratic
leading coefficient in each class is $2A$. Apply the
[monic orbit polynomial](20261227-modular-digits.md#why-quadratic-position-sums-are-included)
to the theta series with rational characteristic in each class.
Monicity permits specialization. All finite corrections here have
algebraic values at $1/b$. If (1) fails the represented number is
algebraic over $K_b$, contrary to the cited input.

More generally these values for a fixed $A$ lie modulo the algebraic
closure of $K_b$ in the span over that closure of at most
$\lfloor(A-1)/2\rfloor$ half-theta values. This counts the two-element
reflection orbits of the grid $-1/2+\frac1A\mathbb Z\bmod1$.
Prefix factors are rational at $1/b$. The bound for positive integer
powers of $\pi$ follows from their linear independence modulo that closure.
The same count holds jointly for the nonconstant monomials in $\pi,\log b$.
In particular $\pi$ and $\log b$ cannot both have row tilings with
the same $A\le4$.

In the first two displayed tilings all contributing $u$ are fixed by
reflection. For the last example sum the polynomial for the decoration
times the series at the starting positions. Its sole shift is fixed
by the divisibility hypothesis. In contrast, single markers with
gaps $3n+1$ satisfy (1) and give exactly three recurrent pairs.

Evaluation can improve on formal symmetry. In decimal take rows
$$
                     00\,0^n\,09\,1^n\,20\,2^n .
$$
Here $A=3,C=6$. Only $j=1,2$ give nonfixed shifts. The difference
$R_1-z^{-2}R_2$ is $z^2(10z-1)$, and
$\gamma(t_2^2-t_1^2)=2$. Thus (1) fails despite the unequal functions.

### Exact limit of the formal test

The digit generating series of a row tiling is algebraic over $K$
**if and only if** $B_u(z)=B_{-u}(z)$ identically for every $u$.
This statement uses no arithmetic independence conjecture.
Here is the necessity argument, which distinguishes the preceding
decimal example from the formal theta cases.

Put $z=e^{-t}$, $t\downarrow0$. An algebraic function over $K$ with
a full Puiseux asymptotic expansion there must have a **convergent**
formal expansion. Indeed clear denominators in a polynomial relation.
By [Eisenstein inversion](20261227-modular-digits.md#a-product-identity-without-an-affine-relation)
its coefficients, times a fixed power of $t$, are analytic in
$(t,e^{-2\pi^2/t})$ near $(0,0)$. Take the first power of the second
variable with a nonzero polynomial coefficient. The formal expansion
is a root of that polynomial with analytic coefficients in $t$, since
all later powers are flat. To see convergence, pass to a common root
variable $v=t^{1/d}$ and remove any pole. Take an equation of least
degree, with derivative in the unknown of finite order $a$ on the
formal root. Truncate the root before order $m>a$, write the rest as
$v^m Y$ and divide the equation by $v^{m+a}$. The resulting analytic
equation has a simple root at $v=0$, so the implicit function theorem
gives convergence.

Multiply the half-theta combination by a common denominator to make
the coefficients $C_u(t)$ analytic at zero. The finite corrections
have convergent Laurent expansions. By
[Euler–Maclaurin](https://dlmf.nist.gov/2.10.E1),
$$
 H_u(e^{-t})\sim\frac{\sqrt\pi}{2\sqrt{\gamma t}}
   -\sum_{m\ge0}\frac{\mathcal B_{2m+1}(u)(-\gamma)^m}{(2m+1)m!}t^m
$$
with Bernoulli polynomials $\mathcal B_j$. Indeed apply the formula
to $e^{-\gamma t(x+u)^2}$ and expand at the lower end, using the
binomial formula for $\mathcal B_j(u)$. The integrated derivative
of order $2M$ in absolute value is $O_M(t^{M-1/2})$ by scaling.
For $m\ge1$ the [sine expansion](https://dlmf.nist.gov/24.8.E2)
gives coefficient
$$
 a_m\sum_{\ell\ge1}\ell^{-2m-1}\sin(2\pi\ell u),
 \qquad a_m=\frac{2(2m)!\gamma^m}{m!(2\pi)^{2m+1}}.
$$
If symmetry fails, finite Fourier inversion gives a least $l\ge1$
with $V_l(t)=\sum_u C_u(t)\sin(2\pi l u)$ nonzero as a germ.
Write $a=\operatorname{ord}_0 V_l$. In the coefficient of $t^n$
of the combined integer-power part the leading contribution is
$$
            [t^a]V_l(t)\, a_{n-a} l^{-2(n-a)-1}.
$$
Indeed $|[t^j]V_\ell|\le C^{j+1}$ uniformly, and
$a_m/a_{m-1}=\gamma(m-1/2)/\pi^2$. For $j\le a$ the frequencies
$\ell>l$ cost an exponentially small relative error. For $j>a$
sum $\ell^{-2(n-j)-1}$ from $l$ upwards, bounded by
$O_l(l^{-2(n-j)-1})$ when $n-j\ge1$. The factorial ratio
$a_{n-a-r}/a_{n-a}\le(C'/(n-a))^r$ follows by bounding the
geometric mean of the largest $r$ integers through $n-a$ below by
$(n-a)/e$. Thus $j>a$ costs $O(1/n)$ relatively, apart from the
analytic $m=0$ term which is negligible. The displayed leading
contribution grows faster than every exponential. This contradicts
convergence and proves necessity. No converse at a single numerical
value is asserted.
