# Equalities and both strict signs at a sharp density of lags

**Label** — `proof sketch`, under Anderson's Theorem 4 as used in
the [common-multiplier](20261227-common-multiplier.md) and
[strict-comparisons](20261227-strict-comparisons.md) arguments.
Write $d_n$ for the fractional base-$b$ digits of $\pi$ starting
at zero. For $R\ge1$ put
$$
 X=\frac{N}{R+1},\qquad G(X)=\frac{(\log X)^{3/2}}{\log\log X},
 \qquad I=[\lceil\sqrt{N(R+1)}\rceil,N).
$$
Count comparisons at lag $r$ using all $n,n+r\in I$.

For sufficiently large $X$, let $F_j$ consist of lags $1\le r\le R$
with at least $cG(X)/b^4$ instances of $d_{n+r}-d_n=j$,
for a sufficiently small absolute $c>0$. Put $F=F_0$.
For every $b$-element subset of $\{0,\ldots,R\}$ at least one of
its positive differences belongs to $F$. Consequently for all
positive integers $q,H$ with $qH\le R$,
$$
 |F\cap\{q,2q,\ldots,Hq\}|\ \ge\ \left\lfloor\frac H{b-1}\right\rfloor .
 \tag{1}
$$
For $1\le H\le R$ at least
$$
 \left\lfloor\frac H{b-1}\right\rfloor
 -O\left(\frac{bH}{G(X)}\right)
 \tag{2}
$$
lags through $H$ have these equalities and also $\gg G(X)/b$
comparisons of **each** strict sign. All constants are absolute.
In particular for fixed $b,q$ at least one of $q,2q,\ldots,(b-1)q$
has all three signs $\gg_b G(N)$ times, with $R=(b-1)q$ and
sufficiently large $N$. The choice can vary with $N$. Pigeonholing
gives one fixed such lag and three fixed ordered pairs of the
indicated signs along an unbounded sequence of $N$. In decimal one
can take $q=1$ and a lag at most nine.

The [label count](20261227-equality-labels.md#the-full-label-count-at-the-packed-scale)
also gives at least $H-b+2$ distinct digit and lag combinations
$(a,qj)$ with $1\le j\le H$ and $\gg_b G(X)$ witnesses of $aa$.
Different combinations can share a lag. At the other extreme,
[scarcity of equality lags](#every-prescribed-ordered-pair-when-equalities-are-scarce)
would force every ordered pair of distinct digits at many lags.

## Proof

Take the packed intervals of starts with affine span through width
$R+1=N/X$. Each has length $24U>R$ by the construction. Discard
the at most one meeting $[N-R,N)$, leaving $B\ge cG(X)$ intervals
whose windows stay in $I$. Fix any $b$ distinct offsets from
$\{0,\ldots,R\}$. In each interval some start gives two equal
digits among those offsets. Otherwise every projected window is
a permutation of all $b$ digits, so their sum is identically
$b(b-1)/2$, contrary to affine span. The $B$ distinct starts give
one fixed offset pair with at least $B/\binom b2$ witnesses.
Translating by its smaller offset preserves distinctness. This proves
the difference property for $F$.

Write $f=|F\cap\{q,2q,\ldots,Hq\}|$. From $\{0,q,\ldots,Hq\}$
repeatedly select the least remaining offset $a$, deleting it and
all remaining offsets in $a+F$. Each step deletes at most $f+1$
offsets. The selected offsets have no positive difference in $F$,
so there are at most $b-1$ steps. Thus $H+1\le(b-1)(f+1)$, giving
(1). The strict-comparisons result at range $R+1$ and cutoff $H$
gives (2) by deleting its exceptions. For fixed $q$ and $H=b-1$
in (1), use the same result with cutoff $(b-1)q$ to see that
eventually there are no exceptions through that cutoff.

## Every prescribed ordered pair when equalities are scarce

Fix $b\ge3$. If
$$
 |F|<\left\lfloor\frac R{b-2}\right\rfloor ,
$$
then **every ordered pair of distinct digits** $(\alpha,\beta)$
occurs $\gg_b G(X)$ times at each of $\gg_b R$ different lags
through $3R$ inside $I$. The sets of lags can depend on the pair.

The greedy proof produces $b-1$ offsets $A\subseteq[0,R]$ avoiding
$F$ in their differences. Except at most
$\binom{b-1}2 cG(X)/b^4$ starts whose whole shape lies in $I$,
the digits on $n+A$ are distinct. At such starts
$$
 M_n=\sum_{a\in A}d_{n+a}
$$
determines the single missing digit by subtraction from $b(b-1)/2$.
Order the possible sums injectively, placing the sum for missing
$\alpha$ first and that for missing $\beta$ last.

Apply the strict-comparisons proof to this ordered stream, with
range $2R$ and parameter $Y=N/(2R)$. Its comparison interval
starts inside $I$. Trim the final $R$ positions to keep all shapes
inside $I$, discarding at most one final unmarked dyadic band.
This keeps $\asymp\log Y$ bands with the same lower size bound.
The only arithmetic requirement there is period exclusion through
$2R$ on blocks of $8U$ starts in those bands. A period $g$ on
such a block starting at $i$ gives
$$
 \left\|(b^g-1)\left(\sum_{a\in A} b^a\right)b^i\pi\right\|
 \le (b-1)b^{-(8U-g)}\le b^{-6U}
$$
by summing the matching digits. The positive multiplier is below
$b^{3R+1}\le b^K$ since $K\ge16R$. This contradicts the unmarked
condition.

The ordered alphabet has size at most $(b-1)^2+1$. Thus all but
$O(b^2R/G(X))$ shifts $R<q\le2R$ have $\gg G(X)/b^2$ strict
descents of $M$ in this order. A sufficiently small $c$ leaves
at least half after deleting all comparisons involving an exceptional
shape. At each remaining descent the first shape contains $\alpha$
and the second contains $\beta$. Their separation is $q+a'-a$ for
some $a,a'\in A$. Pigeonhole these two offsets for each $q$.
A resulting lag can come from at most $|A|^2$ shifts. This gives
the claim.

For fixed $R$ one such lag per pair can be taken through $R+1$.
Group consecutive packed intervals in fours. Use the span from the
first start through $v+R$, with $v$ the last start of the third
interval. These spans are disjoint, since the fourth is longer than
$R$. Discard spans containing an exceptional shape. In each remaining
group, every digit occurs among the shapes of the first interval,
and likewise of the third, since omitting one would fix $M_n$.
Begin with an $\alpha$ among the first interval's shapes, hence
before the third interval. Suppose $\beta$ never follows $\alpha$
within $R+1$ positions inside the span. While the current $\alpha$
is before $v$, the shape beginning just after it omits $\beta$,
so contains another $\alpha$. These steps leave no $\beta$ up to
the first such $\alpha$ at or beyond $v$, hence none through $v+R$.
This contradicts the third interval. Counting the surviving groups
gives $\gg_b G(X)$ witnesses in total, so one lag gets
$\gg_{b,R}G(X)$.

## Prescribed magnitudes and reflected digits

For each $1\le u\le b-1$ we have
$$
 |F|+\max\{|F_u|,|F_{-u}|\}
 \ \ge\ \left\lfloor\frac{2R+1}{b+u-1}\right\rfloor .
 \tag{3}
$$
Thus if $|F|=R/(b-1)+o(R)$ for fixed $b$, every prescribed magnitude
$u\le b-2$ appears at positive density of lags with the stated
multiplicity in at least one orientation.

Use the $2(R+1)$ expressions $d_{n+i}+t$ with $0\le i\le R$ and
$t=0,u$. Repeatedly select one at the least remaining offset,
deleting it and later expressions at offsets $i+r$ whose tag $s$
satisfies $r\in F_{t-s}$. Each step costs at most one plus the
left side of (3). At most $b+u-1$ selections are possible. Indeed
$b+u$ selections would have to collide in each packed interval,
since otherwise they permute $0,\ldots,b+u-1$ and their sum gives
a forbidden affine constraint. Different tags at the same offset
never collide. Pigeonholing a pair gives at least $B/\binom{b+u}2$
collisions, contradicting selection. This proves (3).

For even $b$ let $T$ count lags reaching the same threshold for
$d_n+d_{n+r}=b-1$. Then
$$
 |F|+T\ \ge\ \left\lfloor\frac{2R}{b-1}\right\rfloor .
$$
Use both $d_{n+i}$ and $b-1-d_{n+i}$ at each offset except zero,
where only $d_n$ is used. Each selection costs at most $1+|F|+T$
by testing equality for like signs and complementarity for opposite
signs. The two expressions at one offset cannot coincide. Among
the first $b$ selections a permutation sum would have coefficient
one at offset zero, again contradicting affine span.

## Both orientations near the minimum

For fixed $b\ge4$ let $m=b-1$, $\eta=1/(200b^2)$ and
$\xi=\eta^2/100$. Suppose $R,X$ are sufficiently large. Write $L_j$
for the lags through $R$ with at least $\xi N$ instances of signed
difference $j$ in $I$. Then
$$
 |L_0|\le(1/m+\eta)R
 \quad\Longrightarrow\quad
 |L_j|>\eta R\quad(1\le |j|\le b-2).
$$
This finite-word implication applies in particular if $|F|$ is near
its minimum, since $L_0\subseteq F$. Thus the alternative gives
linear multiplicities separately for every indicated signed value.

Fix $1\le u\le b-2$ and suppose $|L_u|\le\eta R$. Call a pair
exceptional if its lag through $R$ lies outside $L_j$ while its
jump is $j$, for $j=0,u$. There are at most $2\xi NR$ such pairs.
Among $\ge N/(8R)$ disjoint blocks of $4R$ positions in $I$, one
has at most $\eta^2R^2$ internal exceptional pairs. Mark the at
most $2\eta R$ positions incident to more than $\eta R$ of them.
In each length-$R$ window there, every digit occurs at most
$(1/m+5\eta)R$ times. Indeed, take its first unmarked occurrence,
count later ones by their distances in $L_0$ or by exceptional
pairs, and allow for earlier marked positions and the occurrence itself.

For the following argument refer to positions by their digit labels
$y,z$, distinguishing different chosen copies of $y$ when needed.
Choose an unmarked digit $y\ge u$ in the final $R$ positions.
This is possible since at most $b-2$ digits are below $u$.
Before any unmarked $y$ with room for $R$ predecessors, those
predecessors include at most $2\eta R$ instances of $x=y-u$.
Hence every other digit occurs at least
$(1/m-(5(b-2)+2)\eta)R>R/(2m)$ times by the window bound.
In particular choose an unmarked $z\ge u$ different from $x,y$
in this preceding window. Such a digit exists because there are
at least three choices for $z\ge u$ unless $u=b-2$, when $x<u$.

Starting from the chosen $y$, step backwards to unmarked copies of
$y$ at distances between $R/(3m)$ and $R$ until passing $z$.
The lower count for $y$ permits every step. The preceding windows
of these at most $3m+1$ copies cover the $R$ positions preceding
$z$ and stay inside the block. Thus that window has at most
$2\eta(3m+1)R<R/(2m)$ copies of $x$. Applying the same lower count
at $z$ contradicts this, since $z-u\ne x$. Reflect the entire digit
stream for the negative signs.

## Sharpness of the density

**Label** — `proof sketch`. In base $b$ set $m=b-1$. At indices
$n\not\equiv0\bmod m$ use the digit $n\bmod m$. At multiples of
$m$ use independent fair choices of $0$ and $m$. Equal digits
require equal indices modulo $m$, so at most $\lfloor H/m\rfloor$
lags through $H$ admit even one equality. At lags not divisible by
$m$ the signed difference $d_{n+r}-d_n$ has at most the two values
$s,s-m$ for $s=r\bmod m$. At multiples of $m$ the only possible
signed differences are $0,\pm m$.

The law is Ahlfors regular of dimension $\log 2/(m\log b)$ by the
two equiprobable blocks of fixed length $m$. Almost surely it passes
the all-base exceptional-exponent bound by the
[regular-measure control](20261227-common-multiplier.md#an-all-base-control-with-no-exceptional-exponents).
Thus the leading density in (2) for fixed $b$ and the cutoff $b-1$
for the first lag cannot improve from this input. The argument
does not choose a decimal digit, give an equality at lag one, or
force a fourth recurrent adjacent pair.
