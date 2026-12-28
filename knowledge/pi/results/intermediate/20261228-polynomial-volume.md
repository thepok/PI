# Quadratic images of sparse polynomial positions

**Label** — `proof sketch`. Fix an integer base $b\ge2$.
Let $f\in\mathbb Q[T]$ have degree $d\ge3$ and positive leading
coefficient $a$. Take
$$
     x=u+\sum_{m\ge m_0} c_m b^{-\lfloor f(m)\rfloor},
     \qquad u\in\mathbb Q,
$$
where the exponents are positive and strictly increasing, with $m_0\ge1$. The $c_m$
may be chosen arbitrarily from a fixed finite set of signed rationals,
provided their nonzero indices have positive algebraic natural density
$\theta$. This includes bounded shifts and fixed-length decorations of
the positions, by incorporating powers of $b$ into the weights.

Let $\widetilde x$ differ from $x$ in $o(N^{1/d})$ fractional digits
through $N$. For every $F\in\mathbb Q[T]$ of degree exactly two the
digits of $F(\widetilde x)$ differ from **every fixed morphic word**
of arbitrary growth in at least
$$
                         \gg N^{2/d}
$$
of the first $N$ places for all large $N$. The same lower bound holds
for edit distance on the **output**, even allowing insertions and
deletions and a comparison prefix of arbitrary length. The input
changes above are substitutions.

One may add a series
$\sum_{n\ge0}e_n b^{-n}$ to the output, with $e_n$ in a fixed lattice
$U^{-1}\mathbb Z$ for a positive integer $U$ and $\sum_{n\le N}|e_n|=o(N^{2/d})$.

For every $d\ge3$ we also allow finitely many distinct polynomials
of the same degree and **equal** positive leading coefficient,
after merging as below. At $d\ge5$ we allow arbitrary positive
rational leading coefficients. In particular the conclusion holds
for every irrational morphic template of polynomial growth degree
$d\ge3$ with $O(N^{1/d})$ disagreements at some fixed lag in
the first $N$ digits.

Thus if $\pi$ is within the stated edit bound of one of these
templates, $\pi^2$ stays at distance $\gg N^{2/d}$ from every
fixed morphic word in that base. This is a joint restriction.
It does not exclude the templates for $\pi$ alone.

In particular, under the arithmetic input excluding
[exponential growth for $\pi$](20261228-morphic-powers.md#exponential-growth-and-the-digits-of-pi),
if $\pi$ has a morphic expansion with $k^{1+o(1)}$ recurrent
words of length $k$, then **its square cannot be morphic in that
base**. Indeed degree one is eventually periodic. At degree two
use [quadratic words](20261228-quadratic-words.md). At higher
degrees the [recurrent language dichotomy](20261228-sparse-progressions.md#a-dichotomy-for-the-recurrent-language)
gives the required fixed lag. The morphic hypothesis and the
restriction on recurrent complexity are both unproved for $\pi$.

## A transcendental count

For a finite family $f_j$ with leading coefficients $a_j$ require
that no two distinct members satisfy
$f_i(T)=f_j(rT+s)+t$ with rational $r,s,t$ and $r>0$.
When the leading coefficients are equal, one may instead exclude
only translations with $r=1$ and **integral** $s$.
In this latter convention simply reindex subsequences related by
such a translation. For the other convention put equivalent
members on a common grid by writing them as $g(r_i T+s_i)+t_i$
and taking $D$ clearing the $r_i,s_i$. Use the single polynomial
$g(T/D)$ at indices $D(r_i m+s_i)$.
In either case absorb bounded differences of floors in the weights
and combine weights at each index. Initial changes are rational.
Require the resulting nonzero index densities $\theta_j$ to exist
and be algebraic, with at least one positive. Eventually periodic
weights stay eventually periodic since rational polynomials have
periodic fractional parts.

Call each active index $(j,m)$ a marker of exponent
$n_{jm}=\lfloor f_j(m)\rfloor$ and weight $c_{jm}\ne0$.
With $r=1/d$ the number of markers through $N$ is
$\sim A N^r$ where $A=\sum_j\theta_j a_j^{-r}$. Hence the number of
unordered pairs of distinct markers with exponent sum at most $N$ is
$$
       \sim C N^{2r},\qquad C=\frac{A^2}{4d}\,
                       \mathrm B(1/d,1/d).                    \tag{1}
$$
Indeed the empirical measure at exponents divided by $N$, with
mass $N^{-r}$ per marker up to $N$, tends to $Ar t^{r-1}dt$ on
$[0,1]$ by its distribution function. Integrate the product over
$s+t\le1$, a continuity set, divide by two, and omit $O(N^r)$
diagonals. The integral of $(st)^{r-1}$ there is
$\mathrm B(r,r)/(2r)$. The constant $C$ is transcendental by
[Schneider's theorem](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/IMC34.pdf#page=31)
since $r,r,2r$ are rational nonintegers.

For every fixed integer $L$, only $o(N^{2r})$ of these pairs have
sum within $L$ of that of any **different** unordered pair. For a
single polynomial this follows on clearing denominators from
[Browning, (1.3) and Theorem 1.3](https://arxiv.org/pdf/1306.6767#page=4)
with its [2024 correction](https://doi.org/10.1093/imrn/rnae066)
for equal sums and [McGrath, Theorem 1.1](https://arxiv.org/pdf/2207.03595#page=2)
for nonzero shifts. Indeed all four indices are $O(N^r)$ and
differences of floors introduce only finitely many integer shifts
after clearing denominators. For several polynomials of degree three or four, apply
[the mixed collision estimate](20261228-polynomial-collisions.md)
to the finitely many label choices and shifts. The only possible
removed pairings match identical labels at the same indices,
since distinct translated copies were merged. For degree at least
five the proof is below. The same observations cover diagonal
indices if they are included in checking isolation.

## A finite test that counts one per isolated pair

Let $y$ denote the perturbed output. Clear every individual
denominator by a fixed positive integer $B$. Each unordered pair
of distinct markers contributes one term $c b^{-n}$ to $By$,
where $n$ is its exponent sum and $c$ is twice the product of its
weights times $B[T^2]F$. Thus $c$ is a nonzero integer of bounded
absolute value, say at most $M$. The remaining terms have cumulative
absolute coefficient sum $o(N^{2r})$ through $N$. This includes
diagonals and linear terms costing $O(N^r)$ and all terms involving
$\widetilde x-x$, since its signed digit differences cost $o(N^r)$.
For a product multiply these cumulative bounds, using nonnegative
exponents.

Choose large fixed $L,K$ with
$$
   M b^{-L}/(b-1)<1/(10b),\qquad B b^{-K}<1/(10b),
   \qquad M<b^L .
$$
Move every pair within $3L$ of another pair into the remaining
coefficients $E_n$. Still $\sum_{n\le N}|E_n|=o(N^{2r})$.
The retained exponents are separated by more than $3L$.
At all but $o(N^{2r})$ shifts $0\le i<N$,
$$
             \sum_{n>i}|E_n| b^{i-n}<1/(10b).
$$
Indeed summing over $i$ costs at most $(b-1)^{-1}$ times the
cumulative bound through $2N$, plus an exponentially small tail.

Write $z_i$ for the fractional value of the next $K$ digits of $y$
after shifting $i$ places, and put $W_i=1$ if $\|Bz_i\|>1/(2b)$,
zero otherwise, with distance to the nearest integer. At a shift
outside the exceptional set, $Bz_i$ modulo one is within $3/(10b)$
of the contribution from the unique retained term in $(i,i+L]$,
or zero if absent. Earlier terms are integers and later retained
terms cost at most $M b^{-L}/(b-1)$.

Thus a retained term $c b^{-n}$ can give ones only in $[n-L,n-1]$.
In this interval the last one is forced at
$i=n-1-\max\{v\ge0:b^v\mid c\}$, since its contribution there has
distance at least $1/b$ and at later shifts is integral.
Consequently the finite test
$$
                   W_i=1,\qquad W_{i+1}=\cdots=W_{i+L}=0
$$
counts exactly one per retained term, up to $o(N^{2r})$ errors.
Indeed one may first correct the exceptional bits to those for the
single local contribution. Each correction affects at most $L+1$
tests, and the endpoints cost $O(1)$. The count of successful tests
fully inside the prefix is therefore asymptotic to (1).

Every fixed lag $t\ge1$ has $\gg_t N^{2r}$ unequal digit pairs
of $y$ through $N$. Indeed choose $L\ge t$. Each successful test at $i$
requires $W_i\ne W_{i+t}$, hence one such disagreement in the
corresponding $K$ coordinates. Each disagreement pays for at most
$K$ starts.

For some fixed $t$ this order is exact. Choose $s\ge0,t\ge1$
with $B\mid b^s(b^t-1)$. As in the preceding tail estimate
$\sum_{i<N}\|B b^iy\|=O(N^{2r})$, now including all terms.
Outside $O(N^{2r})$ indices, $b^i y$ is within
$1/(2B b^{s+t+1})$ of a rational of denominator $B$. Its digits
at offsets $s,s+t$ then agree as in the
[quadratic lag argument](20261228-quadratic-words.md#lag-disagreements-and-morphic-comparisons).
Indeed the interval crosses no distinct boundary of the digit
grid and both expansions of a terminating point agree at these
two offsets. Thus $y$ is not normal.

In the special case $x=\sum_{m\ge m_0} b^{-\lfloor f(m)\rfloor}$
without edits, the number of **nonzero digits** of $x^2$ itself is
$\sim C N^{2r}$. All terms are nonnegative. Replace each retained
coefficient $2$ by its one nonzero digit, shifted one place left
in base two. At each shift the fractional contribution of retained
terms is the next digit divided by $b$ plus a nonnegative remainder
at most $(b-1)b^{-2}+O(b^{-3L})$, by separation. For large $L$
this leaves a fixed positive margin below the next digit boundary.
The discarded terms have nonnegative tails smaller than this margin
outside $o(N^{2r})$ shifts by the same summation. Comparison with
the all-zero word shows sharpness of the distance order.

## All morphic outputs

Normalize a fixed morphic comparison word as
$\rho(\sigma^\infty(a))$ as in
[morphic powers](20261228-morphic-powers.md), taking a further power
so each irreducible incidence block is primitive or zero.
Lengths $S_j$ and internal success counts $T_j$ on the prefixes
$\rho\sigma^j(a)$ are coordinates of iterates of fixed nonnegative
integer matrices on nonnegative integer vectors, after a fixed
initial stage. For counts, concatenate the images of the letters.
The extra counts crossing at least one boundary are eventually
constant for each parent letter by stabilization of bounded prefixes,
suffixes and truncated lengths. Append a constant coordinate.

Each coordinate is eventually zero or asymptotic to
$c j^k\lambda^j$ with positive algebraic $c,\lambda$ and integer
$k\ge0$. Indeed discard blocks not on a path from the initial
support to the coordinate. The largest remaining spectral radius
contributes to the growth by positivity and Perron–Frobenius
on that block, and primitivity leaves only that positive eigenvalue
on the outer circle. The asserted form follows by Jordan expansion,
with the nilpotent case immediate.

Thus $T_j/S_j^{2r}$ tends to zero, infinity, or a positive algebraic
number, never $C$. The two test counts differ by $\gg S_j^{2r}$.
One digit change affects boundedly many tests. The length ratios
$S_{j+1}/S_j$ are bounded, so monotonicity of the mismatch count
gives the distance bound at every large $N$.

For edit distance choose a prefix length $S_j\le N$ comparable to
$N$. On an alignment of total cost $D'$ with a comparison prefix
of any length, stop when the first $S_j$ letters on the input side
are consumed. At most $D'$ edits have been paid, and the length on
the other side differs from $S_j$ by at most $D'$. Thus the two
equal-length prefixes have edit distance at most $2D'$. A single
edit changes the internal count of a fixed window test by only
a bounded number. This gives the asserted lower bound.

## Several polynomials of the same degree, $d\ge5$

Here are details of the required estimate. Fix any four family
members $P_i$, allowing repeats. After clearing denominators count
$$
           P_1(x)+P_2(y)-P_3(z)-P_4(w)=h,\qquad 1\le x,y,z,w\le X,
$$
for fixed integer $h$. We claim $o(X^2)$ solutions except identical
unordered pairs of polynomial-index labels at $h=0$.

Slice at fixed $w$. The projective surface in the three remaining
variables is smooth at infinity by its diagonal leading form.
Affine singularities require three critical points and fix the
value of $P_4(w)$, so only $O(1)$ slices can be singular. Each such
slice costs $O(X^{3/2+\epsilon})$ by fixing $z$ and applying
Bombieri–Pila to the resulting smooth plane curves. Again all but
$O(1)$ values of $z$ are smooth by the critical point argument,
and a smooth projective plane curve is irreducible. Exceptional
curves cost $O(X)$ each.

On smooth slices use [Browning and Heath-Brown, Proposition 1
and the deduction of Theorem 3](https://arxiv.org/pdf/math/0502243#page=6)
with their cutoff $k=d-2$. There are $O_d(1)$ lines on a smooth
slice, and the count **off** the lines is bounded by
$$
 O_{d,\epsilon}\left(X^{1/2+\epsilon}
    +X^{2/\sqrt d+1/(d-1)-1/((d-2)\sqrt d)+\epsilon}\right)
                 =o(X)
$$
uniformly for sufficiently small $\epsilon>0$. For the plane curve
bound above see also [McGrath, Proposition 2.2](https://arxiv.org/pdf/2207.03595#page=6).
A line containing two lattice points has a primitive integer
direction. Directions of sup norm above $R$ cost $O_d(X+X^2/R)$
in total, including lines with at most one lattice point.

Fix one of the finitely many directions of norm at most $R$.
If all three components $v_i$ are nonzero, center the three
signed polynomials separately to kill their degree $d-1$ terms.
In the centered variables parameterize the line by
$v_i(t+t_i)$ with $t_3=0$. Let $A_i$ be the signed leading
coefficients times $v_i^d$. Comparing coefficients in degrees
$d,d-1,d-2$ gives
$$
   \sum A_i=0,\quad A_1t_1+A_2t_2=0,\quad
   A_1t_1^2+A_2t_2^2=\text{a fixed constant}.
$$
Since $A_1+A_2=-A_3\ne0$, there are at most two choices of these
offsets. Each fixes $P_4(w)$ and costs $O(X)$ points in total.

Otherwise exactly two components are nonzero. The two varying
coordinates are related by a rational affine map and their signed
polynomials sum identically to a constant. The intercept is fixed
by the degree $d-1$ coefficient. Negative slopes allow only boundedly
many positive integral pairs on each line. Positive slopes require
opposite signs and by the family hypothesis the same polynomial
(in the equal-leading case the slope is one, with integral intercept),
so the coordinates are equal by comparing the two highest terms.
The remaining two coordinates now satisfy a fixed plane equation
$P_i(z')-P_4(w)=h$. Off line components this has $o(X)$ points
by Bombieri–Pila on the absolutely irreducible components
(components not defined over $\mathbb Q$ meet their conjugates
in finitely many points). Lines with two lattice points again have
rational slopes, with negative slopes costing $O(1)$ and positive
slopes forcing identical labels and $h=0$. This accounts only for
the permitted permutations or $o(X^2)$ points. Let $R\to\infty$
after $X$ to finish.

## From sparse lag disagreements to polynomial positions

Suppose an irrational template has morphic growth degree $d\ge3$
and $O(N^{1/d})$ disagreements at some fixed lag $t$. In the above
normalization write $\sigma(a)=au$. Every cyclic component is a
singleton with one self-loop, since larger primitive blocks would
give exponential growth. The incidence matrix is triangular up to
ordering, with diagonal entries zero or one. Consequently lengths
and fixed-window counts are eventually polynomials with rational
coefficients. The rows $\rho\sigma^j(u)$ start at $S_j$, of degree
$d$, and their lengths have degree $d-1$. Internal disagreements
per row are eventually constant since their cumulative count through
$j$ rows is $O(j)$. The same boundedness holds on every letter
reachable from $u$, by embedding its iterates in rows.

Each of the finitely many eventual internal disagreements in a row
has a fixed digit pair and a polynomial position. To see this,
induct from lower components upwards. A transient letter concatenates
already treated descendants. A loop letter $c$ with $\sigma(c)=lcr$
has the same eventual count as the central child at the preceding
level. Thus no other child or boundary contributes, and every position
is obtained by adding the polynomial left length at each step.
The finitely many row-boundary tests stabilize by prefix and suffix
stabilization. Adding $S_j$ gives degree-$d$ positions, all with the
same leading term. Finally $(b^t-1)x$ is a rational constant plus
the signed digit differences at these positions, with a one-place
index adjustment for fractional digits. Merge equivalent grids using only integral translations
as above. Irrationality prevents all eventual weights from vanishing.
This proves the template assertion.

## Moving positions in degrees three and four

In the common-leading case $d=3,4$ the input digit comparison can
also allow a slowly growing number of insertions and deletions.
Use a single infinite alignment of the two fractional expansions
with $o(N^{1/d})$ substitutions and $o((\log N)^\kappa)$ insertions
and deletions through $N$, counted up to the point where both have
consumed at least $N$ digits. Here $\kappa>0$ is any common saving
exponent for the finite list of four-polynomial tests in the
[uniform collision bound](20261228-polynomial-collisions.md).
The output lower bound is unchanged.

Indeed choose $M_0$ clearing all constants and marker weights, so
$$
 M_0 x = a_0+\sum_{j\ge1} w_j b^{-j}
$$
with integral $a_0,w_j$ and bounded $w_j$. If the digits of $x$
are $d_j$ indexed from one, put
$$
 q_i=\sum_{j>i}(M_0d_j-w_j)b^{i-j}.
$$
These are bounded integers by the equality of values, and
$M_0d_i=w_i+b q_{i-1}-q_i$. Copy the carry $q_i$ to the new site
matched with $i$, including at substitutions. Use zero at inserted sites and keep $q_0$.
Defining the new coefficients by the same formula with the new
digits and carries represents $M_0\widetilde x$ up to an integer,
by telescoping. The new coefficients are the transported markers
plus bounded errors at substitutions, insertions and broken joins.
There are $o(N^{1/d})$ such errors through $N$, so their contributions
are covered by the same cumulative estimates.

Every surviving marker at a position through $N+3L$ comes from
the first $2N$ sites for large $N$. The maximum shift there is
$H_N=o((\log N)^\kappa)$. The marker asymptotic survives by the
bounds at $N\pm H_N$ and the deletion count. Distinct unordered
pairs within $3L$ of each other after transport give original
sums within $3L+4H_N$ of each other. After clearing denominators
this costs $O_L(1+H_N)$ shifts. At each shift only
$O(N^{2/d}(\log N)^{-\kappa})$ pairs can be involved by the
uniform estimate, since the identical pairings are excluded.
The total is $o(N^{2/d})$, as needed.

## Products in two different degrees

One related case has an elementary collision estimate. Take single
polynomials of degrees $2\le d<e$ with leading coefficients $a,c$ and
active densities $\theta,\phi$ as above. Write $x,z$ for their series,
allowing edits of $o(N^{1/d})$ and $o(N^{1/e})$ digits respectively.
For any rational polynomial $Axy+Bx+Cy+D$ with $A\ne0$ evaluated
at the two edited inputs, the distance bound becomes
$\gg N^{1/d+1/e}$. The finite test now counts pairs from the two
lists with leading constant
$$
          \theta\phi\,a^{-1/d} c^{-1/e}
                   \frac{\mathrm B(1/d,1/e)}{d+e},
$$
again transcendental, by the same integral without the factor $1/2$.

Indeed clear denominators and fix one of the bounded shifts.
For each of $O(N^{2/e})$ choices of the two indices from the
degree-$e$ polynomial we must solve $P(m)-P(m')=k$ with
$P\in\mathbb Z[T]$ of degree $d$ and $|k|\ll N$. For $k\ne0$
there are $O_\epsilon(N^\epsilon)$ solutions since $m-m'\mid k$
and each difference leaves a nonconstant polynomial equation.
For $k=0$ we have $m=m'$ by monotonicity on the selected range.
Apart from identical pairs, the distinct degree-$e$ indices then
give a fixed bounded difference, possible only finitely often by
growing gaps. This gives $o(N^{1/d+1/e})$ exceptional pairs as
required.

## Finite check on the cube positions

**Label** — `experiment`. Run
`python workflows/experiments/pi_cubic_positions.py` with Python
3.10 or later. For $x_b=\sum_{m\ge1} b^{-m^3}$ the script counts
the nonzero digits of $x_b^2$. Both boundary carries agree when
the uncomputed positive tail is replaced by either zero or its
integer upper bound. For example $1729=1^3+12^3=9^3+10^3$
gives coefficient four before carrying.

| $N$ | Distinct exponent sums | Nonzero in base 2 | Nonzero in base 10 |
|---:|---:|---:|---:|
| 10,000 | 202 | 202 | 202 |
| 100,000 | 938 | 938 | 938 |
| 1,000,000 | 4,354 | 4,355 | 4,354 |

The last two counts divided by $N^{2/3}$ are predicted to approach
$\mathrm B(1/3,1/3)/12=0.441659688\ldots$ by (1). The computed
values at the last row are $0.4355$ and $0.4354$. This checks the
carry calculation on these examples. It supplies no evidence that
$\pi$ has a polynomial description.
