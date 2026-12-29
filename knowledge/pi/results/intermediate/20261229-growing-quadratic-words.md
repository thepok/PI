# Growing word lengths in products of quadratic digit series

**Label — proof sketch.** Let $x,y$ be two irrationals with
morphic fractional digits of polynomial growth degree two in
the same base $b\ge2$. For rational $A,B,C,F$ with $A\ne0$, put
$$
                       w=Axy+Bx+Cy+F .
$$
For all large $N$, **every** word of length at most
$c(\log\log N)^2$ occurs at least
$$
                   N\exp(-(\log N)^{1/2})
$$
times between fractional positions $N/5$ and $2N/3$ of $w$,
for a sufficiently small fixed $c>0$. The two inputs may be
equal. Starting from irrational models, each may undergo $O(N^{1/2-\epsilon})$ digit substitutions at fixed positions
through $N$ for any fixed $0<\epsilon<1/2$. One may also add
to $w$ a series with the sparse error bounds below.

Thus if the digits of $\pi$ agree with an irrational
degree-two morphic model up to these errors, its square has this growing coverage. This includes
a marker at the pentagonal positions $(3j^2-j)/2$ on a constant
background, with successive gaps $3j+1$, up to a fixed shift or
finite edits. It also excludes **simultaneous** degree-two morphic
models of $\pi$ and $1/\pi$ that are both irrational before the
allowed substitutions, by
taking $w=\pi(1/\pi)$. The exclusion holds for any two fixed
nonconstant rational fractional linear images with distinct poles,
using their bilinear relation. There is no assumption here about
modular transcendence. The hypothesis on the digits of $\pi$
alone is open.

The earlier [quadratic words](20261228-quadratic-words.md)
and [multiple scales](20261228-multiple-scales.md) give stronger
counts for **fixed** words. Here we vary the coefficient of an
isolated norm using many small powers of split primes. The product
construction below prescribes a growing string of digits while
leaving the norm multiplier of size $N^{o(1)}$.

## The series and a nonzero starting shell

Use precisely the finite forms and periodic weights of
[multiple scales](20261228-multiple-scales.md). For fixed positive
integers $D$ and $m_0$ with $D\mid m_0$, take positive squarefree
$h,k$ and weights $c_{hk}(x,y)$ of period $m_0$ in both coordinates.
Here $x,y$ inside a weight are integer coordinates. Write
$$
 S(a)=\sum_{h,k}\sum_{\substack{x,y>0\\hx^2+ky^2=a}} c_{hk}(x,y),
 \qquad
 B_0 w=\sum_{l\ge0}(A_l+E_l)b^{-l},\quad
 A_l=B_0\sum_{Dl\le a<Dl+D} S(a).
$$
Take $B_0\ge1$ a fixed integer clearing the rational weights and
all other coefficients. The integers $E_l$ are $O((l+1)^u)$
and nonzero on $O(N^{1-\nu})$ sites through $N$ for some fixed
$u\ge0,\nu>0$. What follows works whenever there is a positive
integer $a_0$ with $S(a_0)\ne0$ and no axis point at that norm
on any of the forms. In particular it works for the nonzero
shells of [the sign test](20261228-multiple-scales.md#detecting-a-nonzero-norm).

Here is why every bilinear product above supplies such a shell.
Use the [quadratic row decomposition](20261228-quadratic-words.md#a-square-with-sparse-additional-coefficients).
Apart from rational constants the two inputs are
$$
 \sum_{j>0} c_j b^{-\lfloor j^2/d\rfloor},
 \qquad
 \sum_{l>0} f_l b^{-\lfloor l^2/e\rfloor}
$$
for nonzero periodic lists of rational weights. Terms involving
one digit error list have support $O(N^{1-\epsilon})$ or
smaller by multiplying the two support counts, and the terms
linear in a single list are sparse too. Use $D=de$ and the
form $ej^2+dl^2$, absorbing square factors in the coordinates
and imposing the matching divisibility in the weights as in
multiple scales. The weight for the joint floor is the product
$A c_j f_l$ times
$b^{\{j^2/d\}+\{l^2/e\}-\{j^2/d+l^2/e\}}$. The exponent is zero
or one. Extend the lists periodically to zero.

Give each axis half weight. Some positive norm $a$ then has a
nonzero total over the closed first quadrant. Indeed consider
the product of the two series with coefficients
$c_j b^{\{j^2/d\}}$ and $f_l b^{\{l^2/e\}}$ at exponents $ej^2$
and $dl^2$, now including half the constant term on each side.
At each positive exponent $a$ the coefficient gives that total
after multiplying by $A b^{-\{a/D\}}$. If either constant vanishes
take the leading term. Otherwise the least positive exponents
must coincide for cancellation there to be possible. If both are
$s$, neither list has a term at $2s$ since two is not a rational
square. Thus the product at $2s$ is nonzero.

Multiply $a$ by a single new split prime with both orientations
of a sufficiently small positive angle, preserving coordinates
modulo the weight period as detailed below. Every open-quadrant
point supplies two such points, every positive axis point supplies
one, and all other points supply none. No axis point remains since
the new prime divides the norm exactly once and is prime to all
$hk$. Hence this gives $a_0$ with twice the nonzero total.

## Choosing a whole string of digits in a product

For a large integer $M$ put $L=\log_b M$. If
$1\le h\le L^2/32$, every residue coprime to $b$ modulo $b^h$
is a product of at most $M$ positive integers at most $M$.

For $1\le a<h$, take
$$
 d=\lceil 2a/L\rceil,\qquad F=(d-1)!,\qquad
 F_b=\prod_{p\mid b}p^{v_p(F)} .
$$
Choose $d$ positive integers $t_i$ with product $b^a/F_b$,
dividing each prime exponent as evenly as possible. They satisfy
$$
                   b F_b\mid t_i,\qquad t_i\le b\sqrt M .
$$
For $d=1$ this is immediate. Otherwise $d\le4a/L$ gives
$2d^2\le a$. Since $v_p(F)\le d-1$,
$(a-d)v_p(b)\ge(d+1)v_p(F)$, proving divisibility even
after rounding down. The upper bound follows from $a/d\le L/2$
and the cost of rounding up.

Let $A_a,B_a$ be the products of the factors
$1+\sum_{i\in S}t_i$ over, respectively, even and odd subsets
of $[1,d]$. Every factor is a unit modulo $b$, at most
$1+db\sqrt M<M$. As a polynomial in the $t_i$, the difference
$A_a-B_a$ vanishes if any variable is zero. Its term of degree
$d$ is $-F\prod_i t_i$. Indeed in the formal logarithm of the
ratio all terms omitting a variable cancel, and the coefficient
of the full multilinear term is $(-1)^d(-1)^{d-1}d!/d$.
Exponentiating and multiplying by $B_a$ preserves that leading
term. Thus the remaining integral terms are all divisible upon
evaluation by $bF_b\prod_i t_i$. Consequently
$$
          A_a/B_a\equiv 1-(F/F_b)b^a\pmod{b^{a+1}},
$$
with $F/F_b$ coprime to $b$.

Start with $\prod_{1\le a<h}B_a^{b-1}$, which is one modulo
$b$, and multiply by the desired initial unit in $[1,b-1]$.
For $a=1,\ldots,h-1$ replace $j$ of the $b-1$ copies of $B_a$
by $A_a$. As $0\le j<b$ varies, the next digit runs through
all possibilities with earlier digits unchanged. This works
also for composite $b$. Since $d\le 1+L/16$, the total number
of factors is $O_b(1+h M^{1/16})<M$.

The [finite product checks](../../../../workflows/experiments/pi_quadratic_word_products.py)
exercise the construction on all units in several small cases
and on 288-digit targets in seven bases. Run the file with
Python 3.10 or later and assertions enabled. These examples test
only the finite lifting step.

## Setting the word for every possible residue

Take $M=\lfloor(\log N)^{1/5}\rfloor$, $L=\log_b M$,
$h_*=\lfloor L^2/32\rfloor$ and let the requested word have
length $1\le s\le h_* /(4 B_0)$. We need an interval where
adding any $j/B_0$ still gives the word at a specified offset
depending only on $j$.

Start with $[0,1]$. At stage $j=0,\ldots,B_0-1$, in the current
closed interval of length $b^{-t}$ keep a closed cell of the grid
of mesh $b^{-t-1}$ translated by $-j/B_0$. Such a cell fits
since $b\ge2$. Within it keep the closed subcell prescribing the
word after the first $k_j=t+1$ digits of the translated number
(the number plus $j/B_0$). This changes $t$ to $t+1+s$.
The interior works even for terminating points, since we use
fractional parts modulo one. Let $z_*$ be the final midpoint and
let $\rho=b^{-B_0(s+1)}/4$. Within $2\rho$ of $z_*$ all these
conditions hold, using strict distance.

Take a fixed integer $f\ge1$ with $|2fS(a_0)|>2$. There is an
integer $r\equiv1\bmod b$ between $1$ and $b^{h_*}$ such that
$2 f S(a_0) r/b^{h_*}$ is within $\rho$ of $z_*$ modulo one.
Indeed the steps have magnitude $O(b^{-h_*})=o(\rho)$ and the
total range exceeds one. Write $r\bmod b^{h_*}$ as a product by
the preceding construction. Include $f$ as an extra factor,
using the spare room in the factor count, and pad with ones to
get $m_1,\ldots,m_M\le M$. Then
$$
 \frac{2S(a_0)\prod_i m_i}{b^{h_*}}
       \equiv z_*+j'/B_0+\xi\pmod1,\qquad |\xi|<\rho
$$
for some integer $j'$, since $B_0 S(a_0)$ is integral.

## Small rotations with increasing exponents

Set $Z=\exp((\log M)^3)$. For each of $M$ distinct primes
$P_i\in(Z,2Z]$ we want all the rotations in
[simultaneous prime rotations](20261228-multiple-scales.md#rotating-several-forms-at-once)
to have arguments of magnitude at most $\delta/M^2$.
Here $\delta$ is fixed so rotations through $2\delta$ preserve
the open quadrants of all points on the starting shells at $a_0$.
Keep the fixed coordinate congruences modulo $m_0$ as there.
All these primes can also be taken $1\bmod D$.

For clarity, the shrinking angle condition is uniform by
[Kai, Theorem 1.2.1, equation (1.3)](https://arxiv.org/pdf/2209.11816#page=2).
Use the same compositum of degree $r_0$ as in simultaneous prime
rotations. In one complex embedding from each conjugate pair
take an open rectangle about a positive real of size
$Z^{1/r_0}$ with real width a small fixed fraction of this size,
and imaginary width a sufficiently small fixed multiple of this
size divided by $M^2$. Choose the real ranges so the absolute
norm lies in $(Z,2Z)$ throughout. Relative norms to each quadratic
field have argument bounded by the sum of the embedding angles
in absolute value. Apply the theorem to this convex open box
with fixed congruence $1\bmod 2m_0\mathcal O$. The volume is
$\gg Z/M^{r_0}$ and the error $O(Z\exp(-c_0\sqrt{\log Z}))$
is smaller than the main term. Generators of one ideal have
bounded multiplicity in this box by the unit argument at the
link. Removing prime ideals of higher residue degree costs
$O(\sqrt Z\log Z)$ in logarithmic weight. Thus there are more
than enough distinct rational primes. The same proof in fixed
boxes supplies $\gg X/\log X$ primes $q\in(X,2X]$ for all large
$X$ with the angles bounded by $\delta$. For the preliminary
rotation removing axis points, use fixed boxes with all angles
strictly positive as in the linked argument.

Put
$$
  H=a_0\prod_{i=1}^M P_i^{m_i-1},\qquad X=DN/(4H).
$$
Then $\log H\ll M^2(\log M)^3=o(\sqrt{\log N})$.
By the factorization in simultaneous prime rotations each norm
$Hq$ contributes exactly $2B_0 S(a_0)\prod_i m_i$ to the cleared
series at $l=\lfloor Hq/D\rfloor$. Indeed there are $m_i$
allocations of the exponent of $P_i$ between conjugate factors
and two choices for $q$. Every such point retains its quadrant
by the bound on total rotation. All coordinates keep their
residues. The indices $l$ are distinct since all the norms have
the same residue modulo $D$.

## Growing gaps around the selected norms

Fix positive integers $d,e,H_0$, put $\Delta=de$ and
$Q(m,n)=em^2+dn^2$, and write $r_Q$ for its representation
count on all integer pairs, including the axes. Allow
$$
 H=H_0\prod_{i\le M}P_i^{a_i},\qquad
 M\asymp(\log X)^{1/5},\qquad 0\le a_i\le M
$$
with integer exponents and distinct primes satisfying
$\log P_i\asymp(\log M)^3$ uniformly. Then
$H=X^{o(1)}$, every $P_i$ exceeds any fixed power of $\log X$
for large $X$, and $\sum_{i\le M}1/P_i=o(1)$.
For $1\le Y\le C\log X$ we have
$$
 \sum_{0<|j|\le Y}\#\{X<q\le2X:q\text{ prime},\ r_Q(Hq+j)>0\}
                  \ll \frac{YX}{(\log X)^{3/2}}.              \tag{1}
$$
In particular for $Y=C(\log\log X)^2$, or any
$Y=o(\sqrt{\log X})$, this is $o(X/\log X)$.

Here is the joint upper sieve, following the
[quadratic location count](20261229-quadratic-locations.md#the-uniform-arithmetic-count).
Fix $j\ne0$ in range, take $R=X^{1/10}$ and use primes
$p\le R$ not dividing $2\Delta$. Forbid $q=0\bmod p$.
If $(-\Delta/p)=-1$ and $p\nmid Hj$, also forbid $p\mid Hq+j$,
$p^2\nmid Hq+j$. A represented integer divisible by such a prime
has both coordinates divisible by it. The extra $p-1$ classes
modulo $p^2$ are disjoint from the initial $p$ classes.
The forbidden proportion $g(p)$ is therefore $1/p$ or
$1-(1-1/p)^2$. Extend $g$ and $w(p)=g(p)/(1-g(p))$
multiplicatively on squarefree products of these primes.

For $F(j)=\prod_{p\mid j}(1-1/p)^{-1}$ we have
$$
 G:=\sum_{a\le R}w(a)\gg (\log X)^{3/2}/F(j).
$$
Indeed use the product of $1+w(p)$ through $z=R^\eta$ with
$\eta>0$ small and fixed. The first prime test contributes
$\gg\log z$ by comparison to the harmonic sum. Before excluding
$p\mid Hj$, the extra test contributes $\gg\sqrt{\log z}$.
To see this, the symbol is a nonprincipal real Dirichlet character
$\chi$ away from finitely many primes, by quadratic reciprocity.
For $s=1+1/\log z$ the Euler product gives $L(s,\chi)>0$,
and periodicity and summation by parts give $L(s,\chi)=O_\Delta(1)$.
Taking logarithms of $\zeta(s)/L(s,\chi)$, using
$\zeta(s)\ge 1/(s-1)$ and $\sum_{p>z}p^{-s}=O(1)$ by Chebyshev,
gives $\sum_{p\le z,\,\chi(p)=-1}1/p\ge\tfrac12\log\log z-O_\Delta(1)$.
The exclusions cost at most $O_{H_0}(F(j))$ as a factor.
The mean of $\log a$ in the expanded product is
$\sum_{p\le z}g(p)\log p=O(\log z)$ by Chebyshev, so at least
half the weight lies on $a\le R$ for small enough $\eta$.

Choose weights by
$$
 \sum_{a\le R,\ f\mid a}g(a)\lambda_a=\mu(f)w(f)/G
$$
on the same squarefree products, including one. Inversion gives
$\lambda_1=1$ and $|\lambda_a|\le w(a)/g(a)\le a$ since
$(1-1/p)^{-2}\le p$ for $p\ge3$. At each integer $q$ square
the sum of $\lambda_a$ for which $q$ lies in the forbidden classes
at every prime dividing $a$. This majorizes the indicator of surviving all tests.
The count of failures for all primes of $l=[a,a']$ is
$Xg(l)+O(l^2)$ by the Chinese remainder theorem. The total
error is $O(R^8)$ and the main term is
$$
 X\sum_{a,a'}\lambda_a\lambda_{a'}g([a,a'])
 = X\sum_f\frac1{w(f)}
        \left(\sum_{f\mid a}g(a)\lambda_a\right)^2=X/G,
$$
using $1/g((a,a'))=\sum_{f\mid(a,a')}1/w(f)$.
Finally $\sum_{1\le j\le Y}F(j)\ll Y$ by expanding
$F(j)=\sum_{f\mid j}\mu^2(f)/\varphi(f)$ and using the convergent
product $\prod_p(1+1/(p(p-1)))$. This proves (1).

## Carry tails with a growing multiplier

For $0<|j|\le C\log X$ one has uniformly
$$
     \sum_{X<q\le2X,\ q\ \mathrm{prime}}r_Q(Hq+j)
                            \ll X\log X.                      \tag{2}
$$
First $r_Q(n)\ll_\Delta\tau(n)$ for $n>0$. Map a solution to
$u^2+\Delta v^2=en$ by scaling its first coordinate by $e$.
After dividing both coordinates by their gcd $g$, the primitive
right side is $l=en/g^2$. The new $v$ is invertible modulo
$l$ when $l>1$, so $u/v$ gives a root of $z^2=-\Delta\bmod l$.
There are $O_\Delta(2^{\omega(l)})$ such roots. For odd primes
not dividing $\Delta$ each of at most two roots lifts uniquely.
At primes dividing $2\Delta$, strip the fixed valuation of $\Delta$
when the modulus exponent exceeds it. An odd valuation gives
no solution, and for even valuation the resulting unit equation
has at most four roots, with only a bounded lifting factor
depending on $\Delta$. At 2 the four-root bound follows from
$(x-y)(x+y)=0\bmod 2^k$ for two odd roots, since one factor
has valuation one. Smaller exponents cost a fixed constant.
For a fixed root the determinant of two solution vectors is
divisible by $l$ and bounded by $l/\sqrt \Delta$ in absolute value.
Thus the vectors after scaling the second coordinate by $\sqrt \Delta$
are parallel or perpendicular, giving at most four choices,
also valid for $l=1$. Sum over $g$ using
$\sum_{g^2\mid en}2^{\omega(en/g^2)}=\tau(en)\le\tau(e)\tau(n)$.

For the divisor bound sum over **all** integers $q$ in the interval.
In each divisor pair one entry $a$ is at most $Z=\sqrt{3HX}$.
The congruence $a\mid Hq+j$ requires $(a,H)\mid j$ and then
has at most $X(a,H)/a+1$ solutions. Here $(H,j)\mid H_0$
because all the new primes exceed $|j|$. Thus the total is
$O_{H_0}(X\log(2Z)+Z)=O_{H_0}(X\log X)$, giving (2).


For application to the series, take the finite union over the
forms and revert to $D$ for the floor denominator.
In particular, on any candidate set of $\gg X/\log X$ primes
in the interval the mean of $r_Q(Hq+j)$ is $O((\log X)^2)$.
For $l=\lfloor Hq/D\rfloor$, an index $l+i$, $i\ge2$,
uses at most $2D$ norms $Hq+j$ with $0<j\le D(i+2)$.
For bounded individual weights the mean of the absolute carry tail
$\sum_{i>R_0}|A_{l+i}|b^{-i}$ is therefore
$$
               O((\log X)^2 b^{-R_0})+O(X^{-8})
$$
for $2\le R_0\le 10\log_b X$. Use (2) through
$10\log_b X$ with sufficiently large fixed $C$, and
$|A_{l+i}|\ll\sqrt{HX+i+1}$ afterwards.
For $R_0\asymp(\log\log X)^2$ this mean is smaller than every
fixed negative power of $\log X$. Equation (1) with
$Y=D(R_0+3)$ simultaneously removes all other represented norms
at the nearby indices for all but $o(X/\log X)$ candidates.

## Reading the digits

Use $R_0=2h_*+10$ and the estimates with $H_0=a_0$.
Apart from $o(X/\log X)$ primes, the center has no competing
norm in its own or nearby cells, and the absolute future tail in
units at $l$ from the $A$ terms is at most one by the mean bound.
Discard also primes for which some $E_i\ne0$ has
$|i-l|\le (u+10)\log_b N$. This costs $O(N^{1-\nu}\log N)$
primes by distinctness, still $o(X/\log X)$. The later $E$
terms contribute $o(1)$ in the same units. All terms through
$l-h_*$ give an integer divided by $B_0$ after scaling $w$
by $b^{l-h_*}$. Consequently
$$
 b^{l-h_*}w\equiv z_*+j/B_0+\xi+O(b^{-h_*})\pmod1
$$
for some $0\le j<B_0$. Since $b^{-h_*}=o(\rho)$, the requested
word starts at offset $k_j$ after this shift. It is internal
to the stated range since $N/4-1\le l\le N/2$ and the total
offset is $O((\log\log N)^2)$. Each start arises at most $B_0$
times. The surviving count $\gg X/\log X$ gives the assertion
by the bound on $\log H$. All estimates are uniform in the word.
