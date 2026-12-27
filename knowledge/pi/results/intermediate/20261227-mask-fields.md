# Joint transcendence on a three-pair tail

**Label** — `proof sketch`. The individual transcendence results for
occurrence streams are compatible with exactly three recurrent
decimal pairs. Here is the full algebraic freedom left by such a
tail, including polynomial weights and the common scales in the
[weighted-stream argument](20261227-weighted-streams.md).

## What three pairs imply

For an irrational $x$ with at most three recurrent pairs the eventual
digits are $a,a+h$ with $h\ne0$, and $a+h$ never repeats immediately,
by the [pair classification](20261227-lag-two.md). Set
$u_i=\mathbf1_{d_i=a+h}$ for the fractional digits indexed from zero.
For each nonempty finite $R\subset\mathbb N$ with $\min R=0$ and no
consecutive elements, set
$$
 U_{R,j}=\sum_{n\ge0}(n+1)^j10^{-n-1}\prod_{i\in R}u_{n+i}.
$$
Let $\mathcal I_k$ be these sets with $\max R<k$. For $k\ge1$ and
$r\ge0$, write $X_{w,j}$ for the corresponding weighted occurrence
series of a length-$k$ word $w$. Over every field $E\subset\mathbb R$,
$$
 E(X_{w,j}: |w|=k,\ 0\le j\le r)
 = E(U_{R,j}: R\in\mathcal I_k,\ 0\le j\le r).
 \tag{1}
$$
In fact each side's generators lie in the other's rational linear
span together with 1. Summing masks with specified $a+h$ positions
gives each $U_{R,j}$. Conversely expand a word indicator as a product
of $u_i$ and $1-u_i$ on the tail. Adjacent selected positions give
only finitely many terms and the empty selection gives a rational
geometric moment. For a selected set $R+s$, change indices to $m=n+s$.
Expanding $(m+1-s)^j$ and dropping a finite prefix expresses the term
using $U_{R,l}$ with $l\le j$ and a rational correction. The same
finite-prefix convention covers all words involving other digits.

With $F_1=F_2=1$ the Fibonacci numbers, $|\mathcal I_k|=F_k$ by
splitting at the last allowed index. Hence the transcendence degree
in (1) is at most $(r+1)F_k$. At $k=2,r=0$ the field is exactly
$E(x)$ since $x\in hU_{\{0\},0}+\mathbb Q$. In order
$(a,a),(a,a+h),(a+h,a)$ the three values, modulo rational constants,
are respectively
$$
 -11\,x/h,\qquad 10\,x/h,\qquad x/h .
$$
If $x=\pi$ and $E$ is a comparison field over which $\pi$ is
transcendental, **every** polynomial relation on the pair values
is obtained by these affine substitutions with their actual rational
constants and the rational values of transient pairs. This follows
by substituting an indeterminate for $\pi$. The comparison theorem
is entirely consistent with each of the three being transcendental
over $E$. In particular the [squared jump](20261227-joint-jump.md)
has value $11h x$ modulo $\mathbb Q$.

## A sharp simultaneous control

Choose the decimal digits 0 and 1 using a time-homogeneous Markov chain
with transitions of positive probability exactly on $00,01,10$, starting
after a fictitious zero. Almost surely all three pairs recur. Indeed
each allowed pair can follow a zero, with a uniformly positive
conditional probability of seeing that zero and pair in each
successive three-digit block.

Fix a countable subfield $F$ of $\mathbb R$. With probability one
the entire family of $U_{R,j}$ is algebraically independent over
**each** $F(\theta_1,\ldots,\theta_m)$ for which the tuple has the
common rational approximations (2) of the weighted-stream note.
This quantifies simultaneously over all such finite tuples, each
with its own sequence of common scales. It does not combine unrelated
sequences into one field. In particular it works over the fixed
weighted comparison field there, by taking any finite collection
of the generators involved in a relation.

Consequently the upper bound $(r+1)F_k$ is attained over these comparison fields
simultaneously at all $k,r$ and the rational affine identities in (1) account for
every polynomial relation. The proof has three steps.

### 1. The set of jointly approximable tuples has Hausdorff dimension zero

Recall the approximation hypothesis. At common increasing integers
$n\to\infty$ there are $D$ rational weights of logarithmic height at
most $Cn$. For every fixed accuracy $A\in\mathbb N_+$ each coordinate
is approximated to $O_A(e^{-An})$ by a sum of the weights multiplied
by bounded sums of rational $S$-units of height $O_A(n)$ times rational
factors of height $o_A(n)$. The prime set, term counts and unit height
bounds can depend on $A$.

Fix $m,D,C$, rounding $C$ up. At each fixed $A$ fix integer bounds on
the error constant, the number of terms and unit heights divided by
$n$, and a finite $S$. There are countably many such choices. At
scale $n$ there are at most $\exp(2DCn+O_D(1))$ possible lists of
weights and only polynomially many unit lists since each prime
exponent is $O_A(n)$. If at most $J$ small factors are used in total,
we can bound their heights by $n/(2J+2)$ eventually, giving at most
$\exp(n+O_J(1))$ possible lists. The limsup of the resulting boxes
of diameter $O_A(e^{-An})$ has Hausdorff dimension at most
$(2DC+1)/A$ by summing diameter powers over all $n$. Countable
unions retain this bound at fixed $A$. The tuples work for every
$A$, so letting $A$ grow gives dimension zero. Now take the countable
union over $D,C$.

For any fixed finite vector of monomials, the possible normalized
nonzero coefficient lists over these fields also have Hausdorff
dimension zero. Each such list is given by finitely many rational
expressions over the countable $F$ in one tuple and division by a
nonzero coefficient of largest modulus. The maps are locally
Lipschitz off their poles, and countably many charts suffice.

### 2. No polynomial vanishes on a conditional support

Take a finite collection of shapes and include all orders $0,\ldots,r$
for each. Denote this finite vector by $V$. Let $d$ be the maximum
shape diameter. Condition the digit law on the first $d+1$ bits, an
allowed state. Every infinite allowed extension is in the support,
and the series are continuous. We show that the possible vectors in
each state satisfy no nonzero polynomial identity.

After a long zero gap, insert isolated clusters of ones at positions
$N+T$ with $T$ any selected shape, filling unused positions by zeros.
Keep different clusters and the fixed prefix at distance greater
than $d+1$. The change $v_{T,N}$ from inserting one cluster is
independent of the other insertions, since no defining product can
meet two clusters. Its coordinates are
$$
 (v_{T,N})_{R,j}
 =10^{-N-1}\sum_{h:\,h+R\subseteq T}10^{-h}(N+h+1)^j .
$$
These vectors span the whole coordinate space even when restricted
to arbitrarily late available positions. Indeed an annihilating
linear form must vanish first on the smallest selected shapes.
For $R=T$ the sum has just $h=0$. All other contributing shapes
are smaller. Induct on size and use independence of the polynomials
$(N+1)^j$ at infinitely many integers $N$.

Suppose a polynomial of degree $l\ge1$ vanished on the support.
Choose $l$ disjoint infinite sets of possible starts far enough
apart for all clusters, for instance by partitioning a progression
of step greater than $2d+2$. From each set take one cluster and
alternate the polynomial values over all $2^l$ choices of inserting
or omitting them. This mixed difference equals $l!$ times the symmetric
multilinear form of its degree-$l$ part on the $l$ change vectors.
It must vanish. Each set of vectors spans separately, so the top
part vanishes, a contradiction. Nonzero constants are immediate.

### 3. Uniform control of small polynomial values

Fix a degree bound $l$. Normalize polynomials in $V$ to maximum
coefficient modulus one. In every state the maximum absolute value
on its support is bounded below by a common $\delta>0$. This follows
from Step 2 by compactness of the normalized coefficient sphere and
finiteness of the states.

After reading $L$ further digits, the remaining shifted vector $V'$
has the conditional law of its new state by the Markov property.
The original vector is $G(V')$ for an invertible affine map
$$
 G(y)_{R,j}=a_{R,j}
  +10^{-L}\sum_{s=0}^j\binom js L^{j-s}y_{R,s}.
$$
The first $L$ summands are known from the original state and these
digits. The linear part is triangular with nonzero diagonal and
norm $O_r((L+1)^r10^{-L})$. The supports are bounded. Choose one
$L$ large enough that on every such cylinder each normalized
polynomial varies by less than $\delta/2$, using the common
derivative bound on a compact box. At least one cylinder therefore
has $|P|\ge\delta/2$, with conditional probability at least a
fixed $p>0$.

There are finitely many maps $G$ at this $L$. Composition by each
is invertible on polynomials of degree at most $l$, so
$\|P\circ G\|_{\rm coeff}\ge c\|P\|_{\rm coeff}$ for some fixed
$0<c<1$. On the other cylinders renormalize $P\circ G$ and repeat.
In each step at least a fraction $p$ of the remaining conditional
mass is excluded while the threshold $\rho c^{-j}$ stays below
$\delta/2$. Consequently for some $\alpha>0$,
$$
 \Pr\{|P(V)|\le\rho\}\ll \rho^\alpha
 \qquad(0<\rho<1)
$$
uniformly over normalized polynomials.

On the bounded support, perturbing the coefficient list by $\rho$
changes the value by $O(\rho)$. Cover the normalized coefficient
sets of Step 1 by balls centered in those sets with arbitrarily
small sum of radii to power $\alpha$. The last bound shows that
the probability that **some** such polynomial vanishes is zero.
A countable union over vector choices and degree bounds proves the
simultaneous assertion.

## Simultaneous approximation in the surviving coordinates

The same three-pair control has the optimal [joint-jump type
exponent](20261227-joint-jump.md) for every fixed rational affine
selection of its weighted masks, with the dimension determined by
the actual linear rank. More precisely, for a finite tuple $Y$ of
such combinations let
$$
 m=\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}(1,Y_1,\ldots,Y_t)-1 .
$$
Almost surely, whenever $m\ge1$, there is $C>0$ such that for every
sufficiently large $i$ and every integer $1\le q\le10^i$,
$$
 \max_j\|q10^i Y_j\|>q^{-1/m}i^{-C}.
 \tag{2}
$$
For all length-$k$ masks through order $r$ the rank is
$(r+1)F_k$ by (1). For $x$ and its squared jump together it is one.
Thus even simultaneous estimates at the optimal exponent in every
independent set of coordinates leave the rank of the jump pair open
for $\pi$.

It suffices to prove (2) for $Y=A V+a$ with $A$ any fixed rational
$m$-row matrix of full row rank, $a$ rational and $V$ any vector
as in Step 2. Indeed the affine formulas in (1) have rational
coefficients, even when their prefix constants depend on the stream,
and by independence the matrix rank gives the displayed dimension.
Select $m$ independent rows and intersect over countably many
choices. The exponent is sharp. All coordinates are rational affine
combinations of the selected ones. Clearing denominators by a fixed
$D$ and pigeonholing the first $\lfloor10^i/D\rfloor+1$ multiples
of $10^i$ times the selected tuple in a regular grid gives
a positive index difference $q_0$. Multiplying by $D$ gives
$1\le q=Dq_0\le10^i$ with all errors
$O_Y(10^{-i/m})$. This excludes any smaller exponent in (2) for
every fixed polynomial loss.

For the lower bound group the denominators as $Q\le q<2Q$ with
$Q$ dyadic and $Q\le10^i$. Write $\lambda=Q^{-1-1/m}$ and condition
on the first $i+L+d+1$ bits, where
$$
 L=\left\lceil(1+1/m)\log_{10} Q+r\log_{10}(i+1)+C_0\right\rceil .
$$
Here $d$ is the maximum diameter from Step 2. By the same triangular
formula as in Step 3, $10^iY$ on this cylinder equals a fixed vector
plus $10^{-L} A B_{i+L} V'$, where $B_n$ has blocks
$(\binom js n^{j-s})_{0\le s\le j\le r}$ with zeros above the
diagonal. Its inverse is $B_{-n}$ by polynomial translation.
Both norms are $O_r((n+1)^r)$. Thus, given any small $\tau>0$,
one fixed sufficiently large $C_0$ makes the image diameter at most
$\tau\lambda$ for all large $i$. Also the transpose of the linear
part sends each unit vector to a vector of norm
$\gg\lambda(i+1)^{-2r}$, since $A^t$ is injective and $i+L=O(i)$.

A violation of (2) puts $10^iY$ within sup distance
$i^{-C}\lambda$ of a rational point with denominator below $2Q$.
All possible centers near the given cylinder lie in one affine
hyperplane for small fixed $\tau$ and large $i$. Otherwise the
absolute augmented determinant of $m+1$ affinely independent centers
would be at least $(2Q)^{-(m+1)}$ by clearing denominators and at
most $m!(3\tau\lambda)^m$ by subtracting one row. The latter is
smaller for a suitable $\tau$.

Pull back the resulting strip by the affine map on the cylinder,
taking a unit normal. Step 3 for degree one gives conditional
probability $O(i^{(2r-C)\alpha})$, using the lower bound on the
transposed linear part to normalize the coefficients. The bound is
uniform in the cylinder and the denominator group. There are $O(i)$
groups, so $(C-2r)\alpha>2$ permits summation over $i$ and proves
(2) by Borel–Cantelli.

## Consequence for the arithmetic input

Take $F=\mathbb Q(\pi)$, or any fixed countable real subfield of the
curve-period field. Whenever the weighted arithmetic argument gives
linear disjointness of $F$ and $E=\mathbb Q(\theta_1,\ldots,\theta_m)$,
the same control has linear disjointness of $F(V)$ and $E$.
Indeed clear polynomial denominators in a putative dependence over
$F(V)$ of rationally independent elements of $E$. Independence of
$V$ over $F(E)$ separates the coefficients of each monomial, and
disjointness of $F,E$ forces them all to vanish. This remains true
for the entire family by taking finite subsets.

Thus the common-scale disjointness property survives adjoining the
three-pair replacement number and all its weighted mask values to
$F$. This does not put those values in the actual curve-period field
or establish the Subspace Theorem for the extension. A fourth pair
would require further arithmetic information, for instance actual
joint independence beyond the bound in (1). No such input for $\pi$
is obtained here.
