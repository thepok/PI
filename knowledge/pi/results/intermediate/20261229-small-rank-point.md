# Small algebraic parameters for a large rank drop

**Label** — `proof sketch`. Fix $k\ge1$, $C\ge1$ and $\epsilon>0$.
Let $N\ge2$ and let
$$
                 A(x)=A_0+x_1 A_1+\cdots+x_k A_k
$$
have at most $CN$ rows and columns, with integer entries in the
$A_i$ of absolute value at most $N^C$. Given any $\beta\in\mathbb C^k$,
there exists $\gamma\in\overline{\mathbb Q}^k$ with
$$
 \operatorname{rank} A(\gamma)\le\operatorname{rank} A(\beta)+\epsilon N,
 \qquad [\mathbb Q(\gamma):\mathbb Q]=O(1),\qquad
                  \max_i h(\gamma_i)=O(\log N).                 \tag{1}
$$
Here $h$ is the absolute logarithmic height. The constants depend only
on the fixed parameters. One may additionally require $G(\gamma)\ne0$
for any one $G\in\mathbb Q[x]$ of degree at most $N^C$ with
$G(\beta)\ne0$, with no bound on its coefficients. Take $G=1$
when no avoidance is needed.

In particular, column nullity at least $\delta N$ somewhere gives
column nullity at least $\delta N/2$ at such a point by taking
$\epsilon=\delta/2$. This also works for polynomial matrices of any
fixed entry degree and polynomially bounded integer coefficients,
with constants depending on that degree. The argument concerns
specialization only. Any arithmetic input about $\pi$ must enter
separately.

## A component shared by two rank loci

Work over $\mathbb Q$ throughout, including when taking irreducible
components. Homogenize all entries to the same degree $d$ in
$X_0,\ldots,X_k$, using $d=1$ for a pencil. Set
$$
 r=\operatorname{rank} A(\beta),\qquad
 L=\left\lfloor\frac{\epsilon N}{k+1}\right\rfloor,\qquad
 V_j=\{[X]\in\mathbb P^k:\operatorname{rank} A^{\rm hom}(X)
                       \le r+jL\}\quad(0\le j\le k+1).
$$
A vacuous rank condition gives all of $\mathbb P^k$. Start with an
irreducible component $W_0$ of $V_0$ through $[1:\beta]$, then choose
a component $W_{j+1}$ of $V_{j+1}$ containing $W_j$. This uses only
the finite irreducible decomposition and the inclusions of rank loci.
Here a component through the complex point means that its homogeneous
ideal over $\mathbb Q$ vanishes there.

Among the $k+1$ inclusions one must be an equality. Fix
$W=W_j=W_{j+1}$ of codimension $c$. All its affine points have
the required rank bound. We will prove that
$$
                   \deg W=O(1),\qquad \widehat h(W)=O(\log N),   \tag{2}
$$
where $\widehat h$ is the canonical projective cycle height. If
$c=0$ this already holds for $W=\mathbb P^k$.

Suppose $c>0$. Put $a=r+(j+1)L+1$. The order-$a$ minors define
$V_{j+1}$ set-theoretically. Each is homogeneous of degree
$D=da=O(N)$ with logarithm of coefficient sum in absolute value at
most $O(N\log N)$ when nonzero, by the determinant expansion.
In the local ring
$$
         R=\mathbb Q[X_0,\ldots,X_k]_{I(W)},\qquad
         \mathfrak m=I(W)R,
$$
**every such minor belongs to $\mathfrak m^{L+1}$**. Indeed the
matrix modulo $\mathfrak m$ has rank $u\le r+jL$. Pivot at an
invertible order-$u$ minor over $R$. Invertible row and column
operations reduce the matrix to an identity block and a remaining
block with entries in $\mathfrak m$. Every order-$a$ minor then
uses at least $a-u\ge L+1$ entries from that block. The ideal of
order-$a$ minors is unchanged by the operations, by Cauchy–Binet.

## Proper intersections of controlled size

Write DKS for D’Andrea, Krick and Sombra,
[Heights of varieties in multiprojective spaces and arithmetic Nullstellensätze](https://arxiv.org/abs/1103.4561).
For a pure effective rational cycle $Z$ of positive dimension and
a homogeneous integer polynomial $f$ of degree $D$ containing no
component of $Z$ in its zero set, put $Z'=Z\cdot\operatorname{div}(f)$.
This is an effective cycle one dimension lower, with the local
multiplicities of [DKS Definition 1.3 and (1.4)](https://arxiv.org/pdf/1103.4561#page=9).
We use
$$
 \deg Z'=D\deg Z,\qquad
 \widehat h(Z')\le D\widehat h(Z)+(\log\|f\|_1)\deg Z,           \tag{3}
$$
where $\|f\|_1$ is the sum of absolute coefficients. These are
[DKS Proposition 1.10 and Theorem 1.11](https://arxiv.org/pdf/1103.4561#page=11)
and [Theorem 2.58(1)](https://arxiv.org/pdf/1103.4561#page=46)
in one projective space, using the coefficient sum to bound the
supremum on the unit polydisc. Both degree and height are additive
on cycles and nonnegative on effective cycles. Projective space
has degree one and height zero. See also
[DKS Proposition 2.39(3–4)](https://arxiv.org/pdf/1103.4561#page=39).
Thus deleting components with their multiplicities can only
decrease the two bounds.

We use the following elementary grid observation twice. For $M$
proper linear subspaces of a coefficient space over $\mathbb Q$,
some vector in $\{0,\ldots,M\}^v$ avoids all of them, where $v$ is
the number of coordinates. Each subspace lies in a hyperplane,
which contains at most $(M+1)^{v-1}$ grid points by solving for
one coordinate. In particular the size of the entries needed
is independent of $v$.

Start with $Z_0=[\mathbb P^k]$. At stage $i<c$ every component of
$Z_i$ contains $W$ and has dimension $k-i>\dim W$. None is contained
in $V_{j+1}$ since $W$ is a component of that locus. Therefore on
each such component some order-$a$ minor is nonzero. Choose an
integer linear combination $f_{i+1}$ of these minors which vanishes
identically on none of the components. Each excluded coefficient
space is proper and linear. By the grid observation the coefficients
can be taken between zero and $\deg Z_i\le D^i$, since each component
counts at least one toward the degree. There are at most
$2^{2CN}$ minors, so $\log\|f_{i+1}\|_1=O(N\log N)$.

Intersect properly with $\operatorname{div}(f_{i+1})$ and retain
only the components containing $W$, with their full multiplicities,
to obtain $Z_{i+1}$. They still cover $W$ since the cut vanishes on
$W$ and $W$ is irreducible. Formula (3) gives inductively
$$
                \deg Z_i\le D^i,\qquad
                \widehat h(Z_i)=O(N^i\log N).
$$
At the final step $Z_c=e[W]$ for a positive integer $e$.

## Recovering the multiplicity

Localizing at $I(W)$ removes every component discarded in the
preceding construction. The successive cuts in
$\operatorname{Spec}R$ have dimension $c-i$ after $i$ steps.
In particular $(f_1,\ldots,f_c)R$ is $\mathfrak m$-primary.
Here $R$ is regular local of dimension $c$, since the homogeneous
prime has height $c$ in a polynomial ring. See
[Stacks, Proposition 10.114.2 and Lemmas 10.114.3–4](https://stacks.math.columbia.edu/tag/00OO).
It is Cohen–Macaulay, so these $c$ equations are a regular sequence by
[Stacks, Lemma 10.106.3](https://stacks.math.columbia.edu/tag/00NN)
and [Lemma 10.104.2](https://stacks.math.columbia.edu/tag/02JN).

Consequently
$$
  e=\operatorname{length}_R R/(f_1,\ldots,f_c)
    \ \ge\ \operatorname{length}_R R/\mathfrak m^{L+1}
    \ =\ \binom{L+c}{c}.                                        \tag{4}
$$
For the first equality, each next equation is a nonzerodivisor
on the preceding local quotient. The cycle of its scheme-theoretic
cut agrees with the divisor intersection of the preceding cycle,
including the multiplicities. At each generic prime of a cut through
$W$ the preceding quotient is one-dimensional and Cohen–Macaulay.
The weighted sum of the lengths from its components is exactly
the length after the cut by
[Stacks, Lemma 42.3.2](https://stacks.math.columbia.edu/tag/02QG).
This gives the equality by induction. The inequality
uses the common order of vanishing of the minors. The last equality
counts monomials of degree at most $L$ in the associated graded
polynomial ring in $c$ variables over $R/\mathfrak m$, by
[Stacks, Lemma 10.106.1](https://stacks.math.columbia.edu/tag/00NN).

Since $L+1>\epsilon N/(k+1)$, (4) gives $e\gg N^c$.
Dividing the degree and height bounds for $Z_c$ by $e$ proves
(2). Retaining multiplicities throughout the proper intersections
is essential for this division.

## Slicing to a point

Let $B=X_0G^{\rm hom}$, of degree $b=1+\deg G$. Then $W$ is not
contained in $V(B)$ since $B(1,\beta)\ne0$. At each step with current
cycle $Y$ of positive dimension and no component in $V(B)$, choose
a rational hyperplane containing no component of either $Y$ or
$Y\cdot\operatorname{div}(B)$. The grid argument gives integer
coefficients of size at most $(1+b)\deg Y$ by geometric Bézout.
Intersect $Y$ with this hyperplane. Its degree stays fixed. Its
part on $V(B)$ has dimension at most $\dim Y-2$ by the simultaneous
avoidance, with the empty set understood when $\dim Y=1$. Thus
the next cycle again has no component in $V(B)$. Only the degree
of $B$ enters this step, since the height estimate (3) is used
for the hyperplane alone.

Starting from (2), after $\dim W$ such cuts the result is a nonempty
effective rational zero-cycle of degree $O(1)$ and height $O(\log N)$
disjoint from $V(B)$. Choose any closed point $P$ of it and any
geometric representative $[1:\gamma]$. Its residue field degree
$[\mathbb Q(\gamma):\mathbb Q]$ is bounded by the degree of the
cycle, by [DKS Proposition 1.10(3)](https://arxiv.org/pdf/1103.4561#page=11)
and separability. Also $\widehat h(P)=O(\log N)$ by nonnegativity.

For clarity about height normalization, project $P$ to
$[X_0:X_i]$. The pushforward is a positive multiple of the
corresponding closed point of $\mathbb P^1$ by
[DKS Definition 1.5](https://arxiv.org/pdf/1103.4561#page=10).
Its canonical height is at most $\widehat h(P)$ by
[DKS Proposition 2.64](https://arxiv.org/pdf/1103.4561#page=48),
permuting coordinates first. On $\mathbb P^1$ the closed point has
height equal to the logarithmic Mahler measure of the homogenized
primitive minimal polynomial of $\gamma_i$ by
[DKS Proposition 2.39(7)](https://arxiv.org/pdf/1103.4561#page=39).
For a primitive polynomial $a\prod_j(T-\alpha_j)$ the measure is
$\log|a|+\sum_j\log\max(1,|\alpha_j|)$. Indeed dividing the two
unit-circle variables reduces the integral to one circle. The mean
of $\log|e^{it}-\alpha|$ is $\log\max(1,|\alpha|)$ by the logarithm
series for $|\alpha|\ne1$. For $|\alpha|=1$ rotate to $\alpha=1$.
The integrable logarithm has mean zero since factoring
$e^{2it}-1$ makes its mean twice itself. For the minimal polynomial
the formula gives $[\mathbb Q(\gamma_i):\mathbb Q]h(\gamma_i)$
by the minimal-polynomial definition of absolute logarithmic height.
This proves (1).

## Two limits of the statement

* For $N=2^m$, $m\ge1$, take the $m$-fold tensor power $H$ of
  $\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$.
  It has trace zero and $H^2=NI$. The pencil $xI-H$ has nullity
  $N/2$ at each of $\pm\sqrt N$ and zero elsewhere. Any positive
  nullity requires height $\tfrac12\log N$.
* For the companion matrix $C_N$ of $X^N-2$, append $N$ zero
  columns to $xI-C_N$. The maximum nullity $N+1$ occurs precisely
  at the roots of $X^N-2$, all of degree $N$ by Eisenstein at two.
  Thus bounded algebraic degree can require some loss of nullity,
  even when the initial nullity is linear in $N$.
