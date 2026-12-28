# Simultaneous precision after reduction on a density-one set

**Label** — `proof sketch`. For the [modified Salikhov integrals](20261228-denominator-sieve.md#why-these-are-denominators-for-actual-pi)
write
$$
          I_n=a_n+b_n\pi,\qquad
          y_n=-a_n/b_n=P_n/Q_n,\qquad Q_n>0,\quad\gcd(P_n,Q_n)=1 .
$$
Here $P_n,Q_n$ denote the **reduced** pair. On a set of natural
density one,
$$
\begin{aligned}
 v_2(P_n)&=2n-(1+o(1))\log_2 n,\qquad Q_n\text{ is odd},\\
 v_5(Q_n)&\ge(22/81-o(1))\log_5 n,\qquad 5\nmid P_n.
\end{aligned}                                                       \tag{1}
$$
In particular the power of five in the denominator is at least
$n^{22/81-o(1)}$. Either sign of $\pi-y_n$ occurs on a set
of density $1/2$ with these properties. For any fixed finite list
of shifts, (1) holds at all the shifted indices simultaneously
outside a set of density zero.

The [earlier positive-density result](https://github.com/thepok/PI/blob/b95d2a18790675620c33bb087c45bcfc0b74e5d9/knowledge/pi/results/intermediate/20261017-salikhov-positive-density-reduced-precision.md)
gives simultaneous precision and both signs on selected indices.
Here two inputs are the [binary limit argument](20261228-salikhov-binary.md)
and [base-five block estimate](20261228-salikhov-absorption.md).
The third solution from the earlier work is used below with
suitably separated fixed shifts. That last step transfers a bound on a
determinant to almost every **individual** companion.

## The third solution and the five-adic estimates

**Label** — `proof sketch`. We use the [third contour](https://github.com/thepok/PI/blob/b95d2a18790675620c33bb087c45bcfc0b74e5d9/knowledge/pi/results/intermediate/20261017-salikhov-casoratian-non-cancellation.md)
and [shifted contour](https://github.com/thepok/PI/blob/b95d2a18790675620c33bb087c45bcfc0b74e5d9/knowledge/pi/results/intermediate/20261017-salikhov-shifted-contour-kummer.md)
from the archived branch `research/salikhov-positive-density-20261018`.
Write $v=v_5$, with $v(0)=+\infty$.
For all but $O(5^L L^{-1/3})$ indices $0\le n<5^L$ we will have
$$
 v(W_n)=-L/2+O(L^{2/3}),\qquad
 \min_{0\le h\le2}v(\widetilde d_{n+h})\ge-L/2-O(L^{2/3}).
$$

### A rational third column

Put $G(y)=y^2+6y+25$, $D(y)=25-y$, $B(y)=yG(y)^2/D(y)^3$,
$\beta=-1+2i$ and $\mathcal R_n(x)=5B(x^2)^n/D(x^2)$.
Use $I_n=i(-1)^{n+1}\int_{\bar\beta}^{\beta}\mathcal R_n(x)\,dx
=a_n+b_n\pi$. Write the symmetric partial fractions as
$$
\mathcal R_n(x)=H_n(x)+\sum_{j=0}^{3n}A_{n,j}
       ((5-x)^{-j-1}+(5+x)^{-j-1})
$$
with polynomial $H_n$. The rational part of the odd primitive is
$$
 E_n(x)=\int_0^x H_n(t)\,dt+
 \sum_{j=1}^{3n}\frac{A_{n,j}}j((5-x)^{-j}-(5+x)^{-j}).
$$
The logarithmic term is $A_{n,0}\log((5+x)/(5-x))$. The ratio inside
the logarithm at $\beta$ is $(1+i)/2$, with the conjugate at
$\bar\beta$, and it stays in the right half-plane on this segment.
Thus $b_n=(-1)^n A_{n,0}/2$ and
$$
                 d_n+i a_n=2(-1)^n E_n(\beta)
$$
defines a rational third column $d_n$. The horizontal integral from
$\beta$ to $-\bar\beta$ multiplied by $(-1)^{n+1}$ equals
$d_n-2b_n\log 2$ by the same primitive.

### Recurrence and determinant

The [exact recurrence certificate](../../../../workflows/experiments/pi_salikhov_gcd.py)
uses $T_j(n)$ given by its function `coefficients`.
For a polynomial $S$ of degree at most twelve in $y=x^2$ it verifies
$$
 \sum_{j=0}^3(-1)^j T_j(n)\mathcal R_{n+j}(x)
  =\frac{d}{dx}\left(B(y)^n xG(y)S(y)/D(y)^9\right).
$$
The residue at $-5$ vanishes, giving $\sum_j T_j b_{n+j}=0$.
So the logarithms cancel in the corresponding primitive. Its right
side vanishes at $0$ and $\beta$ by $xG(x^2)$, even for $n=0$.
Taking real and imaginary parts gives the same recurrence for $d,a$.

Let $W_n$ be the determinant with rows $(a_j,b_j,d_j)$ for
$j=n,n+1,n+2$. Substitution in the primitive gives the first matrix
$$
\begin{pmatrix}
0&1/4&0\\
-11272/3&1196&1658\\
-6156093056/105&18662336&2716506572/105
\end{pmatrix}.
$$
Its determinant is $g(0)/63$. The quotient $W_{n+1}/W_n$ equals
$-T_0(n)/T_3(n)$. Put
$$
 g(n)=559455n^4+3399916n^3+7651391n^2+7554302n+2760952 .
$$
Checking this quotient and the initial
value gives
$$
 W_n=\frac{800}{3}512^n g(n)
 \frac{(2n)!(2n+2)!((2n+4)!)^2(n+1)!}
 {((n+2)!)^2(4n+8)!(3n+5)!}.
$$

For uniform $n<5^L$, each factorial argument has uniform last $L$
base-five digits since its slope is a unit. Its digit sum is
$2L+O(L^{2/3})$ outside probability $O(L^{-1/3})$ by variance
$2L$ for these digits and bounded higher digits. Also
$g(n)\equiv(n+1)(n^2+2)\pmod5$ has just one simple root modulo five,
so $\Pr(v(g(n))\ge r)=5^{-r}$ for $1\le r\le L$ by unique lifting.
In $v(m!)=(m-s_5(m))/4$ the linear arguments in the quotient cancel
up to a constant. There are five numerator digit sums and four
denominator digit sums, giving the asserted estimate for $W_n$.

### The shifted column

Embed $i$ as the root $\iota$ of $X^2+1$ congruent to $2\bmod5$
in $\mathbb Z_5$. Then $\widetilde d_n=d_n+\iota a_n$ equals
$2(-1)^n E_n(-1+2\iota)$ and this column replacement preserves $W_n$.
Write $\beta_5=-1+2\iota$, a unit. Substitution $x=5(w-1)$ gives
$$
 5^{-j}A_{n,j}=[w^{3n-j}]
 \frac{(w-1)^{2n}(25(w-1)^4+6(w-1)^2+1)^{2n}}
 {(2-w)^{3n+1}}\in\mathbb Z[1/2].
$$
Since $5\pm\beta_5$ are units, every pole term has valuation at
least $j-v(j)\ge1$. Expanding at infinity gives the polynomial
contribution
$$
 -10\sum_{k=0}^{2n-1}\Gamma_k\frac{\beta_5^{4n-1-2k}}{4n-1-2k},
 \qquad
 \Gamma_k=[z^k]\,(1+6z+25z^2)^{2n}(1-25z)^{-3n-1}.
$$

Put $j=4n-1-2k$, $m=2n-k=(j+1)/2$, $r=v(j)\le L$.
If $5^r>2L+1$, then $v(\Gamma_k)=v\binom{2n}{k}$.
Indeed the term $6^k\binom{2n}{k}$ has valuation at most $L$ by
Legendre's formula. A term using $u$ copies of $25z^2$ and degree
$w$ from the denominator has valuation at least $2R$ for $R=u+w$.
For $1\le R<L$ its ratio to the first term is
$$
 25^R6^{-2u-w}\binom{3n+w}{w}
 \frac{k!/(k-2u-w)!}{u!\prod_{a=1}^R(m+a)}.
$$
Here $v(m+a)=v(2a+1)$ since $2(m+a)=j+2a+1$. The denominator
costs at most $v((2R+1)!)\le R/2$ by $u\le R$. Thus every competing
term has strictly larger valuation, including $R\ge L$.

Let $K_r$ count the levels $1\le s\le r$ with
$2n\bmod 5^s<(5^s+1)/2$. At each such level,
$m\bmod 5^s=(5^s+1)/2$, so the floor difference in
$v\binom{2n}{m}$ is one. Hence $v(\Gamma_k)\ge K_r$ in the deep
case above. As $r-K_r$ is nondecreasing, and shallow terms use only
integrality, we have
$$
 v(\widetilde d_n)\ge
 1-\max\{\lfloor\log_5(2L+1)\rfloor,L-K_L\}.
$$
The complementary levels are exactly the carries in $2n+2n$.
There are no higher carries since $4n<5^{L+1}$. Thus
$$
 L-K_L=v\binom{4n}{2n}=\frac{2s_5(2n)-s_5(4n)}4.
$$
The same calculation works with $n+h$ for $h=1,2$ since
$4(n+h)<5^{L+1}$ for large $L$. Applying the preceding uniform
digit-sum estimate to $2(n+h),4(n+h)$ and taking a union bound
proves the asserted estimate.

## From a determinant to almost every index

Write $W_{n;i,j}$ for the same determinant as $W_n$ but with rows
$n,n+i,n+j$. For any fixed $i\ge1$ and all sufficiently large fixed
$j$ we have
$$
                 W_{n;i,j}=B_{i,j}(n) W_n
$$
with $B_{i,j}$ a nonzero rational function over $\mathbb Q$.
Indeed the recurrence propagates the first three rows to these
rows by a rational matrix. At infinity it becomes the transition
for the cubic $\chi(X)=108X^3-2359989X^2+138304X-2048$.
Evaluate the limiting determinant on the basis of geometric
solutions at roots $\Lambda,\alpha,\bar\alpha$. The coefficient
of $\Lambda^j$ is $\bar\alpha^i-\alpha^i$, nonzero by
[irrationality of the phase](20260906-salikhov-mod5-support.md#irrational-phase).
The other terms are $O_i(|\alpha|^j)$, so cannot cancel it for
large $j$. The change of basis is invertible.

For each such fixed pair, $v(B_{i,j}(n))\le L^{2/3}$ outside a
fraction tending to zero among $n<5^L$. To see this clear constant
denominators and ignore any zeros of the denominator. The numerator
is a nonzero integer polynomial. The fractions of classes modulo
$5^k$ annihilating it tend to zero by continuity from above of Haar
measure, since the finite set of roots in $\mathbb Z_5$ has measure
zero. Integer residues are uniform for every $k\le L$.

Put $\gamma=11/81$. Fix $\epsilon>0$. We claim that the set
$$
             E_L=\{1\le n<5^L:v(a_n)>(-\gamma+\epsilon)L\}
$$
has size $o(5^L)$. For the fixed offsets above the simultaneous
occurrence $n,n+i,n+j\in E_L$ has density tending to zero.
Otherwise discard the exceptional determinant estimates and the
exceptional estimates for $b$ and $\widetilde d$ on the three rows.
This leaves $v(W_{n;i,j})\le -L/2+O(L^{2/3})$, while every
product in its expansion has valuation at least
$$
   (-\gamma+\epsilon)L+\gamma L-L/2-O(L^{2/3}),
$$
a contradiction.

Here is why these triples suffice. Suppose $|E_L|\ge\delta5^L$
along a subsequence. Choose $I>8/\delta$ and choose $J>I$ so
all pairs with $1\le i\le I$ and $j\ge J$ qualify.
Partition into blocks of fixed length $H>8J/\delta$.
A positive proportion of blocks must contain at least $\delta H/2$
points. In each such block discard the final $J$ **points**.
Among those left two consecutive ones have distance at most $I$,
since otherwise they could not fit. The last point of the original
block's set is at distance at least $J$ from the earlier of these
two. There are finitely many possible pairs of offsets through $H$,
contradicting the zero proportions just proved.

Consequently $v(b_n)-v(a_n)\ge (2\gamma-o(1))L$ in probability.
These estimates extend to arbitrary cutoffs by bounding the omitted
population in the next power of five, at a cost of at most five in
proportion. Also $\log_5 n=L+o(L)$ in probability. This proves the
second line of (1). As usual, convergence in natural density gives
a density-one set with the stated errors by choosing increasing
cutoffs for errors $1/k$ with exceptional fractions at most $2^{-k}$
beyond the corresponding cutoffs. The first line is the binary
estimate. Intersections of finitely many fixed shifts preserve
density one. The [signed asymptotic](20260906-salikhov-mod5-support.md#signed-asymptotic-for-the-actual-integral)
with irrational phase gives equal limiting proportions of both signs
by uniform distribution modulo one. Removing a set of density zero
preserves those proportions.

## Decimal scale and limitation

Fix $0<\delta<22/81$. For every sufficiently large decimal shift
$m$ one may use the whole range
$5^{m/\delta}\le n<2\cdot5^{m/\delta}$ except a relative $o(1)$.
There $Q_n=5^m D$ with $D$ odd, and
$$
 \{10^m y_n\}=\frac{2^mP_n\bmod D}{D}.
$$
In each range both error signs still occur in proportions tending
to one half by subtracting the prefix counts. Distances from
$\{10^m\pi\}$ on the circle are at most $10^{m-5.86n}$ by
the [actual approximation bound](20261228-denominator-sieve.md#why-these-are-denominators-for-actual-pi).

The two signs concern the error $\pi-y_n$. They do not determine
where either normalized remainder lies relative to a prescribed
decimal cell. See the [replacement constants](20260906-salikhov-mod5-support.md#what-simultaneous-precision-still-does-not-determine)
for the limitation of signed error rates and prime powers without
the source recurrence. That construction does not respect the
denominator height of the actual grids. No fourth pair or V1
conclusion is obtained here.
