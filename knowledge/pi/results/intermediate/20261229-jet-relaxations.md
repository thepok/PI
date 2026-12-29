# Two limits of denominator estimates for digit changes

**Label** — `proof sketch`. Use the parameters and notation of the
[jet denominator note](20261229-jet-denominators.md). One tempting
strategy keeps only rows with Taylor order $s$ well above its mean
to double the analytic saving $(\log K)\sum s$. Another changes the
truncation separately at every prime and in every coordinate.
Both strategies together still cost twice the leading budget under
the termwise coordinate accounting specified below.

## Row selection and prime-dependent jet changes

Fix $0<c<1$. Choose **any** $n\ge cM$ of the original $M$ rows,
and any $n$ columns giving a nonzero minor. Assume the retained
rows at each $(j,\beta)$ are downward closed in $s$, so the exponential
change of parameter preserves their determinant. Put
$$
 S=n^{-1}\sum s,\qquad B_i=n^{-1}\sum\beta_i,\qquad
 A_i=n^{-1}\sum\alpha_i,\qquad A_0=n^{-1}\sum h .
$$
Here $A_i\ge B_i$ by matching in the original minor. At each prime
$p\nmid 10$, allow a change of local variable $t\mapsto\phi(t)$
with $p$-integral coefficients, zero constant and unit linear term.
Allow also translations of the $u_i$ by arbitrary series $F_{ji}(t)$
without constant term, depending on the prime and centre. Require
each change to preserve the retained coefficient space on arbitrary
series, meaning the output coefficients on these rows are determined
by the input coefficients on the same rows. The order of these
operations is immaterial as one can conjugate by $\phi$ and its
inverse.

For each $i,p$ let $a_{ip}\ge0$ clear the $p$-denominators in
$\log(1+\phi(t))+F_{ji}(t)$ for every retained centre through
the largest retained Taylor order there. One may use different
integral parameters at different centres. The standard coordinate
clearing cost in logarithms is
$$
 L=n\sum_i(A_i-B_i)\sum_{p\nmid10}a_{ip}\log p.
$$
Only finitely many primes need be considered, and the argument
also works with the sum cut at the largest retained Taylor order.
Then, as $H$ tends to infinity at each tuple and subsequently
$d\to\infty$ at fixed $C$,
$$
                  L\ \ge\ (2-o(1))nS\log K.                    \tag{1}
$$
This bounds the coordinate clearing prescription, not the reduced
denominator of a determinant.

## Which terms of a logarithm can be removed?

If $[t^l]F_{ji}\ne0$, every retained $(j,s,\beta)$ with $s\ge l$
requires the row $(j,s-l,\beta+e_i)$ as well. Indeed the translation
applied to $t^{s-l}u^{\beta+e_i}$ gives coefficient
$(\beta_i+1)[t^l]F_{ji}$ there. Parameter substitution itself
preserves the retained space in both directions. At prime $p$ the
coefficient of $t^p$ in $\log(1+\phi(t))$ has valuation exactly $-1$
from the degree-$p$ summand alone. Thus if $a_{ip}<1$, the closure
just proved holds for $l=p$ on all retained rows.

Iterate this injection $k$ times and sum over $k\ge1$. It gives
$$
 \sum_{\rm retained}\lfloor s/p\rfloor\le\sum_{\rm retained}\beta_i .
$$
Consequently **every prime** $p<S/(B_i+1)$ except 2 and 5 must be
charged to coordinate $i$. This remains true if some centres have
no rows at order $p$ or above.

The centroid of the full row simplex and the fraction $c$ imply
$S\asymp_c H/m$ and $B_i\asymp_c H/(mw_i)$ for large $H$. For the
lower bounds, the limiting fraction in any coordinate below $c/4$
times its mean is at most $c/4$ by the simplex volume formula.
All thresholds thus tend to infinity uniformly in the stated order
of limits since $\min w_i\to\infty$. The [prime number theorem](https://mathworld.wolfram.com/ChebyshevFunctions.html) gives
$$
 L\ge(1-o(1))nS\sum_i(A_i/B_i-1)
   \ge(1-o(1))nS\sum_i\log(A_i/B_i).                         \tag{2}
$$

## Marginals force the factor two

For $n$ distinct nonnegative integer vectors in dimension $D$ with
coordinate means $a_j$, the union of their positive unit cubes has
volume $n$ and mean score $D$ for the linear form
$\sum_j x_j/(a_j+1/2)$. The sublevel simplex of the same volume
minimizes the mean score by comparing the two differences of sets.
Its mean is $D/(D+1)$ times its threshold. Therefore
$$
 \prod_j(a_j+1/2)\ge nD!/(D+1)^D .
$$
Apply this with $D=m+1$ to the retained columns. The total available
column count is asymptotic to $(2+o_d(1))M$, giving
$A_0+1/2\ll_c H/(mK)$. Also
$$
 n\ge cM\sim cK\theta^m H^{m+1}/((m+1)!\prod_i w_i),\qquad
 \prod_i B_i\le(\theta H/m)^m/\prod_i w_i
$$
by the row weight constraint and AM–GM. Combining, and absorbing
the $1/2$ terms as $H\to\infty$, yields
$\prod_i A_i/B_i\gg_c K^2$, since $(m/(m+2))^{m+1}$ stays bounded
away from zero. Insert this in (2) to get (1).

Thus a saving at this stage needs something beyond independent
coordinate prices and universal row-preserving logarithm changes.
Matching the individual Taylor budget in each determinant term or
cancellation of a full minor is not addressed here.

The fraction can shrink. For $n\ge cM$ with $c\ge K^{-1+\eta}$
and fixed $\eta>0$, use $S\gg cH/m$, $B_i\le H/w_i$ and
$A_0+1/2\le2H/K$ instead. The prime thresholds still diverge
uniformly since $\min w_i\ge Kd^{10}$. The same product estimate
now gives $\prod_i A_i/B_i\gg cK^2/m$. Thus the lower factor in
(1) is at least $1+\eta-o(1)$ in this range and still $2-o(1)$
for $c=K^{-o(1)}$.

The closure calculation also works for a formal invertible
substitution $(t,u)\mapsto(\phi(t),U(t,u))$ preserving the retained
coefficient space, with $F_i(t)=U_i(t,0)$ and $U(0,0)=0$.
As before, $\phi$ must be $p$-integral with unit linear term.
This concerns the constant-in-$u$ logarithm coefficients only.
To see it, first normalize $\phi$ to $t$ by composing on the input
of the point map. Normalizing the output $u$-map is unnecessary.
The map $(t,u)\mapsto(t,U(0,u))$ and its inverse preserve the rows.
Indeed on decreasing Taylor order the original substitution is block
triangular, and freezing its $u$-map at $t=0$ gives precisely its
diagonal blocks. Equivalently conjugate by $t\mapsto\lambda t$ and
take $\lambda\to0$. Apply the same observation to the inverse,
which preserves the rows since the induced finite-dimensional map is
surjective and hence invertible. Compose on the input with this
frozen inverse so $U(0,u)=u$, without changing the constants $F_i$.

Induct on $l$. After removing all lower positive-order constants by
output translations, the first possible constants have order $l$.
In the test monomial above one must use at least one constant to
lower the total $u$-degree. It consumes all $l$ extra powers of $t$,
so every other factor uses the identity at $t=0$. The coefficient
is exactly $(\beta_i+1)[t^l]F_i$. The resulting closure permits
translations by these monomials in either direction, by repeated
application of the injection. This proves the induction. Undoing
the initial parameter normalization leaves the prime argument intact
since it just replaces the constant logarithm by $\log(1+t)$ after
an integral invertible substitution.

## Full logarithmic translation with general integral input

Reset the notation. Use the weights of
[jet denominators](20261229-jet-denominators.md), including
$K^2\theta^m\sim1/2$. This gives a sharp obstruction for one relaxation
of the full determinant. The missing structure is in the coefficient
matrix *before* logarithmic translation.

Set $W_i=w_i/\theta$, $T_i=\lceil W_i\rceil$ and
$G_i(t)=\sum_{1\le l<T_i}t^l/l$. We used $Y=(1-t)^{-1}$ in place
of $Y=1+t$. This is a unipotent reparametrization on each retained jet,
since the old local parameter becomes $t/(1-t)$. In particular the
coefficient of $t^\ell$ in $Y^h$ is nonzero for every $\ell$ if $h>0$.
Let $R$ be all $M$ retained rows $(j,s,\beta)$ with
$s+W\cdot\beta<H$, and use the square matrix $T$ of the substitution
$u\mapsto u+G(t)$ on labels
$$
  (j,\ell,r),\qquad 0\le j<K,\quad 0\le\ell\le H,\quad w\cdot r\le H .
$$
Here and below only nonnegative integer indices occur. The output
index is the row index. Translations commute and compose by addition
even on this finite space, since they only increase the $t$ exponent
and decrease the $u$ exponents. After the unipotent row change truncating the logarithms, the
actual matrix factors as $T_R B$
where the subscript restricts to all rows in $R$ and
$$
 B_{(j,\ell,r),(h,\alpha)}=
 [t^\ell]\,(1-t)^{-h}\binom{\alpha}{r}
 \prod_i(j\gamma p_i/q_i)^{\alpha_i-r_i}
 \quad(r\le\alpha).
$$
All entries outside this support are zero.

**Claim.** Allow arbitrary integral entries of $B$ wherever $r\le\alpha$,
still using only available columns $Kh+w\cdot\alpha\le H$ with $h>0$.
This relaxation also permits entries that vanish at the original centre $j=0$.
One can choose a single set of $M$ distinct columns and a single such
integer matrix for which the full-row determinant is nonzero and the
logarithm of its denominator away from 10 is at least
$$
 (1-o_d(1)-o_H(1))\,\frac{1-\theta}{\theta}\,MH.
$$
Equivalently the result holds for the common denominator of polynomial
coefficients in independent entries of $B$. Here one can first
prescribe any small relative loss, then take $d$ large, and finally
$H$ sufficiently large at each fixed tuple. This matches the leading
term of refined clearing and is twice the target. It concerns a
relaxation. In particular no failure of the proposed bound for actual
$B$ follows. Any gain needs more than integrality, monotone exponent
support, the column simplex and the full exterior power of $T_R$.

## Fixing the columns once for all primes

Put $b=1-1/(4(m+1))$. Match each retained row injectively to a
column with $w_i\alpha_i\ge bW_i\beta_i$ for every $i$. To see this,
take the unit boxes at the rows scaled in the $\beta_i$ directions
by $W_i$, with $K$ sheets for $j$. Contract the boxes by $b$ about the
origin. Round each image point up in the grid with mesh $(K,w)$,
using positive $h$. The rounding and box errors are bounded at fixed
weights, so all resulting columns are available for large $H$.
Splitting each row's unit mass uniformly on its box gives each column
load at most $K^2\theta^m/b^{m+1}<1$. This proves Hall's inequalities.
Keep these columns throughout.

## A prime-dependent permutation of the columns

Fix $0<e<1/10$ and
$$
  e W_i\le p\le(1-e)W_i,\qquad
  \lambda=p/W_i,\quad a=1-e/2,\quad \rho=1-a,\quad
  q=(1-e)(b-\theta)/\rho .
$$
Take $p$ prime. These shells are disjoint, $p^2>T_i$, and $q$ is
positive and tends to zero as $d$ grows. Fix $j$ and $\beta_{-i}$
and write
$$
 D=H-\sum_{j'\ne i}W_{j'}\beta_{j'},\qquad
 x=W_i\beta_i/D,\qquad u=s/D,\qquad n=s+p\beta_i.
$$
The rows form the grid in $x,u\ge0$, $x+u<1$. Call a row active if
$$
 D\ge\sqrt H,\quad x\ge e,\quad
 u\ge a(1-x),\quad n/D\ge\lambda+(1-\lambda)e .
$$
Then $x\le1-e$. Conversely for $D\ge\sqrt H$ the triangle strip
$e\le x\le1-2e$, $u\ge a(1-x)$ is active, since
$2(a-\lambda)\ge 1-\lambda$.

On active rows take $k=\lfloor qDx/w_i\rfloor$ and take $k=0$
elsewhere. Replace the row label by
$$
 (\ell,r)=(s-pk,\ \beta+k{\bf e}_i)
$$
with $j$ unchanged. Indeed $pk/D\le \lambda q/\theta<ae\le u$
on active rows. Also $w\cdot r\le H$ for large $d$, as follows
either from the matching below or from $u\ge ae$ there.
At fixed $n$, activity is a terminal segment of increasing $\beta_i$
because $a>\lambda$. Thus $k$ is nondecreasing there and all new
labels are distinct.

The chosen columns can be permuted within each fixed $j,\beta_{-i}$
so every new label satisfies $r\le\alpha$ on its assigned column.
It suffices by sorting to show that the numbers $w_i r_i/D$ are
stochastically dominated by the numbers $b x$. The former start
at $\theta x$ and at most a fraction $\rho$ of each vertical segment
in the continuous triangle moves up to at most $(\theta+q)x$.
For any threshold $z$ crossed by such a move we have
$\theta e\le z\le(\theta+q)(1-e)$. Uniformly there
$$
 \rho\int_{z/(\theta+q)}^{z/\theta}(1-x)\,dx
 <
 \int_{z/b}^{z/\theta}(1-x)\,dx .
$$
Indeed the ratio tends uniformly to $1-e$ as $d$ grows by comparing
lengths and the mean of $1-x$ on each interval. For fixed large $d$
the strict margin is uniform on the indicated compact interval.
Normalized grid errors tend uniformly to zero as $D\ge\sqrt H$
grows, by the bounded perimeters of the polygons. Smaller $D$
requires no moves. This proves the matching with the *same* columns.

## A full determinant at this prime

Split $G_i=G_i^{\rm bad}+G_i^{\rm good}$ according to whether
$p$ divides the power index $l$ or not. Let $B_0$ have just the
assigned 1 on each chosen column at the new label, all other
entries zero. Use the $p$-integral test matrix obtained by applying
translation by $-G_i^{\rm good}$ in coordinate $i$ to $B_0$.
This preserves $r\le\alpha$. After application of $T$ only the bad
part remains in coordinate $i$. In every other coordinate the sums
of row and new label exponents are identical, so each surviving
permutation preserves those exponents individually. It also
preserves $j$.

In coordinate $i$ each occurrence of $G_i^{\rm bad}$ costs at least
$p$ in order. Thus an entry can only send a label with
$\ell+p r_i\le s+p\beta_i$ to the row. The sums agree, so the
determinant splits further by $n$. In a fixed block the row indices
$\beta_i$ are $0,\ldots,L-1$ and the new exponents
$c_0<\cdots<c_{L-1}$ are the corresponding $\beta_i+k$.
Equality in the order constraint uses only $t^p/p$. Up to sign the
block determinant is exactly
$$
 p^{-\sum k}
 \det[\binom{c_v}{u}]_{0\le u,v<L}
 =
 p^{-\sum k}
 \prod_{0\le u<v<L}\frac{c_v-c_u}{v-u}.
$$
Here $c_v\le(1+q/\theta)v\le2v$. For each $p^l$ and fixed $u$
there are at most $2L/p^l$ larger exponents congruent to $c_u$.
Thus the valuation loss is at most $2L^2/(p-1)$. Since
$L\le1+H/W_i$, the total loss at this prime is at most
$2M(1+H/W_i)/(p-1)$.

For the total $\sum k$, integration on the triangle gives
$$
 \sum k\ \ge\
 (1-O(e)-o_H(1))\,\frac{(b-\theta)MH}{(m+2)w_i}-M.
$$
Indeed the strip used above retains a fraction
$\rho(1-O(e^2))$ of the integral of $x$, whose marginal density
before weighting is proportional to $1-x$. The full simplex has
mean $W_i\beta_i/H\to 1/(m+2)$. The discarded $D<\sqrt H$
contributes at most $M\sqrt H$ to the sum of $W_i\beta_i$.

Finally approximate the test matrices at all these finitely many
primes simultaneously by one integer matrix with the same allowed
support. This is entrywise Chinese remaindering to sufficient
$p$-adic precision to preserve each nonzero determinant valuation.
By the prime number theorem the sum of $\log p$ in each shell is
$(1-2e+o_d(1))W_i$. The total block valuation errors weighted by
$\log p$ are $O_e(M\sum_i(1+H/W_i))$, negligible by the initial
cutoff and separation. The floors cost $O(M\sum_i W_i)$, negligible
as $H$ grows at fixed tuple. Since $b-\theta\sim1-\theta$,
summing proves the claim upon letting $e$ decrease to zero.

## Small integer entries suffice

The simultaneous approximation can even be replaced by a matrix
whose entries lie in $[0,\lceil MH\rceil]$. For any shell prime let
$f$ denote the determinant polynomial in the allowed entries and take
its valuation to be the minimum coefficient valuation. This starts no
higher than the valuation in the prime-specific test above, by
$p$-integrality of that test. It starts at least $-MH$, since each
row coefficient from $T$ uses at most $H$ units of order and
$v_p(l)\le l$. Expose the columns of $B$ successively with independent
uniform integer entries in the indicated range. The polynomial
valuation never decreases. While it is negative, one coefficient
in the remaining variables is a linear form in the current column
whose coefficients attain the old minimum. After dividing by this
power of $p$ it has a unit coefficient. Thus the conditional
probability of a valuation increase by at least $k\ge1$ is at most
$p^{-k}+1/\lceil MH\rceil$, by fixing all but one entry. Capping the
valuation at zero, the expected loss per column is at most
$1/(p-1)+1$. Summed over the finitely many shell primes, the total
expected logarithmic loss is $O_{\rm tuple}(M)=o_H(MH)$.
The zero determinant contributes zero to the capped denominator
score, so some nonzero realization attains the claimed lower bound.

The same conclusion holds if every free entry is first multiplied by
the actual binomial factors
$\binom{h+\ell-1}{\ell}\binom{\alpha}{r}$. These are nonzero since
$h>0$. Each has valuation $O_m(\log(2H))$ by the factorial formula,
so rescaling the independent variables raises the minimum coefficient
valuation by at most $O_m(M\log(2H))$ per prime. The bounded entries
in this variant refer to the free multipliers. Thus divisibility from
these binomials alone cannot provide the proposed saving either.
