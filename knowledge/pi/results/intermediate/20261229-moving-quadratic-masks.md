# A nonperiodic choice between the two pentagonal branches

**Label** — proof sketch. Assume the finite-precision comparison
input of [Tang, Wu and Xu, Theorem 1.3 and Proposition 5.1](https://hexagonmath.org/pdf/2612.03396v1#page=10).
In particular use their quantitative argument, outside the
formalization of the qualitative statement described on p. 3.
That formalization takes the
[OpenAI comparison theorem, 7.6(ii)](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L2831-L2863)
as a hypothesis. The input chain is not verified here.

In a fixed base $b\ge2$ write $d_i$ for the one-based fractional
digits of $\pi$. Use $P_j=(3j^2-j)/2$ for all signed integers $j$.
A marker means a single fixed digit distinct from a constant
background. Under that input the following three-pair law is impossible, even
after arbitrary finite changes. Take $\alpha=\sum_{k\ge1}10^{-k!}$
or any irrational with rational approximations of arbitrarily
high exponent having reduced denominator divisible by four.
For each large positive $j$ take **exactly one** of $P_j,P_{1-j}$
as the next marker position, according to
$$
  e_j=\mathbf1_{\{(2j-1)\alpha\}>1/2},\qquad
  m_j=P_j-(2j-1)e_j .
$$
The gaps for $e_je_{j+1}=00,01,10,11$ are respectively
$$
                     3j+1,\quad j,\quad 5j,\quad 3j-1.
$$
All four occur with positive frequency in the marker index
by irrational rotation, since the rotation step $2\alpha$
is neither zero nor one half modulo one. On every arithmetic
progression of $j$ both branches occur, so the choice is not
eventually periodic. The pure $3j+1$ gap law remains open.

Other exclusions include laws with no reflected partners at all.

* For **any** Liouville $\alpha$, take the $P_j$ for signed
  indices $j$ with $\sqrt2/8<\{j\alpha\}<\sqrt2/4$. The interval
  and its negative are disjoint, so $P_j$ and $P_{-j}$ never
  both occur for any $j>0$. Each branch supplies infinitely
  many markers.

* For any positive Liouville number $\alpha$, place the markers at
  $$
           m_j=\lfloor\alpha j^2\rfloor+
                   \mathbf1_{0<\{j\alpha\}<1/j},\qquad j\gg1.    \tag{1}
  $$
  This also works without the indicator. Thus a leading coefficient
  of either type in the digits of $\pi$ must have bounded
  irrationality exponent if irrational.
* Place a marker at every $P_j$ for $j\gg1$,
  and also at $P_{-j}$ **unless** $0<\{j\alpha\}<1/j$. It suffices
  that $\alpha$ have rational approximations from above of
  arbitrarily high exponent, for instance
  $\alpha=1-\sum_{k\ge1}10^{-k!}$.
  Infinitely many positive pentagonal markers have no reflected
  partner, by continued-fraction convergents from below. Yet
  the two-sided pattern is recovered on long finite windows.
  The argument needs such windows.

In fact the estimate below gives one fixed finite exponent
threshold depending on $b$ in all these examples. It controls changing
rational quadratic scales and growing periods in the masks,
without any counting-tape hypothesis.

## A uniform window estimate

There is an integer $C>1$ such that, for every large integer $n$,
on $n\le i\le n^C$ one cannot have
$$
      d_i=a+(c-a)\#\{j\ge1:x_j=i\},\qquad
      x_j=\frac pq j^2+\frac{u_{j\bmod M}}{D}.                  \tag{2}
$$
Here $a,c$ are distinct digits, $1\le p,q,M,D\le n$ are integers,
$q\mid M$, the integer shifts satisfy $u_h=u_{-h}$ and
$|u_h|\le n$, and the $x_j$ are integers. One may also allow a
periodic choice to suppress the markers, by a factor
$\eta_{j\bmod M}\in\{0,1\}$ in the count with $\eta_h=\eta_{-h}$.
The parameters may vary independently with $n$. The same result
holds with any fixed polynomial bound on all these parameters,
changing $C$.

For example, even allowing **edits** rather than just substitutions,
the distance from the first $N$ digits of $\pi$ to an arbitrary
length prefix of any fixed template (2) with valid digits is
$\gg\log\log N$. Indeed take disjoint windows $[n,n^C]$ with
successive starts $2n^C$, from a start of order $\log N$ up to
endpoints at most $N/2$. If fewer than half as many edits suffice,
one window is copied intact. The alignment shift $O(\log\log N)$
is absorbed in all $u_h$ at cost $O(D\log\log N)$, contradicting
(2). Fixed initial changes are harmless.

## Arithmetic and the cost of the theta orbit

Use $\tau=i\log b/\pi$, $z=e^{\pi i\tau}=1/b$, $Q=z^2$.
Call a bound polynomial if it is $n^{O(1)}$, with exponent
independent of the window exponent $C$. The cited estimate
at the **fixed** tuple
$$
        2\pi i,\quad \log Q,\quad J(Q),\quad DJ(Q),\quad D^2J(Q),
        \qquad D=Q\,d/dQ
$$
bounds any nonzero polynomial in this tuple below in absolute
value by $\exp(-n^{O(1)})$ when its degree, coefficient-field
degree and logarithmic affine height are polynomial. The letter
$D$ here denotes differentiation only in the modular formulas.
We may use the same estimate for a nonzero polynomial in
$\pi,E_4(Q),E_6(Q)$ with coefficients of the same complexity.
Indeed $R=-DJ/J=E_6/E_4$, $E_4=R^2 J/(J-1728)$ and $E_6=R E_4$.
Clearing denominators preserves polynomial complexity and the
denominators are nonzero by the independence theorem. The
substitution is injective by these formulas or independence.

As in [modular digits](20261227-modular-digits.md#why-quadratic-position-sums-are-included),
write $\theta_{u,w}(v)=\sum_{k\in\mathbb Z}
e^{\pi i v(k+u)^2+2\pi i(k+u)w}$. With $L=pM^2/q$ put
$$
 T(v)=\frac{c-a}{2}\sum_{h\bmod M}
       \eta_h b^{-u_h/D}\theta_{h/M,0}(Lv).
$$
By reflection the contribution of the positive markers is $T(\tau)$
minus the algebraic zero-index term. Agreement in (2) up to
$N=n^C$ gives an algebraic $u$ with
$$
                |\pi-u-T(\tau)|\le (n+N)^{O(1)}b^{-N}.         \tag{3}
$$
Indeed absorb the background and arbitrary digits through $n-1$
and subtract the template terms with $x_j<n$. There are only
polynomially many such terms, with $x_j\ge-n$. Above $N$ the
number at each index $i$ is $O(\sqrt{n(i+n)})$. The degree and
logarithmic height of $u$ are polynomial and $u\in\mathbb Q(b^{1/D})$.

Here are uniform details for the orbit needed in (3). The weight-four
slash orbit of $T^8$ has **polynomial** size even though the number
of terms grows. First omit the argument scaling $L$. Under the
generators of the modular group a characteristic transforms by
an integral affine map with half-integral translations, multiplied
on the theta value by a common square-root automorphy factor
and an exponential of $\pi i$ times a quadratic polynomial in
the characteristic. Explicitly translation sends $(u,w)$ to
$(u,w+u+1/2)$ with phase $-u^2-u$, and inversion to $(w,-u)$
with phase $2uw$ and factor $(-iv)^{1/2}$. Compose without
reducing characteristics. The resulting affine map still has
integral linear part and half-integral translation, and the
quadratic phase has coefficients in $\frac14\mathbb Z$.
The common factor disappears under eighth power and slash.
On the input $(h/M,0)$ all reduced characteristics and phases
are determined simultaneously by the finitely many integer
parameters of those maps and phases modulo $16M^2$, clearing
their fixed denominators first. Indeed the raw characteristic
then changes by multiples of $2M$, irrelevant also to the phase
from reducing the second coordinate. Thus the number of possibilities
is polynomial. Scaling by $L$ costs only the additional choices
$ad=L$, $0\le r<d$, giving the unscaled transforms evaluated at
$(av+r)/d$ times $d^{-4}$ by the row reduction in modular digits.

Take the product of $Y$ minus the distinct orbit functions. It is
monic of polynomial degree $m$, with coefficient of $Y^{m-j}$ a
level-one form of weight $4j$. It can be written as a polynomial
$H(Y,E_4,E_6)$ of polynomial complexity. To see the height assertion,
all orbit expansions have nonnegative fractional exponents and
coefficients in $\mathbb Q(b^{1/D},\zeta_{16M^2L})$.
Through exponent $m$ in $Q$ each theta summand uses only
polynomially many lattice points. The factors $d^{-4}$ and the
weights have common denominator dividing $2^8 b^{8n}L^4$ after
eighth power, in the ring of algebraic integers. The conjugate
sizes of the weights are at most $b^n b$. Thus through this
order all elementary symmetric coefficients have common denominator
and conjugate sizes of logarithm at most polynomial, by expanding
at most $m$ factors. In weight $4j$ match the coefficients through
$\lfloor j/3\rfloor$ against the unit triangular basis
$\Delta^k E_4^{j-3k}$, $\Delta=(E_4^3-E_6^2)/1728$.
The triangular matrix and inverse have logarithmic sizes at most
polynomial by the Eisenstein expansions and minors, so the same
bounds hold after conversion. The field degree is polynomial too.

Now $H(T(\tau)^8,E_4,E_6)=0$, whereas
$H((\pi-u)^8,E_4,E_6)$ is the evaluation of a nonzero polynomial
by monicity. The lower bound above applies. By (3) the upper
bound is $\exp(n^{O(1)})(n+N)^{O(1)} b^{-N}$, using the same
degree and conjugate bounds on a ball of radius $\exp(n^{O(1)})$.
Choosing $C$ sufficiently large proves (2).

## Applying the estimate

Fix an approximation $\delta=\alpha-p/q$ with $p/q$ reduced,
$q$ large and $0<|\delta|<q^{-6C-6}$. Put $n=q^6$.
For the first law suppose $4\mid q$. Equivalently the markers
are the $P_j$ for signed $j$ with $\{(2j-1)\alpha\}<1/2$,
apart from finite exceptions. Indeed the argument changes sign
under $j\mapsto1-j$. For $|j|\le q^{3C+1}$ replacing $\alpha$
by $p/q$ preserves every decision, since the odd numerator
$(2j-1)p$ stays at least one unit from every multiple of $q/2$.
This range contains all markers in the proposed window.

For the rational rule use the positive variable $k=|6j-1|$,
so $P_j=(k^2-1)/24$. For each $k$ coprime to six choose the
unique sign $\sigma$ with $\sigma k\equiv-1\bmod6$ and use
$j=(\sigma k+1)/6$. Its class modulo $q$ depends only on
$k\bmod 24q$ and is invariant under negating $k$, since the sign
then reverses too. The rational rule thus gives an **even** mask
on this new variable, zero on $k$ not coprime to six.
Use (2) with scale $1/24$, $M=24q$, $D=24$ and
$u_h=-(h^2\bmod24)$. This contradicts the uniform estimate.

For the interval with quadratic irrational endpoints, every
rational of denominator $q$ has distance $\gg q^{-2}$ from
either endpoint by clearing the quadratic equation. The same
replacement therefore preserves the decisions and gives the
same even-mask construction without a restriction on $q$.

For the two remaining laws again there is no restriction on $q$.
For $q^2\le j\le q^{3C+1}$ we have
$|\delta|j^2<1/(2q)$. Hence the one-sided test in (1) is
exactly $\mathbf1_{q\mid j,\ \delta>0}$. Also
$$
 \lfloor\alpha j^2\rfloor=\lfloor pj^2/q\rfloor
                -\mathbf1_{q\mid j^2,\ \delta<0}.
$$
These are even corrections modulo $q$. Taking $M=D=q$ in (2)
gives the forbidden window, since both clocks have all indices
meeting $[n,n^C]$ within the displayed range of $j$. For the
last example take $\delta<0$. The one-sided test vanishes
throughout this same range, so all pentagonal partners are
present. Their union has positions $(k^2-1)/24$ for positive
$k\equiv\pm1\bmod6$ apart from the zero term, covered by
$p=1,q=M=D=24,u_h=-1$ on the active classes and, for example,
$u_h=-(h^2\bmod24)$ elsewhere. This proves both exclusions.
