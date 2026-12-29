# Almost the entire degree survives reciprocal cancellation

**Label — proof sketch.** This strengthens the [half-degree conclusion](20261229-window-measure.md#at-least-half-the-degree-survives-reciprocal-cancellation)
at the cost of a larger exceptional set. Use only
[interval rank](20261227-interval-rank.md). No Mahler measure input
is needed here.

Fix a base $b\ge2$ and let $a_j$ be the zero-based fractional
digits of $\pi$, or any **fixed** integer affine recoding with
nonzero slope. Fix $C>0$ and $0<\epsilon<1$. Uniformly for each
fixed choice of start $0\le s\le CN$, let
$$
    P_n(X)=\sum_{j=0}^{n-1}a_{s+j}X^j,\qquad
    P_n^*(X)=X^{n-1}P_n(X^{-1}).
$$
Among $N\le n\le2N$ with $P_n(0)a_{s+n-1}\ne0$, only
$O_\epsilon(N^{1-\delta})$ can satisfy
$$
               \deg\gcd(P_n,P_n^*)\ge\epsilon N                 \tag{1}
$$
for some $\delta=\delta(\epsilon)>0$ and all sufficiently large $N$.
In fact each interval of $N^\delta$ consecutive lengths contains
only $O_\epsilon(1)$ such exceptions. Thus outside a set of lengths
of natural density zero the polynomial of the first $n$ digits
**increased by one apiece** has $n-o(n)$ roots off the unit circle,
counted with multiplicities. More generally the degree after
removing all reciprocal factors and reciprocal pairs is $n-o(n)$.
The density statement follows by letting $\epsilon$ decrease slowly
over dyadic ranges. For raw digits the bound counts lengths ending
in a nonzero digit after fixing a nonzero start. No density estimate
for these lengths is assumed.

## A polynomial constraint on the reversed digits

Choose fixed integers $d,k$ with $4d<k\epsilon$ and
$k<(d+1)^2$, for example $d=\lceil6/\epsilon\rceil$ and
$k=d^2$. Suppose $k$ distinct lengths satisfy (1) in a span at
most $H=\lceil N^\delta\rceil$, where $\delta<1$ will be small.
Write $L$ for the least length, $P=P_L$, $R=P_L^*$ and
$P_{L+e_i}=P+X^L Q_i$ with $0\le e_i\le H$. Then $\deg Q_i<H$
and $Q_i$ are distinct by the endpoint hypothesis. Write
$J_i=X^{-1}Q_i(X^{-1})$. Modulo the corresponding gcd $G_i$,
inverting $X$ since $P(0)\ne0$, we have
$$
               X^{-L}P=-Q_i,\qquad R=-J_i.
$$
The second identity follows by reversing the longer polynomial
and dividing by $X^{e_i}$. Each pairwise gcd of $G_i,G_j$ divides
$Q_i-Q_j$, so their lcm has degree at least
$k\epsilon N-\binom k2 H$. This follows prime by prime, including
multiplicities.

Over $\mathbb Q(X)$ choose a nonzero polynomial
$F(U,V)=\sum_{0\le a,b\le d}c_{ab}(X)U^aV^b$ vanishing on the
$k$ points $(-Q_i,-J_i)$. Its coefficients may be taken in
$\mathbb Z[X]$ with degree $O_d(H)$ and coefficient sum in absolute
value $O_{d,b,A,B}(H^{O_d(1)})$, writing $A,B$ for the fixed
affine recoding constants. Indeed multiply the evaluation
matrix by $X^{dH}$ to clear negative powers, select a maximal nonzero minor and
express one extra column using signed minors. The matrix size is
fixed and the polynomial coefficient sum norm is submultiplicative.

Now $X^{dL}F(X^{-L}P,R)$ is a polynomial of degree at most
$2dL+O_d(H)\le4dN+o(N)$. The lcm divides this polynomial and
forces it to vanish identically. Let $a_0$ be the largest $U$
degree actually used. Clear with $X^{a_0L}$ instead and reduce
modulo $X^L$. Since $P(0)\ne0$ this gives
$$
                 B(X,R)\equiv0\pmod{X^L},\qquad
        B(X,V)=\sum_b c_{a_0b}(X)V^b\ne0.                    \tag{2}
$$

## A small differential equation to finite precision

Here is the detail needed for repeated roots of $B$. In the list
$B,\partial_V B,\ldots,\partial_V^{\deg_V B} B$ evaluate at $V=R$
and take orders at zero, truncated above by $L$. The first is $L$
and the last is $O_d(H)$. In particular $\deg_V B\ge1$. For any
fixed $K>1$ there is a consecutive pair, say $G,G_V$, with
orders $u,v$ satisfying $u\ge L/K^d$ and $v<u/K$,
by taking the first drop by more than $K$. Write $g=G_V$.

We construct a nonzero linear differential operator
$\sum_{j=0}^{d} C_j(X)\partial_X^j$ with polynomial coefficients
of degree $O_d(H)$ and coefficient sum norm $O_{d,b,A,B}(H^{O_d(1)})$
such that
$$
           \sum_j C_j R^{(j)}\equiv0\pmod{X^{\lfloor c_dN\rfloor}}
                                                                  \tag{3}
$$
for some $c_d>0$. All constants in the construction before choosing
$K$ are uniform over $G$.

Use the derivation
$\mathcal D=\partial_X-(G_X/g)\partial_V$ of $\mathbb Q(X,V)$.
Write $\mathcal D^j V=N_j/g^{e_j}$, where $e_0=0$,
$N_0=V$, $e_{j+1}=e_j+2$. The numerators are integral polynomials
by the quotient rule, with $V$-degrees bounded in terms of $d$ and
the preceding size bounds in $X$. For each $j\le d$,
$$
   \operatorname{ord}_0\left(
       R^{(j)}-\frac{N_j(X,R)}{g(X,R)^{e_j}}\right)
                       \ge u-O_d(1)(v+1).
$$
Indeed the chain rule on $G(X,R)$ gives
$\operatorname{ord}_0(R'+G_X(X,R)/g(X,R))\ge u-1-v$.
At each subsequent differentiation the existing error loses at
most one order and the extra chain-rule term is the first error
times $(\partial_V\mathcal D^j V)(X,R)$, of order at least
$-(e_j+1)v$. All are Laurent series since $v$ is finite.

Take $E=2d$. The $d+1$ polynomials $g^{E-e_j}N_j$ are linearly
dependent modulo $G$ over $\mathbb Q(X)$ because $\deg_VG\le d$.
Choose nonzero list $(C_j)$ with
$$
            \sum C_j g^{E-e_j}N_j=G\,T,\qquad T\in\mathbb Z[X,V].
$$
All bounds on degrees and norms persist. Indeed include the
coefficients of $T$ in the linear system, with $V$-degree bounded
by the largest numerator degree after the common multiplication,
and again use signed minors in fixed dimension. A nonzero
solution cannot have all $C_j=0$. Evaluating at $R$ and using
the error bounds now gives order at least $u-O_d(1)(v+1)$ for
the left side of (3) after removing $g(X,R)^E$. Fix $K$ larger
than twice the implicit constant. This proves (3) with fixed
positive $c_d$, decreased if necessary to be below $1/2$.

## Using the integer alphabet

Write $j_*$ for the largest index with $C_{j_*}\ne0$.
At each integral $m$ in $[c_dN/3,2c_dN/3]$, the coefficient
identity (3) is
$$
   0=\sum_{j,i} C_{j,i}\,(m-i+j)^{\underline j} R_{m-i+j}
     =m^{j_*}\sum_i C_{j_*,i}R_{m-i+j_*}
       +O_{d,b,A,B}\big(H^{O_d(1)}m^{j_*-1}\big).
$$
Here $C_{j,i}=[X^i]C_j$, $R_l=[X^l]R$ and the falling factorial
has leading coefficient one. Every index is in range for large
$N$. If $j_*=0$ there is no error. Choose $\delta>0$ so small
in terms of $d$ that the error is $o(m^{j_*})$.
The leading sum is integral and therefore vanishes throughout
this interval. Reversing the indexing gives a nonzero constant
coefficient relation of width $O_d(H)+1=o(N)$ on a proportional
interval of the original stream, contradicting interval rank.
This proves the exceptional count for (1).

The last two steps also give a separate conclusion on the actual
digits in reverse. For each fixed $d\ge1$ there is $\sigma_d>0$
such that **every** reversed length-$N$ digit window starting
in $[0,CN]$, with polynomial $R$, avoids
$$
              B(X,R)\equiv0\pmod{X^N}
$$
for every nonzero $B\in\mathbb Z[X,V]$ of $V$-degree at most $d$
and $X$-degree and absolute coefficient sum both at most $N^{\sigma_d}$.
Just start at (2) with $H=\lceil N^{\sigma_d}\rceil$. No endpoint
condition is needed for this part. The same holds in forward order.
For both conclusions the same argument applies to the fractional
digits of $1/\pi$ with the corresponding interval rank input.

The argument does not bound
Mahler measure below on the remaining exceptional windows or
force any particular digit.
