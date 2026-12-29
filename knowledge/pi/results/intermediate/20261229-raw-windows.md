# Almost all raw π prefixes lose sublinear degree to reciprocal factors

**Label — proof sketch.** Use [interval rank](20261227-interval-rank.md)
and the interpolation step of
[reverse interpolation](20261229-reverse-interpolation.md).
The new step compares two algebraic approximations to reversed
windows. A resultant turns their finite agreement into an exact
algebraic relation. A linear factor would give an ordinary short recurrence.
In higher degree the orders of the two discriminants are incompatible. Neither the size of the
coefficients nor the number of nonzero intervening digits matters.

Fix a base $b\ge2$ and let $d_j$ be the zero-based fractional
digits of $\pi$. For $s\ge0$ put
$$
       P_{s,n}=\sum_{j=0}^{n-1} d_{s+j}X^j .
$$
For every fixed $C,\epsilon>0$, uniformly for $0\le s\le CN$,
all but $o(N)$ lengths $N\le n\le2N$ have **at least
$n-\epsilon N$ roots off the unit circle**, counting
multiplicity. In fact the degree remaining after removing initial
monomials and all reciprocal cancellation is at least this large.
There is **no endpoint restriction**. For $s=0$ the number of
roots off the unit circle is $n-o(n)$ outside a set of lengths of
natural density zero. This follows by letting $\epsilon$ decrease
sufficiently slowly over successive dyadic bands.

The same holds for $1/\pi$ with its interval rank input. One may
use any affine recoding $a_j=A d_j+B$ over $\mathbb C$, $A\ne0$,
common to the lengths being counted but permitted to vary with
$s,N$. Here reciprocal cancellation means removing the gcd with
the **conjugate** reverse. Counts are uniform in $A,B$, while
the exceptional sets may depend on the recoding.
For raw digits simply take $A=1,B=0$.

## Trimming the windows

All runs of any single digit in $[0,(C+2)N)$ have length $o(N)$
uniformly, since a proportional constant interval contradicts the
one-column affine rank statement. Thus after dropping the common
initial zero run of the recoded stream at $s$ and the final zeros
at each length $n$, the remaining window has a common start $s'$
and length $l=l(n)=n-o(N)$ uniformly. For large $N$ it is nonempty.
Write
$$
    P_l=\sum_{j<l}a_{s'+j}X^j,\qquad
    R_l=X^{l-1}\overline{P_l}(X^{-1}),\qquad
    G_l=\gcd(P_l,R_l)
$$
where bars conjugate only coefficients. Both endpoints are nonzero.
Every unit-circle root of $P_l$ is in $G_l$ with its full multiplicity.
For $0<\epsilon<1$ call $n$ bad if
$l-1-\deg G_l<n-\epsilon N$. Then $\deg G_l\ge\epsilon N/2$
for large $N$. We will bound the number of **untrimmed** bad lengths.

## Each tight cluster gives an algebraic approximation

Take $d=\lceil 12/\epsilon\rceil$ and $k=d^2$. Suppose $k$ distinct
trimmed lengths of bad prefixes lie in an interval of span $H=o(N)$,
and let $L$ be their least length. Then there exists a nonzero
$B_L(X,V)\in\mathbb C[X,V]$ with
$$
 \deg_V B_L\le d,\qquad \deg_X B_L=o(N),\qquad
                  B_L(X,R_L)\equiv0\pmod{X^L}.                  \tag{1}
$$
Here are details to cover the larger span and complex coefficients.
Write the lengths as $L+e_i$,
$P_{L+e_i}=P_L+X^LQ_i$ and $J_i=X^{-1}\overline{Q_i}(X^{-1})$.
Modulo $G_{L+e_i}$ the pair $(X^{-L}P_L,R_L)$ equals
$(-Q_i,-J_i)$ because $X$ is invertible there. The $Q_i$
are distinct by the trimmed endpoints. Each pairwise gcd of the
$G_{L+e_i}$ divides the corresponding $Q_i-Q_j$. Their lcm
therefore has degree at least $k\epsilon N/2-\binom{k}{2}H$.

Interpolate a nonzero polynomial $F(X,U,V)$ of degree at most $d$
in each of $U,V$ vanishing on all $(-Q_i,-J_i)$ over
$\mathbb C(X)$. There are $(d+1)^2>k$ monomials. Multiplying
the evaluation matrix by $X^{dH}$ and using signed maximal minors
gives $\deg_X F=O_d(H)$. Thus $X^{dL}F(X,X^{-L}P_L,R_L)$
is a polynomial of degree at most $2dL+o(N)\le4dN+o(N)$,
divisible by the lcm. Since $k\epsilon/2>4d$, it vanishes.
Use the actual $U$-degree in place of $d$ to clear the negative
powers and reduce modulo $X^L$. As $P_L(0)\ne0$, its leading
coefficient in $U$ gives (1).

## Two small clusters cannot be separated

In fact (1) holds with $\deg_X B_L\le C_d H$ for every
$1\le H\le \eta N$, replacing $o(N)$ in the estimates by
$O_d(H)$ and choosing $\eta>0$ small enough. We claim there
are constants $\xi,\eta>0$ such that two clusters of $k$ distinct
bad trimmed lengths, with least lengths $L<M$ and $t=M-L\le\eta N$,
cannot both have span at most $H=\xi t$.

Factor each of $B_L,B_M$ in $\mathbb C[X,V]$.
Each irreducible factor has $X$-degree at most $C_d H$,
by additivity of degree on products. The content in $X$ alone
contributes at most $C_d H$ to the order in (1). Counting
multiplicities there are at most $d$ other factors. Thus
choose a positive-$V$-degree factor $F_i$ for each $i=L,M$
with
$$
          \operatorname{ord}_X F_i(X,R_i)\ge N/(3d).
$$
This includes infinite order. No such factor can be linear in
$V$. Indeed $F_i=A(X)V+B(X)$ would imply a nonzero constant
coefficient recurrence with at most $C_d H+1$ offsets on the
reversed digits from coefficient $\lfloor C_d H\rfloor+1$ to
$\lfloor N/(3d)\rfloor-1$. Undo the conjugation, reversal and
affine recoding to obtain an affine relation on the raw digits.
For $\eta$ small this contradicts interval rank with linear slack.

Write $R_M=Q+X^tR_L$, $\deg Q<t$. Consider
$$
     \operatorname{Res}_V(F_L(X,V), F_M(X,Q+X^t V)).
$$
The Sylvester determinant bounds its $X$-degree by
$2d C_d H+d^2t<N/(3d)$ if nonzero, after reducing $\eta$.
Its polynomial Bézout identity evaluated at $R_L$ shows it
vanishes to order at least $N/(3d)$. It is therefore zero.
Both polynomials are irreducible over $\mathbb C(X)$ since the
substitution is invertible there. They are proportional, with
common $V$-degree $r\ge2$.

Let $\Delta_i$ be the discriminant of the monic associate of
$F_i$ over $\mathbb C(X)$. It is nonzero in characteristic zero.
Its order at zero has magnitude at most $C'_d H$, since the
ordinary discriminant is a polynomial of degree $2r-2$ in
the coefficients and one divides by the leading coefficient to
that same power. But the roots for $M$ are the roots for $L$
multiplied by $X^t$ and translated by $Q$, whence
$$
             \Delta_M = X^{t r(r-1)}\Delta_L .
$$
This is impossible for sufficiently small $\xi$. All constants
are independent of the recoding.

## Counting exceptions with and without trimming

Cover $[N/2,2N]$ by boundedly many intervals of diameter
$\eta N$. In any such interval of diameter $R$ subdivide into
$J\ge8/\xi+8$ equal cells with $J$ fixed. A cell is heavy if
it contains at least $k$ distinct bad trimmed lengths. The heavy
cells have union of diameter at most $R/2$. Otherwise the two
extreme ones provide forbidden clusters with $t\ge R/4$.
Remove the other cells, losing at most $J(k-1)$ distinct
lengths, and continue inside an interval of half the diameter.
If there are no heavy cells we are done.

Stop at diameter $cN/\log N$, with small fixed $c>0$. By
[polynomial recurrence exclusion](20261229-variable-recurrences.md)
only $O_\epsilon(1)$ distinct bad trimmed lengths can remain
there. Apply its polynomial constraint directly to (1) with
$H=cN/\log N$ at scale $L\ge N/2$ and with the conjugated
recoding. Thus the total number of distinct bad trimmed lengths
is $O_\epsilon(1+\log\log N)$.

Let $W$ be one plus the longest zero run of the recoded sequence
in the tested range, so $W=o(N)$ by interval rank. A single
trimmed length accounts for at most $W$ original lengths.
Instead stopping at diameter $W$ leaves a final interval costing
at most $2W+1$ original lengths since their initial trim is
common and their terminal trim is less than $W$. Therefore the
total number of exceptional **original** lengths is
$$
  O_\epsilon\!\left(W\left(1+\min\{\log\log N,\log(N/W)\}\right)\right)
                       =o(N).
$$
This proves the assertion. It leaves individual exceptions possible
and forces no prescribed digit or word.
