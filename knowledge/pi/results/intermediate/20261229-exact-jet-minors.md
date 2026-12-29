# Large minors with the exact centre evaluations

**Label** — proof sketch. Use the parameters and retained rows of
[jet denominators](20261229-jet-denominators.md), including
$K^2\theta^m\sim1/2$. Write $W_i=w_i/\theta$,
$T_i=\lceil W_i\rceil$, $c_i=2\mathrm i p_i/q_i$,
$G_i=\sum_{1\le l<T_i}t^l/l$ and $H_i=G_i(1)$.
Evaluate the actual column polynomials at
$$
 Y=(1-t)^{-1},\qquad X_i=jc_i+G_i(t)+u_i .
$$
This specifies the basis of the retained jet space. First substitute $t/(1-t)$ in the original series,
then translate each $u_i$ to remove the tail of $-\log(1-t)$
from degree $T_i$ onward. Replacing a factor $u_i$ by such a tail
adds at least $W_i$ to the order in $t$, so the retained coefficients
depend only on retained coefficients. These operations are unipotent,
so full minors agree. Subminors can depend on this choice.

There is a common subset of $n\ge K^{-4-o_d(1)}M$ rows, using **all**
$K$ centres and with $\sum s=(1+o_d(1))nH/(m+2)$, on which the common
denominator away from 10 of the actual monomial minors has logarithm
at least
$$
 (1-o_d(1)-o_H(1))\,\frac{1-\theta}{\theta}\, nH.              \tag{1}
$$
This is twice the proposed per-row budget. One determinant on these
same rows already attains (1) if each column may be an integer
polynomial of the original weighted degree, with at most $m-1$
monomials and coefficients at most $\lceil nH\rceil$. The proof
allows finite prime factors in the $q_i$ beyond 10 coming from any
fixed multiplier, including $999999$. It needs only $c_1\ne0$,
$\log(2+|p_1|)=O(w_1)$ and the stated denominator supports. In
particular signs, sparseness and all correlations between the
actual centres remain unrestricted.

The two limitations are essential. The rows have small density and
the polynomial statement allows column combinations. The denominator question for a favorable full-row minor remains open.

## Rows and the available columns

Take $S=H/(m+2)$, $\xi=d^{-1/2}$,
$L=\lfloor S/K\rfloor$, $B=\lfloor \xi S/(K W_1)\rfloor$,
and for $2\le i\le m$ take
$$
 A_i=\lfloor (1-\theta)S/w_i\rfloor,\qquad
 B_i=\lfloor(1-2\xi)S/W_i\rfloor .
$$
Use all centres $0\le j<K$, orders $\lceil S\rceil\le s<\lceil S\rceil+L$
and $0\le\beta_1<B$. Choose the remaining vector $b=(\beta_2,\ldots,\beta_m)$
from $\sum_{i\ge2}W_i\beta_i\le H-4S$, keeping in each coordinate $i$
only $B_i$ consecutive residues modulo $B_i+A_i$. Choose cyclic offsets
by averaging to keep a fraction at least $\prod_{i\ge2} B_i/(B_i+A_i)$.
On each coordinate line the surviving indices lie in runs of length
at most $B_i$, separated by at least $A_i$ deleted indices.

All rows fit. Before the residue restriction, the row count is
$KLB$ times the lattice count in the displayed $(m-1)$-simplex.
Dividing by $M\sim K H^{m+1}/((m+1)!\prod W_i)$ gives
$\sim e^{-4}\xi/K^2$ in the successive limits
$H\to\infty$ then $d\to\infty$. The negative logarithm of the retained
fraction is at most
$(1+O(\xi))m(1-\theta)/\theta+o_H(1)=(2+o_d(1))\log K+o_H(1)$,
as required.

For every surviving $b$, $0\le a<KB$ and $1\le h\le L$ make a
column slot with the following $m-1$ monomial choices
$$
              Y^h X_1^a X_i^{A_i}\prod_{k\ge2}X_k^{\beta_k},
              \qquad 2\le i\le m .
$$
Their weighted degrees are at most $H$ by the margins. For a fixed
choice of $i$ throughout, all chosen monomials are distinct.

## Exact factorization at one prime shell

Fix $i$ and use that one choice throughout. In each nonzero determinant
term all coordinates $k\ne1,i$ must match individually, since their
exponents can only decrease and the totals agree. Along the remaining
$i$ line no earlier run can map to a later run by the deleted gaps.
Thus the determinant factors into blocks for each run. Write a run
as $r,\ldots,r+D-1$. Inside this block the polynomial in $t$ left
after extracting $u^\beta$ and removing $Y^h$ has degree at most
$$
           KBW_1+(A_i+B_i)W_i < S
$$
for large $d,H$. If $P$ has degree below $S$, the coefficient
$[t^s]\,(1-t)^{-h}P(t)$ is polynomial in $s$ of degree at most $h-1$
with leading coefficient $P(1)/(h-1)!$ throughout our orders.
Replace the $L$ consecutive order rows at each fixed $j,\beta$ by
successive forward differences at the first order. This change has
determinant one and gives block triangularity in $h$. Each diagonal
block is precisely evaluation at $t=1$ after removing $Y^h$.

Write $z_{jk}=jc_k+H_k$. Within such a block the coordinate $i$
matrix for each fixed $j$ is
$$
 Q_j=\left[\binom{r+A_i+v}{r+u} z_{ji}^{A_i+v-u}\right]_{0\le u,v<D},
$$
where terms with negative exponent are zero. Its determinant is
$D_r z_{ji}^{D A_i}$ with $D_r$ the determinant of the binomials.
In fact
$$
 D_r=\prod_{v=0}^{D-1}
       \frac{(r+A_i+v)!\,v!}{(r+v)!\,(A_i+v)!}.
$$
Factor the column factorials and row factorials and apply the
Vandermonde formula to the falling factorial polynomials at
$A_i+v$. In particular $0\le v_p(D_r)=O(D\log(2H))$ by the
factorial digit formula, since the linear terms cancel.

After the $Q_j$ factors the remaining map is $D$ copies of the
one-variable Hermite evaluation of powers $0,\ldots,KB-1$ at the
$K$ points $z_{j1}$ with Taylor orders $0,\ldots,B-1$. Indeed the
coordinate $i$ map at a given centre is the same at every order of
coordinate 1, so it acts after this evaluation. Its confluent
Vandermonde determinant is
$\prod_{j<j'}((j'-j)c_1)^{B^2}$, by taking successive normalized
Taylor coefficients of an ordinary Vandermonde.

Fix $0<e<1/10$ and a prime $eW_i<p<(1-e)W_i$.
These shells are disjoint at large $d$. For every $j$ the valuation
at any prime over $p$ of $z_{ji}$ equals $-1$. Indeed $p^2>T_i$
and $pH_i$ reduces to $\sum_{l=1}^{\lfloor(T_i-1)/p\rfloor}1/l$,
one of finitely many nonzero rationals for fixed $e$.
The $jc_i$ are integral there. Consequently this determinant has
pole order at least $nA_i$ less the two displayed determinant costs.

The binomial costs over all runs are $O(n\log(2H))$ per prime,
negligible after $H\to\infty$ at fixed tuple. The differences
$j'-j$ are prime to all shell primes. The total weighted cost of
$c_1$ across all shells is at most $O(nKBw_1)=O(n\xi S)$ since the
exponent at each shell is $n(K-1)B/2$ and $\log(2+|p_1|)=O(w_1)$.
By the prime number theorem the sum of $\log p$ on shell $i$ is
$(1-2e+o_d(1))W_i$. Now
$\sum_{i\ge2} A_i W_i\sim H(1-\theta)/\theta$ in the successive
limits. Letting $e$ decrease proves (1).

## One set of polynomial columns

In each slot choose a linear combination of its options with independent
uniform integer coefficients from $[0,\lceil nH\rceil]$. For each
shell prime fix one prime above it with valuation normalized by
$v_p(p)=1$. The determinant polynomial has a coefficient for the
choice everywhere of that shell's index $i$, exactly the determinant
just evaluated. Hence its minimum coefficient valuation is no greater.
Expose the slots one at a time as in the
[relaxation argument](20261229-jet-relaxations.md). At each step a
coefficient attaining the old minimum gives a linear form with a
unit coefficient after normalization. The probability of an increase
by at least $k$ is at most $p^{-k}+1/\lceil nH\rceil$ by fixing all
but one entry. Initially the minimum is at least $-nH$ by Taylor
order. Capping the valuation at zero, expected loss per slot is at
most $1+1/(p-1)$. The shell set is fixed before $H\to\infty$, so
the total expected logarithmic loss is $o_H(nH)$. A nonzero
realization gives the claimed determinant.
