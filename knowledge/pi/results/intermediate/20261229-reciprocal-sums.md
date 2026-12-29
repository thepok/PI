# Repeated sums near the markers of π and its reciprocal

**Label — proof sketch with an exact finite check.** Suppose $\pi$
and $1/\pi$ each have only two recurrent decimal digits. In each
stream choose one of the two as the marker, the other as background.
Use fractional positions starting at one. Discard arbitrary fixed
prefixes and call the two marker sets $A,B$. Write
$$
                  r_n=\#\{(a,b)\in A\times B:a+b=n\}.
$$
Suppose the minimum gap between successive markers in each stream
is eventually at least $g$. Take $M$ from the table.

| Minimum gap $g$ | Required multiplicity $M+1$ | Last search depth |
|---:|---:|---:|
| 1 | 4 | 34 |
| 2 | 5 | 93 |
| 4 | 6 | 144 |
| 11 | 7 | 215 |
| 30 | 8 | 110 |
| 95 | 9 | 196 |

There is a constant $C$ such that **for every sufficiently late
$m\in A\cup B$** some $n$ satisfies
$$
             r_n>M,\qquad |n-m|\le C+2\log_{10} r_n .           \tag{1}
$$
In particular if both streams have just three recurrent pairs,
use the isolated letters as markers and take the second row, by
the [recurrent graph argument](20261229-reciprocal-markers.md).
Arbitrarily far out there must be **five different decompositions
of the same sum**. This applies after any fixed cutoffs. The first
row applies to every choice of one recurrent digit in each of two
two-digit tails, even when both digits can double.

Since $r_n\le n$, these witnesses have $n=m+O(\log m)$.
For fixed $0<\alpha<\beta$, each sufficiently late interval
$[\alpha N,\beta N]$ therefore contains such a sum by the
[proportional-interval property](20261229-reciprocal-markers.md#on-which-scales-must-the-reciprocal-contribute).
More quantitatively, assigning each marker to one witness gives
$$
 \sum_{\substack{n\le N\\r_n>M}} \log(1+r_n)
                        \gg |A\cap[1,N]|+|B\cap[1,N]|.
$$
Indeed only $O(\log N)$ final markers might use sums beyond $N$.
This loss is negligible because each count is $\omega(\log N)$,
by subdividing every large dyadic band into arbitrarily many
fixed proportional intervals. A sum can serve only
$O(1+\log r_n)$ markers by (1).

The [earlier count](20261229-reciprocal-markers.md) bounds a total
over all multiplicities. The local restriction here uses the actual
values $\pi,1/\pi$ in the test. It leaves simultaneous two-digit
tails open.

## Producing a long preceding gap

Suppose (1) fails. For arbitrarily large integers $J$ take a marker
$m>2J$ as late as needed with no witness at $C=J$. Hence
$r_n\le M$ for $|n-m|\le J$, and at larger distances
$r_n\le M+10^{(|n-m|-J)/2}$.

For every fixed $G$ there is a constant $H$ such that $[m-H,m]$
contains a marker $s$ preceded by $G$ positions empty of **both**
marker sets for all sufficiently large $J$. Indeed, take $T>4GM$
fixed members from each stream, all at most $D$. Translating the
$A$ sites in $[m-H,m]$ by the chosen $B$ members gives at most
$M$ representations per site in $[m-H,m+D]$ when $J>H+D$.
The same applies with the sets reversed. Thus the union has at
most $2M(H+D+1)/T$ members in that interval of starts. For large
fixed $H\ge D$ some $G$ consecutive sites are empty. Use the first
subsequent marker, available by $m$.

Take $G=4L+20$ with $L\to\infty$ sufficiently slowly that
$H<J/2$ and $L<J/10$. Take $L$ beyond both fixed cutoffs
and every nonrecurrent digit in either stream.

## Rational phases before the first marker

Write $h,k$ for the respective signed jumps from the background to
the marker, $q=81|hk|$, and
$$
 U=\sum_{a\in A,\,a>L}10^{-a},\qquad V=\sum_{b\in B,\,b>L}10^{-b},
 \qquad \pi=u+hU,\qquad 1/\pi=v+kV .
$$
Here $u,v$ have denominators dividing $9\cdot10^L$ and tend
to $\pi,1/\pi$. The exact identity is
$$
                  UV+(v/k)U+(u/h)V=(1-uv)/(hk).
$$
For each fixed $j\ge0$ multiply by $10^{s-1-j}$. In each of
the three series on the left retain only exponents at least
$s-j$, obtaining
$$
              Z_j+(v/k)X_j+(u/h)Y_j=\theta_j\pmod1,             \tag{2}
$$
where $X_j,Y_j$ have the marker bits from $s-j$ as fractional
digits and $Z_j$ uses the corresponding sum counts with both
summands greater than $L$. These last coefficients may exceed
nine. The earlier product coefficients contribute integers.
All earlier single markers are before $s-G$, so their shifted
integer weights clear the powers of two and five in both
linear coefficients. The right side likewise loses its powers
of two and five. Hence $\theta_j$ has denominator dividing
the largest divisor of $q$ coprime to ten.

Pass to a diagonal subsequence for the phases and all coefficients
at fixed offsets from $s$. The limits in the product series are
digits in $[0,M]$. Indeed the counts after cutting at $L$ cannot
increase, and every fixed offset lies eventually in $[m-J,m+J]$.
For the coefficient at $s-j+i$ with $i\ge0$, the bound
$M+10^{i/2}$ holds for large $J$ since $|s-j-m|<J$.
Thus the series converge to the indicated digit expansions by
geometric domination, even if very large carries occur far ahead.

Use the same notation for the limits. Then $X_j=10^{-j}X_0$,
$Y_j=10^{-j}Y_0$ and $10^j Z_j=Z_0\bmod1$. Hence
$10^j\theta_j=\theta_0\bmod1$. Multiplication by ten permutes the
finite rational grid. For all multiples $j$ of its order,
$\theta_j=\theta_0$. As $j\to\infty$ on these multiples,
$Z_j$ approaches $\theta_0$ modulo one. Since
$0\le Z_j\le M/9<1$ and the digit set is closed in the space of
expansions, the representative $0\le\theta_0<1$ has a decimal
expansion with every digit at most $M$. It is purely periodic,
including the zero case.

## A second restriction from repeating the same prefix

Let $x_i,y_i$ be the marker bits of $X_0,Y_0$ starting at offset
$i=0$. Every pair of length-$p$ prefixes has convolution counts
$$
          \sum_{\substack{0\le i,j<p\\i+j=d}} x_i y_j
                        \le \lfloor M/2\rfloor                 \tag{3}
$$
for all $d$. Indeed, fix one sufficiently late occurrence of the
pair at a selected start $s_1$ and then another at $s_2>s_1+p$,
using convergence of the bits. Take the second index $J$ so large
that $s_1+2p<J/2$. For each contributing pair $(i,j)$, the sum
$s_1+s_2+d$ has the two representations
$(s_1+i,s_2+j)$ and $(s_2+i,s_1+j)$ in the original sets.
These are all distinct. Since $|s_2-m|\le J/2$ for the second
selection, this sum is within $J$ of its marker $m$ and has at
most $M$ representations, proving (3).

## Exact finite exclusion

Consequently for some integer $\ell$ we must have
$$
       \theta_0+\ell=Z_0+\frac{X_0}{k\pi}+\frac{\pi Y_0}{h}.     \tag{4}
$$
The marker streams have gaps at least $g$ and at least one of
their first bits is one. The right side lies strictly between
$-1$ and $2$, so $\ell\in\{-1,0,1\}$.

Run [the integer check](../../../../workflows/experiments/pi_reciprocal_sums.py)
with Python 3. It tests all 324 signed jump pairs, all grid phases
with permitted repeating digits and all three lifts. Use
$S=10^{240}$ and multiply (4) by $Q=qS$. Approximate the
coefficients of the marker streams by
$$
      a=(q/k)\lfloor S/\pi\rfloor,\qquad
      b=(q/h)\lfloor S\pi\rfloor ,
$$
certifying both floors by the alternating sums in Machin's formula.
The total error is at most $(729+729)/9<2000$.

Start with $R=Q(\theta_0+\ell)$. For every admissible next pair
of bits $x,y$ and digit $0\le z\le M$ update
$R\gets10R-ax-by-Qz$. After $n$ steps an actual solution requires
$$
 \frac{\min(a,0)+\min(b,0)}9-2000\cdot10^n
 \le R\le
 \frac{\max(a,0)+\max(b,0)+MQ}9+2000\cdot10^n
$$
by bounding the three remaining tails. The check rounds outwards
and tracks the remaining minimum spacing separately for each
stream. For $M\le5$ it also enforces (3). Pack the two prefixes
as base-512 integers. Multiplication has no carries since every
coefficient is at most the length, below 256. Adding
$255-\lfloor M/2\rfloor$ to each coefficient still causes no
carries and sets bit 8 exactly on the violating coefficients.
When appending two zero bits only the positions shift. For
$M\ge6$ the spacing alone suffices and (3) is omitted.
The check loses all states by the indicated depths. This proves
(1). The depths concern local comparisons in the limiting
argument and do not bound $C$ or the onset of the conclusion.
