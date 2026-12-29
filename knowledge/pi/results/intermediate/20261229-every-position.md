# Eight representations ahead of every position

**Label — proof sketch.** Suppose $\pi$ and $1/\pi$ each have just
two recurrent decimal digits. One can choose one of the two digits
in each stream as a marker so that the following holds, with the
same choice after **arbitrary fixed cutoffs**. Write $A,B$ for the
remaining marker positions, numbered from one, and
$r_n=\#\{(a,b)\in A\times B:a+b=n\}$.

For each fixed $\epsilon>0$ there is $C$ such that **every sufficiently
large integer $m$**, whether a marker or not, has a witness
$$
             n\ge m,\qquad r_n\ge R,\qquad
             n-m\le C+(1+\epsilon)\log_{10} r_n.                 \tag{1}
$$
We may take $R=8$, or $R=9$ if neither digit difference is seven.
In particular (1) holds for the prescribed **isolated** markers in
the three-pair case whenever both loop digits are prime to three.
There is no spacing assumption. The choices in the general result
can differ from the isolated markers.

Consequently, for fixed $0<\alpha<\beta$,
$$
    \sum_{\substack{\alpha X\le n\le\beta X\\r_n\ge R}}
                 \log(1+r_n)\gg_{\alpha,\beta} X .             \tag{2}
$$
Indeed take $m$ in the middle half of the interval. Its witness is
within $O(\log m)$ since $r_n\le n$, and a witness serves only
$O(1+\log r_n)$ positions. Thus if $A(X)B(X)=O(X)$ in the notation
of counting functions, a positive proportion of the positions in
each such interval have at least $R$ representations, by concavity
of $\log(1+r)$. If the $r_n$ are bounded, the set where $r_n\ge R$
has bounded gaps.

More locally, any interval of $W$ consecutive integers in $[X,2X]$
with $W\ge10\log_{10} X$ has the weighted sum in (2) at least
$cW$ for all large $X$. Indeed take $\epsilon=1$ and use the first
half of the interval. Under $A(X)B(X)=O(X)$ this gives at least
$c'W/\log(2+X/W)$ high-count sites. If their number is $K$,
concavity gives $cW\le K\log(1+O(X)/K)$; putting $z=W/K\ge1$
and absorbing $\log z\le cz/2+O_c(1)$ proves the claim.

This complements [the marker-centered bound](20261229-reciprocal-sums.md),
which allows both marker choices independently. The new argument
uses the reciprocal relation and rational carry phases. It applies
to every positive irrational and its reciprocal under the same
alphabet hypothesis. It does not exclude both two-digit tails.

## Choosing the markers

Take a fixed common cutoff $L$ after any exceptional digits and the
requested cutoffs. It suffices to prove (1) after this further
truncation since adding representations only helps. Let $a,b$ be
the background digits and $h,k$ the respective signed jumps to the
markers. Write
$$
 x=\pi=u+hU,\quad y=1/\pi=v+kV,\qquad
 U=\sum_{i\in A}10^{-i},\quad V=\sum_{i\in B}10^{-i}.
$$
Here $u=10^{-L}(\lfloor10^Lx\rfloor+a/9)$, and likewise for $v$.
Use $\nu$ for the exponent of three, with $\nu(0)=+\infty$.

In each stream with a recurrent digit prime to three use any such
digit as background. Then $\nu(u)=-2$. If both digits are divisible
by three but one is interior, use an interior digit. Then
$\nu(u)=-1$ and $3\mid h$. For the alphabet $\{0,9\}$ choose the
endpoint giving $\nu(u)=0$, which is possible since the two bracketed
expressions are consecutive integers. Their residues modulo three
are independent of $L$ once only $0,9$ occur. Thus in each case
$\nu(h)-\nu(u)\ge2$.

If at least one alphabet differs from $\{0,9\}$, then
$\nu(uv)<0$. Consequently
$$
 a_*=-\nu((uv-1)/(hk))
       =\nu(h)-\nu(u)+\nu(k)-\nu(v)\ge4,
$$
and both $v/k,u/h$ have strictly larger valuation than $-a_*$.
If both alphabets are $\{0,9\}$, choose backgrounds instead so that
$uv\not\equiv1\bmod3$. This is possible by the same two choices of
consecutive integers in each stream. Now $a_*=4$ and the strict
inequalities still hold.

## A rational orbit

As in [the normalized carry argument](20261229-reciprocal-differences.md),
set
$$
 f_0=(uv-1)/(hk),\qquad
 f_i=r_i+(v/k)\mathbf1_A(i)+(u/h)\mathbf1_B(i)\quad(i>0),
 \qquad T_j=\sum_{i>j} f_i10^{j-i}=-\sum_{i\le j} f_i10^{j-i}.
$$
The equality is $xy=1$. The last expression gives $\nu(T_j)=-a_*$
exactly, by strict dominance of the constant term. All denominators
divide $81|hk|10^{2L}$. After the first $2L+10$ steps of any
marker-free interval, the reduced denominator is therefore
$q=3^{a_*}7^b$ with $4\le a_*\le8$, $0\le b\le2$. On that interval
$T_{j+1}=10T_j-r_{j+1}$, so the fractional parts run round this
grid without changing denominator.

Every orbit of a reduced fraction on these grids has a fractional
part at least $8/10$, and at least $9/10$ unless $q=567$.
For $a_*\ge6$, a power of ten generates a subgroup of translations
of step at most $1/27$ in the orbit. Indeed take $10^{42}$, which
is one modulo $49$ and has $\nu(10^{42}-1)=3$, then take successive
cubes, raising the valuation by one each time. This gives all the
residues congruent to one modulo $27$ on the $3$-part while fixing
the $7$-part. For $a_*\in\{4,5\}, b=2$ the same conclusion with step at
most $1/21$ follows by combining the subgroup of order three with
that of order seven obtained from $10^{54}$, which is one modulo
$243$ and modulo seven but not modulo $49$. For the last four grids
the exact check is

~~~python
from math import gcd
assert __debug__
for q, period, minimum in [(81, 9, 9), (567, 18, 8),
                           (243, 27, 9), (1701, 54, 9)]:
    assert pow(10, period, q) == 1
    assert min(max(10 * (n * 10**j % q) // q for j in range(period))
               for n in range(1, q) if gcd(n, q) == 1) == minimum
~~~

## Locating the witness

Put $M=R-1$. If (1) fails, there are arbitrarily large integers
$J$ and arbitrarily late positions $m$ with no witness at $C=J$.
Then for $i\ge0$
$$
          r_{m+i}\le M+10^{(i-J)/(1+\epsilon)},
          \qquad r_{m+i}\le M\quad(0\le i\le J).
$$
On a subsequence one can find intervals free of markers in
$[m,m+J/2]$ whose lengths tend to infinity. Indeed, for any fixed
$G$ take $T>4GM$ fixed markers from each set, all at most $D$.
Adding the selected $B$ markers to all $A$ sites in $[m,m+H]$
gives at most $M(H+D+1)$ pairs when $H+D<J$. The same holds
with the roles reversed. Taking $H\ge D$ sufficiently large and
fixed leaves $G$ consecutive empty sites by pigeonholing. Now let
$G$ grow sufficiently slowly with $J$, requiring $H<J/2$.

For every $j$ in the middle third of such a gap,
$$
                     -o(1)\le T_j\le M/9+o(1)
$$
uniformly. The two linear terms have exponentially small tails
there. The extra convolution tail beyond $M/9$ is at most
$10^{-J/(2+2\epsilon)}\sum_{d\ge1}10^{-d\epsilon/(1+\epsilon)}$.
In particular the bound allows unbounded individual carries far to
the right. Since the denominators are bounded and the $3$-part
is nontrivial, $0<T_j<1$ throughout the middle third for large $J$.
This interval eventually includes a whole orbit, yet
$M/9<R/10$ for $R=8,9$. This contradicts the rational orbit bound
and proves (1).


In fact the distance in (1) can be bounded by
$$
      C+\log_{10} r_n+2\log_{10}(1+\log_{10} r_n).
$$
Otherwise use the same contradiction sequence with $C=J$.
Through distance $J$ the original upper bound $M$ holds.
At distance $J+t$, $t\ge1$, if $r=r_{m+J+t}>M$ and
$u=\log_{10}r$, then $u+2\log_{10}(1+u)<t$.
If $u\ge t/2$ this gives $r\le4\cdot10^t/(1+t)^2$.
Otherwise $r<10^{t/2}$ satisfies the same estimate up to an
absolute constant. Thus the new excess carry in the tested gap
is $O(10^{-J/2}\sum_{t\ge1}(1+t)^{-2})=o(1)$ as needed.
