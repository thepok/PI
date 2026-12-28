# Integer polynomials in arbitrarily many decimal tails

**Label** — proof sketch. This bounds a method for exploiting the
three-pair hypothesis. It gives no fourth pair for $\pi$.

Write $e_i\in\{0,1\}$ with $e_i e_{i+1}=0$ and
$y_i=\sum_{k\ge i}e_k10^{i-k-1}$. These are the normalized decimal
tails when the only pairs are $aa,ab,ba$, obtained by subtracting
$a/9$ and dividing by $b-a$. For $d\ge1$, let
$P\in\mathbb Z[Y_0,\ldots,Y_m]$ have total degree at most $d$.
Regardless of $m$ or the coefficient heights, either
$$
 P\in(E_i^2-E_i,\ E_i E_{i+1})\qquad(E_i=10Y_i-Y_{i+1}),
$$
where only the displayed generators involving $E_0,\ldots,E_{m-1}$
are used, or there is a legal string with **at most $d$ ones**, all
in positions $0,\ldots,m+d-1$, such that
$$
             |P(y_0,\ldots,y_m)|\ge 10^{-d(5d+7)/2}.             \tag{1}
$$
In the ideal case it vanishes on the whole allowed set. The test
count $d$ is necessary for large $m$ by taking a product of $d$
nonconsecutive $E_i$. The same alternative holds for Gaussian integer
coefficients by treating the two components.

## Denominators after forgetting a prefix

Suppose the value is independent of the first $i$ bits, $0\le i\le m$,
among all legal continuations of a given suffix. On the allowed set
it is then a polynomial of degree at most $d$ in $y_i,\ldots,y_m$
with coefficients in $10^{-3d}\mathbb Z$.

Indeed set the prefix to zero and express subsequent tails via
$v=y_i$ and $e_i,\ldots,e_{m-1}$, using $y_{k+1}=10y_k-e_k$.
The resulting polynomial has only powers of ten as denominators.
For any fixed legal assignment to those bits write the resulting
univariate polynomial as $R(v)$. For every nonnegative integer $A$
whose decimal digits are isolated ones and zeros and whose units
digit is zero, $R(-A)$ is integral. To see this use the length-$i$
prefix coding $A\bmod 10^i$, allowing leading zeros. This prefix
can precede every suffix. Both expressions of the value agree as
polynomials in $v$ since infinitely many legal continuations remain.
At $v=-A$ all the original tails are formal integers starting with
$y_0=(-A+(A\bmod 10^i))/10^i$, proving the claim.

Interpolate using $A_j=\sum_{s\ge0}\operatorname{bit}_s(j)10^{2s+1}$
for $0\le j\le d$, with bit zero the least significant. For either
$p=2$ or $5$,
$$
 v_p(A_j-A_k)=1+2v_2(j-k)\quad(j\ne k).
$$
Hence every interpolation denominator has $p$-valuation at most
$d+2v_2(j!(d-j)!)\le3d$. This proves the claimed bound on the
coefficients of each $R$. Reduce the bit monomials to squarefree
nonconsecutive ones. Their coefficients are integer linear
combinations of the $R$ by inclusion-exclusion on subsets of a legal
support. Substitute $e_j=10y_j-y_{j+1}$ to finish. All substitutions
and reductions preserve the upper bound on total degree.

## Proof of (1)

Suppose all sparse tests are strictly smaller than the right side,
denoted $\delta_d$, with $\delta_0=1$. Induct on $d$. Degree zero
is immediate. Successively forget the bits $i=0,\ldots,m-1$.
Given independence of the first $i$ bits, use the representation
just proved. To compare the two choices of $e_i$ it suffices to
treat $e_{i+1}=0$, so substitute
$$
 y_i=e_i/10+y_{i+2}/100,\qquad y_{i+1}=y_{i+2}/10 .
$$
The difference between the two choices multiplied by $10^{5d}$
is an integer polynomial of degree at most $d-1$ in the tails
starting at $i+2$ and ending at $\max(i+2,m)$. Its sparse tests
are bounded by $2\cdot10^{5d}\delta_d<\delta_{d-1}$, by taking a
zero prefix in the original tests. Their largest allowed bit index
is at most $\max(i+2,m)+d-2\le m+d-1$. Thus the difference
vanishes on all legal strings by induction. Setting the earlier
prefix to zero was always legal, so independence extends to bit $i$.

Finally the value is $R(y_m)$ with denominator dividing $10^{3d}$.
The tests $y_m=0,10^{-1},\ldots,10^{-d}$ all vanish since their
denominators divide $10^{3d+d^2}$ and $\delta_d\le10^{-3d-d^2}$.
This proves vanishing everywhere. The change of variables to
$Y_0,E_0,\ldots,E_{m-1}$ is invertible over the integers. Reducing
bit monomials as before gives a polynomial in $Y_0$ for each legal
prefix. Every such polynomial vanishes at infinitely many points,
so inclusion-exclusion gives membership in the stated ideal.

## Scope

For actual $\pi$, a hypothesized three-pair tail starting at $n$
would have $\{10^{n+j}\pi\}=a/9+(b-a)y_j$ and
$e^{-2\mathrm i(b-a)y_j}=e^{2\mathrm i(\lfloor10^{n+j}\pi\rfloor+a/9)}$.
Thus an approach using the exponential identity and extracting an
integer auxiliary polynomial nonzero modulo the displayed ideal
and uniformly small on the allowed
tails cannot gain arbitrarily high precision at bounded degree by
adding more coordinates, even with arbitrarily large heights.
For rational coefficients with common denominator $Q$ the threshold
in (1) is divided by $Q$. This leaves open estimates valid only on
the actual orbit, or using the phases of its particular prefixes.

For example, in the [independent 11/12 block control](20261227-shifted-blocks.md)
all markers for the digit 2 occupy a single parity class. So
$E_0 E_3$ vanishes at every shift in this tail, although the legal
string with ones at positions 0 and 3 witnesses that this monomial
is outside the ideal. This illustrates the difference between
testing all legal continuations and testing one actual orbit.
