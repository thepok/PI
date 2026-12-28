# Branching at almost every translated lag

**Label** — `proof sketch`. Write $d_i$ for the fractional decimal digits of
$\pi$, starting at zero. Let $N$ be a large positive integer.
Fix any labeling $\psi$ of integer positions
with at most $R$ values. It may depend on the digits and on $N$ but is
the same for all lags tested together. Examples include the word of
length $k$ at that position, and the digits at any $k$ prescribed
offsets from it, with $R=10^k$.

At lag $L$ ask for two starts $i,j$ in $[N,8N)$ such that
$$
 d_i\ne d_j,\qquad
 (d_{i+1},\ldots,d_{i+m})=(d_{j+1},\ldots,d_{j+m}),\qquad
 \psi(i+L)=\psi(j+L).
 \tag{1}
$$
Taking $k=m+1$ consecutive digits gives the good lags of the
[mixed word test](20261228-word-score.md). One may instead use
the $m$ preceding digits on both sides of the comparison. For contexts that reach before zero, give negative positions
any fixed padding. The common values can depend on the lag and the window.

Put $h=\lfloor N/64\rfloor$. For all sufficiently large $N$, each
interval of lags of span at most $h$, **wherever located**, contains
at most
$$
 C(m,R)=10^{m+R10^m}
 \tag{2}
$$
failures of (1). For $m=0$ replace this by the sharp $R-1$ when
$R\le N/(100\log N)$. Thus for fixed parameters the failure count in
any interval of $J$ consecutive lags is $O_{m,R}(1+J/N)$.
The same bounds apply separately to the preceding-digit test.

There is a useful estimate when the word lengths grow. For $J$ lags
in any progression of step $q>0$ the number of failures is at most
$$
 \frac{(q(J-1)+4n)\log R}{\log(n+1)-m\log 10}
 \tag{3}
$$
for every integer $1\le n\le h$ with positive denominator.
For example, take $q=1$, $D=\min(J,N)\to\infty$ and
$n=\lfloor D/\log D\rfloor$. The failure proportion tends to zero
when $m+\log R=o(\log D)$. For the mixed word test at
$m\sim c\log_{10}D$, $0<c<1/2$, the success proportion is at least
$(1-2c)/(1-c)-o(1)$.

For $1\le L\le h$ one can also interchange the original and
translated roles, asking instead for $d_{i+L}\ne d_{j+L}$ while
matching the corresponding context there and $\psi(i)=\psi(j)$.
The four directions together cost at most four times the stated
failure bounds by union, with potentially different witness pairs.
One can require all four tests to have both starts and their
translates in $[N,8N)$. These statements use just the
[published irrationality bound](https://arxiv.org/abs/1912.06345).

## One decoder cannot work at many lags

Use the common interior $I=[a,b)=[N+h,8N-h)$ as the target band.
For the interchanged roles use the same band and lag $-L$.
Periodicity of $[a+h,b-h)$ with period at most $h$ is impossible.
It would give a rational approximation of denominator at most
$10^{N+3h}$ and error at most $10^{-8N+2h}$, contradicting
$8N-2h>7.104(N+3h)$ for large $N$.

Call the chosen $m$-digit context $V_i$. A failure means a function
$F$ exists with $d_i=F(V_i,\psi(i+L))$ on $I$, extending unused
arguments arbitrarily. Fix one such function at each failing lag.
Among lags with the same $F$ let the least and greatest be $u,v$.
For every $y$ in $[a+v,b+u)$ all the starts $y-L$ lie in $I$ and
their label is the same $\psi(y)$.

At the last $y$ in this interval, two equal following contexts force
the corresponding digits equal. Decrement $y$ and repeat, since
the next comparison of contexts now agrees too. The two strings
coincide throughout this interval, giving period equal to the positive
lag difference on $[a+h,b-h)$. For preceding contexts start at the
first $y$ and increment instead. Thus at most $10^m$ lags share
each function, proving (2).

## Entropy of all the decodings together

There are more than $n$ length-$4n$ strings wholly in $I$. Otherwise
among every $n+1$ successive starts two strings agree. For starts
beginning at $z$ this makes $[z+n,z+4n)$ periodic with period at most
$n$. Consecutive cores overlap in $3n-1\ge2n$ digits, so their periodic
extensions agree, as in the [mixed word proof](20261228-word-score.md).
This would give a forbidden period on $[a+h,b-h)$.

Choose a random start $s$ uniformly from one representative of each
of $n+1$ distinct strings. Set $X_r=d_{s+r}$, $Y_y=\psi(s+y)$.
For following contexts put $Z_r=(X_{r+1},\ldots,X_{4n+m-1})$
and $e_r=H(X_r\mid Z_r)$ for $0\le r<4n$, in natural units.
The entropy chain rule gives
$$
 \sum_r e_r\ge\log(n+1)-m\log 10.
$$
If $y-r$ fails, the decoder makes $H(X_r\mid Z_r,Y_y)=0$.
Consequently, for each fixed $y$,
$$
 \sum_{r:\ y-r\ {\rm fails}}e_r
 \le\sum_r I(X_r;Y_y\mid Z_r)
 =I((X_0,\ldots,X_{4n-1});Y_y\mid X_{4n},\ldots,X_{4n+m-1})
 \le\log R .
$$
Only tested lags are counted. The possible $y$ lie in a range of
$q(J-1)+4n$ integers, and each failing lag contributes every $e_r$
exactly once on summing. This proves (3). For preceding contexts
use $Z_r=(X_{-m},\ldots,X_{r-1})$ in the forward chain rule.
No probabilistic assumption on the digits occurs here.

## A sharp bound without neighboring context

Suppose $m=0$ and $R$ distinct failing lags have extremes $u,v$ with
$D=v-u\le h$. As $y$ ranges over $[a+v,b+u)$ the vector
$(d_{y-L})_L$ has at most $R$ different values, one per label.
Its $R$ columns satisfy an affine relation. A maximal nonzero minor
of the matrix augmented by a constant column gives integer coefficients
of size at most $(10R)^R$ by expansion, with a nonzero digit coefficient.

With $E$ the forward shift and $W=b-a-D$, subtract consecutive rows
of this relation. This gives
$$
 (A(E)d)_{a+t}=0\quad(0\le t<W-1)
$$
for a nonzero integer polynomial of degree at most $D+1$, with
coefficients at most $B=2(10R)^R$ in absolute value. Divide out
every factor $X-10$ as in the
[affine-span argument](20261227-common-multiplier.md#affine-span-and-word-counts).
Indeed, for $A=(X-10)P$, division from the constant term keeps
coefficients integral and bounded by $B$. The integers
$z_t=(P(E)d)_{a+t}$ satisfy $z_{t+1}=10z_t$ and
$|z_{W-1}|\le 9(D+2)B<10^{W-1}$. Thus $z_0=0$ and all the
required equations survive.

For the resulting polynomial $A_*$ put $Q=10^a|A_*(10)|$.
The first $W-1$ fractional columns cancel exactly, giving
$$
 10^a\le Q\le10^{1.06N},\qquad
 \|Q\pi\|\le (D+2)B\,10^{-(W-1)}\le10^{-6.9N}
$$
for all large $N$, since $\log_{10}B\le0.01N$ eventually.
This contradicts $\|Q\pi\|>Q^{-6.104}$.

For sharpness let $x=\sum_{j\ge1}10^{-4^j}$, $P=4^j$, $N=3P/2$.
Its irrationality exponent is at most five by truncating at the
first denominator $B=10^{4^t}>4q$, since $B\le(4q)^4$, the tail
is below $2/B^4$ and the truncation is reduced. The only marker in
$[N,8N)$ is at $4P-1$. Translation by $L_0=4^{j+s}-4P$, $s\ge2$,
copies this window exactly, with zero padding of length $N/64$
on both sides. Take $\psi(y)$ to report the offset of a sole one
in the next $R-1$ digits starting at $y$, and a blank otherwise.
Uniformly for $2\le R\le N/(100\log N)$ the $R-1$ lags $L_0-v$, $0\le v\le R-2$,
all fail for large $j$, since $R-2<h$ eventually and the
reported offset tests $d_i$ exactly.

## Both directions many times at a common lag

Fix $0<\alpha<\beta<1$ and fixed $m,R$.
Under the [Anderson band input](20261227-common-multiplier.md#external-input-and-scope),
in $[N^\beta,N)$ **all but $8C(m,R)$ lags** $1\le L\le N^\alpha$
pass all four tests in
$$
 \gg_{\alpha,\beta} G(N),\qquad G(N)=(\log N)^{3/2}/\log\log N
$$
disjoint subintervals each. In each direction a single pair of
distinct target digits and a single common context and label can be
required across $\gg_{\alpha,\beta,m,R} G(N)$ of those intervals,
by pigeonholing the finite list of four witnesses' values.

Indeed take $X=N^{1-\beta}$ in the
[unmarked bands](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier).
This supplies $\gg_\beta G(N)$ disjoint $24U$ intervals inside the
window with every $8U$ piece excluding periods through $K\ge8N^\beta$
and $U\ge20K$. Use the middle $16U$ as $I$. The common overlap in
the decoder proof contains the middle $8U$ and both translates
remain inside the outer interval. Hence at most $4C(m,R)$ lags
per interval fail some direction. Counting failures gives the claim.

The published irrationality estimate alone gives $\gg_{\alpha,\beta}\log N$
disjoint intervals instead by packing $[P,8P)$ with $P$ successive
powers of eight in the window. Both multiplicities are sharp under
the respective controls. The lacunary example above has $O(\log N)$
nonzero digits through $N$. The [sparse tree](20261227-distinct-differences.md)
has $O(G(N))$ while keeping the band's decimal inequalities and
can also retain the [integer Subspace Theorem control](20261227-sparse-subspace.md).
Every disjoint witness needs a nonzero target digit. These examples
do not give the exponential identity used for $\pi$.
