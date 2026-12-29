# Nine representations force polynomially repeated short distances

**Label — proof sketch.** Assume simultaneous two-digit tails of
$\pi,1/\pi$ with the marker choices in
[singular limits](20261229-singular-limits.md), including the
endpoint option. Let $A,B$ be the marker sets beyond fixed cutoffs,
$r_n$ the number of ordered representations from $A\times B$.
Suppose eventually $r_n\le9$. Put
$$
 a=A(N),\quad b=B(N),\quad M=\min(a,b),\quad
 H=\lceil N/M\rceil,\quad
 E_S(H)=\#\{x<y\le N:x,y\in S,\ y-x<H\}.
$$
For an absolute $\gamma>0$ and all sufficiently large $N$,
$$
          (a+2E_A(H))(b+2E_B(H))\gg H^2 M^\gamma .            \tag{1}
$$
In particular **at least one stream has a positive distance with
$\gg N^\eta$ occurrences** for an absolute $\eta>0$. If
$M\ge N^{1/3}$, use (1), $ab\asymp N$ and $a+b\ll H$ to give
$\gg M^{\gamma/2}$ occurrences at distance below $H$. Otherwise
the larger count is $\gg N^{2/3}$, so some distance below $N$
occurs $\gg N^{1/3}$ times by averaging. This excludes simultaneous
$N^{o(1)}$ positive difference multiplicities even with no regular
variation of the counts, improving the logarithmic test of
[reciprocal differences](20261229-reciprocal-differences.md)
under the multiplicity hypothesis.

In fact for every $\epsilon>0$ there is $\gamma_\epsilon>0$
such that, at every sufficiently large $N$, at least a fraction
$1-\epsilon$ of **one** marker set through $N$ lies in at most
$O(M^{1-\gamma_\epsilon})$ intervals of length $H$. This is a
power saving at a shrinking relative scale. The stream can vary.

There is a converse with **almost linearly many exceptions**.
Use the [every-position choice](20261229-every-position.md#choosing-the-markers)
when neither digit gap is seven, or take both backgrounds zero
with jumps in $\{1,2,4,5,8\}$. Drop the hypothesis $r_n\le9$. If in both
sets the maximum multiplicity of a positive distance through $X$
is $X^{o(1)}$, then for each $\tau>0$ and all sufficiently large $X$,
$$
                    \sum_{n\le X}(r_n-9)_+^2>X^{1-\tau}.      \tag{3}
$$
In particular, under any fixed multiplicity bound on the sums,
there are $X^{1-o(1)}$ sums through $X$ with ten or more
representations. The same holds for a subpower bound on the sums.

## Quantitative period averaging

Use $P,c$ of [the common period average](20261229-singular-limits.md#the-same-period-average-throughout).
Here $P\le729$ and $c\le9$. With $r_i=0$ at negative indices,
$$
 s_n=\frac1P\sum_{i=0}^{P-1}r_{n-i},\qquad
       \sum_{0\le n\le X}|s_n-c|^2\ll1+A(X)+B(X).             \tag{2}
$$
Indeed, the [trimmed gaps](20261229-reciprocal-matches.md#a-periodic-output-except-near-markers)
have $0<T_j\le1$ after removing a fixed margin on each side.
All full periods inside them have the same mean. The remaining
sites have bounded values and there are $O(1+A(X)+B(X))$ of them.
Changing by any fixed cutoff costs the same order. We have
$A(X)B(X)\asymp X$, whence $A(tN)+B(tN)\ll tH$ for $t\ge1$
by monotonicity of the opposite count.

## Locating pairs from finitely many weighted differences

For each integer $m\ge1$ put $t=e^{-m/N}$ and
$$
 D_m(j)=\frac1P\sum_{i=0}^{P-1}
       \sum_{x\in A,y\in B:\ x-y+i=j} t^{x+y}.
$$
For $m\le\log N$ we have
$$
 \sum_{j\in\mathbb Z} D_m(j)^2\ll N,\qquad
 \sum_{j\in\mathbb Z}|D_m(j+l)-D_m(j)|^2\ll H\quad(|l|\le H).  \tag{4}
$$
Indeed, on the unit circle the generating function of $D_m$
has the same modulus as
$P^{-1}(1+z+\cdots+z^{P-1})\sum_n r_n t^n z^n$, by conjugating
one marker series. Its coefficients on the sum side differ from
$s_n t^n$ by $O((m/N)t^n)$ for $n\ge0$, by bounded multiplicity,
with total squared error $O(m/N)$. By (2) and exponential summation
the squared distance to $c t^n\mathbf1_{n\ge0}$ is $O(H)$.
A translation by $l$ changes this geometric sequence by squared
norm $O(|l|)$, since it has bounded supremum and total variation.
Parseval proves (4).

Fix a small $\delta>0$. Partition the integers $[-N,N]$ into
consecutive bins of $H$ integers (extend the final bin).
For all but $O(\delta N)$ integers $j$ the bin of $j$ has a
single chosen representative $j_0$ satisfying
$$
 D_1(j_0)\le K,\qquad
 |D_m(j)-D_m(j_0)|\le M^{-1/4}\quad (1\le m\le m_0+2R),        \tag{5}
$$
where $K$ is sufficiently large in terms of $\delta$,
$R=\lceil P e^4 K\rceil$ and $m_0=\lceil(\log M)/16\rceil$.
To see this, choose one representative uniformly in each bin.
The expected number of sites lost to the first test is
$O(N/K^2)$ by (4). For any $m$, averaging over all pairs in
each bin costs $H^{-1}\sum_{|l|<H}O(H)=O(H)$ in total squared
differences by (4). Thus the second test loses in expectation
$O((\log M+R)H M^{1/2})=o(N)$ sites. Fix a choice with the stated
loss. Here and below the limiting constants needed in the first
bound of (4) and in $ab\gg N$ can be absolute since bounded early
terms contribute $O(1)$ to that norm and (2) gives
$ab\ge(c-o(1))N$ with $c\ge1/P$.

For a retained $j$ and an actual pair $x,y\le N$ with $x-y=j$,
put $u=e^{-(x+y)/N}\ge e^{-2}$. List the corresponding values
$u_i=e^{-(x'+y')/N}$ from **all** terms of $D_1(j_0)$ with
$x'+y'\le4N$, including shifted terms. There are at most $R$.
Set $Q(X)=\prod_i(X-u_i)^2$. Its coefficient absolute sum is at
most $4^R$. Compare the averages defining $D_{m_0}$ after inserting
$Q$ at each exponential value. Their difference is
$O_R(M^{-1/4})$ by (5). At $j_0$ all listed terms vanish and
the remaining average is at most
$e^{-4(m_0-1)}D_1(j_0)\ll_K M^{-1/4}$. At $j$ all terms are
nonnegative, and the specified pair contributes
$u^{m_0}Q(u)/P$. Thus $Q(u)\ll_R M^{-1/8}$ and the list cannot
be empty. Some $|u-u_i|\ll_R M^{-1/(16R)}$. Taking logarithms,
$$
         |x+y-(x'+y')|\ll_R N M^{-\kappa},\qquad
                              \kappa=1/(16R).
$$

## Counting small squares

The discarded difference sites account for at most
$O(\sqrt\delta N)$ pairs through $N$, by Cauchy and (4), since
each such pair contributes at least $e^{-2}/P$ to $D_1(j)$.
Make this a fraction at most $\epsilon/2$ of $ab$.
For the remaining pairs the difference lies in a bin of width
$H$, and the sum in one of at most $R$ intervals of length
$O_R(NM^{-\kappa})$ per bin. In the fixed grid of squares of
side $H$ the pairs therefore occupy
$O_R(M^{2-\kappa})$ squares. This uses $O(M)$ bins and
$O_R(1+NM^{-\kappa}/H)$ squares per strip in one bin.

With $a_i,b_j$ denoting the marker counts in grid intervals,
Cauchy gives
$$
     (\sum_i a_i^2)(\sum_j b_j^2)\gg_R
                 (ab)^2/M^{2-\kappa}\gg_R H^2 M^\kappa.
$$
This gives (1) with a fixed $\epsilon$, say $1/2$. For the
concentration assertion call an interval light if its count
divided by the total for that set is below $M^{-1+\kappa/4}$.
Within the retained squares, pairs from two light intervals
have total proportion $O_R(M^{-\kappa/2})$. Hence the product
of the light fractions is at most $\epsilon/2+o(1)$.
Apply this with the initial tolerance reduced to $\epsilon^2$
to obtain the assertion for one set.

## Allowing occasional counts above nine

Suppose (3) fails along a sequence, with $0<\tau<1/4$ by
decreasing $\tau$ if necessary. By counting pairs the two marker
counts through $X$ are $O(X^{1/2+o(1)})$. Take
$N=\lfloor X/(20\log X)\rfloor$, now setting
$M=\lfloor N^{\tau/2}\rfloor$, $H=\lceil N/M\rceil$.
Still $ab\gg N$ by the reciprocal marker bound. We claim (4)
holds for these parameters.

In the trimmed gaps the three-adic case has denominator divisible
by $3^4$ and the carries are strictly positive. Indeed the only
negative contributions are bounded linear coefficients at future
markers, negligible compared with the fixed grid spacing after
trimming a sufficiently large margin. For the two-zero option
all positive-index coefficients of the carry series are nonnegative,
with infinitely many positive. Thus in either case the only extra
exception to the period calculation is $T_j>1$. Use a common fixed
cutoff increased as needed. This only decreases the sum in (3)
and preserves the subpower distance bounds. Through $X/2$
the number of such sites is $O(X^{1-\tau})$ since each excess is at
least the fixed grid spacing, and their sum is bounded by geometric
summation of the positive marker terms and $(r_n-9)_+$ through
$X$, with negligible further tails by $r_n\le n$. Use
$(r_n-9)_+\le(r_n-9)_+^2$.

Consequently the squared error in (2) through $X/2$ is
$O(X^{1-\tau})=O(H)$, counting bounded contributions at exceptional
sites and the squared excess everywhere. The terms later than
$X/2$ cost $o(1)$ after exponential weighting, uniformly for
$1\le m\le\log N$, by $r_n\le n$ and the choice of $N$. Also
$\sum r_n^2t^{2n}\ll N$, by splitting into the bounded part and
the excess. Hence replacing $t^n$ by $t^{n-i}$ in the period
average has squared cost $O(m^2/N)$ by Cauchy for the fixed shifts.
This proves (4) exactly as before.

The moment and square arguments use only (4), $M\to\infty$,
$H=\lceil N/M\rceil$ and $ab\gg N$, so (1) follows with these
parameters. But each factor on its left is at most
$H N^{o(1)}$ by the assumed distance multiplicities. This
contradicts the fixed power $M^\gamma$ and proves (3).

The result does not exclude concentrated, highly repetitive marker
models, nor does it settle the digit-gap-seven case.
