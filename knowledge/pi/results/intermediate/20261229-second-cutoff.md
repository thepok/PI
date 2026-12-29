# The second cutoff for seven Salikhov strings

**Label** — `proof sketch`. Use the notation of
[grid words](20261228-grid-words.md), including the actual rational
sequence $y_n=-a_n/b_n$, any seven distinct fixed shifts $s_i$, their
primitive relation $f$, $F=\sum f_i>0$ and $b_i=f_i/F$ in the definition
of $u_i$. Write $x_p=\{10^p\pi\}$, $p=m_n+d+j$ with $0\le j<J$,
$d\ge0$, $J\to\infty$ and $d+J\le A\log_{10}N$ for **any fixed** $A$.
Take $N\le n<2N$ and the same complete columns as in grid words,
translated by $d$.

* If $10^{d+J}/N^2\to0$, the seven coordinates still have the
  law on $\sum u_i=x_p\bmod1$ of that note, with pointwise
  circular error $O(10^{d+J}/N^2)$ in the sum.
* If $10^d\gg N^2$, the **seven coordinates are jointly uniform**.
  In particular the mean of $e(\sum_i\lfloor10u_i\rfloor/10)$
  tends to zero, even with arbitrary prescribed weights $w_p$ of
  modulus at most one.

Both box laws apply to almost every column and almost every row,
with the row comparison averaged over its positions and optional
weights $w_p$ on both sides. The exceptional set can depend on the
weights. In the first range there is also a result on exactly the
original samples. For **any** integer $N^2\le K\le N^B$ with $B$
fixed, the joint law of $(u,Ku)$ modulo one is the product of the
same fibre law and full uniform measure on seven new coordinates.
This assertion is uniform in the choice of $K$ in the sense that it
holds for every sequence $K=K(N)$, with its own exceptional sets.

For example, let $M_N(A)$ use the one-digit statistic (10) of grid
words with $d=0$ and $J=\lfloor A\log_{10}N\rfloor$. Then
$$
 M_N(A)=\min(1,2/A)M_N(1/20)+o(1).
$$
Indeed discard $o(\log N)$ positions around the transition and
use the two laws. In each initial range of length comparable to
$\log N$, multiplicities give the same unweighted mean of the
fibre integral over $[m_N,m_{2N})$ up to $o(1)$. Thus
$\limsup|M_N(18)|<0.10$ unconditionally by the Fourier series in
grid words, whose absolute coefficient sum is less than $0.892$.
The necessary three-pair threshold shrinks too. This gives no
cancellation at the undilated initial scale beyond that note.

## Why the power is two

Write $P_j(n)$ for the four recurrence coefficients in the
[signed asymptotic](20260906-salikhov-mod5-support.md#signed-asymptotic-for-the-actual-integral).
Let $C,D,E$ be the polynomials in $X$ collecting respectively
$[n^9],[n^8],[n^7]$ in $\sum_j P_j(n)X^j$, and $T=X\partial_X$.
For any fixed $L$ one has
$$
 \pi-y_n=\Re\left( c\lambda^n
    (1+z_1/n+\cdots+z_L/n^L)\right)+O(|\lambda|^n n^{-L-1}),
 \quad c\ne0,\quad z_1=\beta(\alpha)-\beta(\Lambda)\ne0,
$$
where
$$
 \beta(X)=\frac{8E-4TD+3T^2C}{8TC}.
$$
Indeed substituting $\xi^n n^{-1/2}(1+\beta/n+\cdots)$ into
the recurrence at a root $\xi$ of $C$ gives this coefficient
at relative order two since $D(\xi)=TC(\xi)/2$.
Modulo $11$, the numerator and denominator reduced modulo $C$
have respective ascending coefficient vectors $(6,1,9)$ and
$(8,1,3)$, by the displayed recurrence coefficients in the
[checker](../../../../workflows/experiments/salikhov_mod5_support_20260906/linear_2adic.py).
The leading coefficient of $C$ is a unit at 11. Thus the rational
remainders are not proportional. If $\beta$ agreed on two roots,
the $S_3$ action would make it constant on all three, impossible.

For clarity, the formal expansion gives genuine remainders. The next
coefficient of index $k\ge1$ appears with multiplier $-kTC(\xi)$
at relative order $k+1$. Solve up to $k=L$ for each root. In the
companion system scaled by $n^{1/2}$ use columns whose entries are
these three-term solution vectors at $n,n+1,n+2$ divided by
$\xi^n n^{-1/2}$. The change of basis tends to a Vandermonde
matrix. The new system is $\operatorname{diag}(\xi)+O(n^{-L-2})$
by the residual in the recurrence. The invariant graph argument in
the signed asymptotic now works in the norm with weight $n^{L+2}$,
with the same limiting contraction factor. The large mode has
relative error $O(n^{-L-1})$ in its scalar component and
$O(n^{-L-2})$ leakage into the other components. For the small
modes the conjugated product has tail $I+O(n^{-L-1})$ by summation.
The same nonzero leading amplitudes for $I_n,b_n$ therefore give the
expansion by division.

For an integer character $h$ put $R_h(X)=\sum h_i b_i X^{s_i}$.
For fixed $h\ne0$ write the oscillation of $h\cdot u$ after the
common term $R_h(1)10^p\pi$ as
$$
 -10^{d+j-\{n\omega\}}\Re\left(e(n\tau)L_h(n)\right)
       +O_h(10^{d+J}N^{-L-1}),
$$
where $L_h(n)$ is the finite sum obtained by replacing $\lambda^n$
in the expansion by $\lambda^{s_i}$ and $n$ by $n+s_i$ in the
negative powers, then combining with coefficients $h_i b_i$.
Unless $h$ is a multiple of the all-ones vector,
$L_h(n)=cR_h(\lambda)+O(1/n)$ with nonzero leading term. Otherwise
$$
 L_h(n)=-c z_1\lambda R_h'(\lambda)n^{-2}+O(n^{-3}).
$$
Here $R_h'(\lambda)\ne0$. Indeed a repeated root would force
divisibility by $P^2$ for the primitive minimal polynomial $P$
of grid words. Its scaled reduction $5^{-12}P(1+5U)^2$ is $U^{12}$
modulo five. The falling-factorial argument there applies at $d=12$,
since the maximum of $j-v_5(j!)$ for $0\le j<12$ is 9 and its
minimum thereafter is 10. Thus no such multiple has even twelve
or fewer terms. The two expansions for $L_h$ hold with all fixed
derivatives in $n/N$ on compact positive ranges by the finite
rational formulas.

## Oscillations at polynomial frequencies

For every fixed $B_0$ and $T_0\to\infty$ with $T_0\le N^{B_0}$,
uniformly for arcs $I$ and smooth complex functions $g=g_N$ with
modulus bounded away from zero and all fixed derivatives uniformly
bounded on $[1/2,3]$ (including order zero),
$$
 \frac1N\sum_{s=N}^{2N-1}\mathbf1_I(\{s\omega\})
 e\left(T_0 10^{-\{s\omega\}}\Re(e(s\tau)g(s/N))\right)=o(1).
$$
For $T_0\le N^{0.06}$ repeat (2) of grid words, freezing $g$ on
each progression block. This costs $O(T_0^{9.4}/N)$ by its length
bound in the original index. The derivative estimates are unchanged
up to constants. In the small-angular-speed case the discarded
terms now satisfy $|\Re(e(s\tau)g(s/N))|\ll T_0^{-1/4}$, allowing
also for the freezing error. These have density $o(1)$ by dividing
$[1,2]$ into intervals of fixed length at most $\eta$, freezing $g$
again and counting the irrational rotation on each corresponding
interval of indices. The limiting upper density is $O(\eta)$ and
$\eta$ is arbitrary.

For $T_0>N^{0.06}$ use induction in increments of $0.01$ on the
upper exponent. Pigeonholing as in (2) gives $q\le N^{0.02}$
with signed remainders $a,b$ of $q\omega,q\tau$ satisfying
$N^{-0.022}\ll\delta=\max(|a|,|b|)\ll N^{-0.01}$.
For every fixed positive integer $l$ take a difference at step
$lq$. Wraps and indicator changes cost $o(1)$ by irrationality of
$\omega$, and the ends cost $O(lq/N)$. In the new phase use
$T_0\delta$ and
$$
 g_*(v)=\frac{10^{-la}e(lb)g(v+lq/N)-g(v)}{\delta}.
$$
This has the same bounds on a slightly smaller fixed neighborhood
of $[1,2]$, since $|10^{-la}e(lb)-1|\asymp_l\delta$ and
$q/(N\delta)=o(1)$. Only finitely many nested neighborhoods are
needed. The new frequency still tends to infinity and its upper
exponent has dropped by $0.01$ (choose the pigeonhole mesh with
$\lfloor N^{0.01}\rfloor$ parts, allowing fixed constants in the
induction bounds). Hence every such correlation tends to zero.
Average over the first $H$ shifts by $q$ and apply Cauchy. The
limiting squared modulus is at most $1/H$ for each fixed $H$.

## Removing the common phase

Choose $L>A+B+3$. For each nontrivial character to be cancelled,
the amplitude is $S g(n/N)$ with $g$ as above. For $h$ alone
one takes $S=1$ or $N^{-2}$ respectively. In the product assertion
the character is $h+Kk$ with fixed $k\ne0$. If $k$ is nonresonant
use $S=K$. For resonant $k$ use $S=K/N^2$ except for the following
possible issue. If $h$ is nonresonant and $K/N^2$ stays bounded,
the leading expression is a nonzero constant plus a bounded
multiple of $(n/N)^{-2}$. It can be small near one point.
Pass to a subsequence where $K/N^2$ converges, exclude an interval
of arbitrarily small fixed length about that possible zero, enlarging
it by $O(\log N/N)$ to cover both shifted arguments below, and apply the oscillatory estimate on each remaining interval. The
estimate permits interval restrictions in $s/N$ by the same proof.
In every case $10^d S\gg1$.

Repeat the reindexing after (2) of grid words with $p=m_s+d+r$
and $s=n+d_j$, $d_j=\lfloor j/\omega\rfloor$. In the row square
the common factor at lag $l$ and the two weights depend only on
$s,d,r,l$. For two indices $j>j'$ with the same $r$ the indicators
are disjoint if $d_j=d_{j'}$. Otherwise the difference amplitude,
after taking out $S10^{d_j\omega}$, is
$$
 e(-d_j\tau)g((s-d_j)/N)
 -10^{-(d_j-d_{j'})\omega}e(-d_{j'}\tau)g((s-d_{j'})/N).
$$
It still has modulus bounded below, since the two evaluations of
$g$ differ by $O(\log N/N)$ and $10^{-\omega}<1$. Thus each
off-diagonal correlation is $o(1)$ uniformly as $j\to\infty$
by the polynomial frequency estimate at size
$\asymp S10^{d+j}(10^l-1)$, or $\asymp S10^{d+j}$ for columns.
The bounded initial $j$ cost $o(J^2)$ pairs in the inner squares.
Consequently the column mean squares and, by Cauchy at each row
lag, the row mean squares are $o(1)$ after normalization. The
uncancelled characters have the stated fibre phase up to
$O(10^{d+J}/N^2)$ pointwise. Approximation by trigonometric
polynomials gives the box laws since all coordinate marginals of
the comparison measures are uniform. Split complex weights into
four nonnegative parts first.

The first-order rounded control in grid words has only
$O(n^{-2})$ scaled rounding error and no prescribed second
coefficient. To see the limitation even with the new input, replace
$\pi$ by the same square-position real, subtract the **actual**
errors $\pi-y_n$, and round down to $m_n+\lceil(\log_{10}n)^2\rceil$
places. This preserves all expansion orders and both cutoff laws
but the common real still has only three recurrent pairs. It does
not preserve the exact recurrence.
