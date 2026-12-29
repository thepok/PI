# Decimal words past the approximation scale of the Salikhov grids

**Label** — `proof sketch`. Use the simultaneous test in
[grid rigidity](20261228-grid-rigidity.md). For each large $N$ take
**any** real passing $\max_{N\le n\le20N}\|g_nx/8\|\le N^{-18}$,
with $x\in[3,4]$, and let $r_n$ be the nearest multiple
of eight to $g_nx$ for $N\le n<2N$. Write $y_n=r_n/g_n$.
In particular the test can be run with $x=\pi$.
Let $\Lambda$ be the large real root and $\rho$ the modulus of the
other two roots of $108X^3-2359989X^2+138304X-2048$, and put
$$
 \omega=\log_{10}(\Lambda/\rho)=5.87027448\ldots,\qquad
 m_n=\lfloor\omega n\rfloor.
$$
Read $J$ consecutive fractional digits of $y_n$ and $\pi$ starting
at zero-based position $m_n$, with $J=J(N)\to\infty$ as slowly as
desired and $J\le(\log_{10}N)/20$.

There is also a result **at one absolute decimal position across the
index sequence**. For almost all integers $p\in[m_N+J,m_{2N})$
in the sense of proportion tending to one, consider the $J/\omega+O(1)$
rational strings for $n$ such that $0\le p-m_n<J$. Among these strings,
every word of every length $l\le(1/2-\epsilon)\log_{10} J$ occurs at
$p$ in proportion $(1+o(1))10^{-l}$, for any fixed $0<\epsilon<1/2$.
In particular, at each of these positions the fraction admitted by
**any** of the 90 isolated-digit menus through $l$ digits is
$O(((1+\sqrt5)/20)^l)$ even allowing the menu to vary by string.

For a proportion tending to one of the indices $n$, the $y_n$ words
have uniform frequencies for every fixed block length, simultaneously
for any fixed finite list of lengths. More precisely, for fixed
lengths $a,b$ and words $U,V$ of those lengths, the fraction of these
$J$ starts with $U$ on $y_n$ and $V$ on $\pi$ is
$$
  10^{-a}\,\frac{\#\{0\le j<J:\ V\text{ starts on }\pi
                                  \text{ at }m_n+j\}}J+o(1).
$$
Allowing starts that cross the right boundary costs $O_{a,b}(1/J)$.
In particular the two strings disagree in $(9/10+o(1))J$ positions.
The result holds for the entire tree of passing reals at once.

For a proportion tending to one of the indices $n$, the minimum
number of **deletions** needed on the rational string
to leave a word on two digits with one of them never doubled is
$(17/20+o(1))J$. Allowing also substitutions and insertions, the
minimum number of edits is $(89/110+o(1))J$. One may choose the
menu after seeing the string. These estimates are about the grids
at their actual integer choices, including the ones forced by $\pi$.

The [last section](#six-arbitrary-shifts-and-the-seventh) gives
a sharp distinction for simultaneous readings of several rational
strings. Every six distinct fixed shifts have uniformly distributed
digits in this regime. Seven admit an explicit relation retaining
the decimal phase of $\pi$. We give a test that uses just the first
digit at each position of each of seven transformed rational strings.

## The exact input and its limitation

By grid rigidity $|x-\pi|<10^{-88N}$, and $g_n<10^{4.45n}$. Hence
the nearest multiples of eight are the actual $R_n$ throughout
$[N,2N)$ and $y_n=-a_n/b_n$ in the modified Salikhov notation.
Use the [signed asymptotic](20260906-salikhov-mod5-support.md#signed-asymptotic-for-the-actual-integral),
including its nonzero amplitude, to write
$$
 10^{m_n}(\pi-y_n)=H(n)+O(1/n),\qquad
 H(n)=c\,10^{-\{n\omega\}}\cos(2\pi n\tau+\psi),\qquad c>0.        \tag{1}
$$
Here $\tau=\arg(\alpha)/(2\pi)$ for one small root $\alpha$.
This is the input involving the specific grid and period.
The argument below allows an arbitrary common real in place of
$\pi$ on the left of (1). In particular joint independence here
does **not** imply any digit frequency on that real. The passing
point and its nearest rational grid point need no longer agree where
the uniformity argument starts.

## A uniform oscillatory estimate

The [irrational-phase calculation](20260906-salikhov-mod5-support.md#irrational-phase)
gives $\tau\notin\mathbb Q$. Also $\Lambda/\rho$ cannot have a
positive power rational. Indeed $\Lambda\rho^2=2048/108$, and no
positive power of $\Lambda$ is rational by its conjugates of unequal
moduli. This proves irrationality of $\omega$.
Both numbers are ratios of logarithms of algebraic numbers with
specified branches, using $\alpha/\rho$ and a full turn for $\tau$.
As in [the rotation estimate](20261227-narrow-powers.md#arithmetic-and-a-probability-measure),
these logarithms are integrals of $dz/z$ with algebraic endpoints.
Use the [curve-period irrationality exponent input](https://math.mit.edu/~drew/leopoldt/#CurvePeriodApproximation).
In particular $\|q\omega\|,\|q\tau\|\gg q^{-11/10}$ for $q\ge1$.
No independence between the rotations is required.

Write $e(t)=\exp(2\pi i t)$. Uniformly for intervals $I$ in $[0,1)$,
real $\gamma$, and $2\le T\le N^{1/10}$,
$$
 \left|\frac1N\sum_{s=N}^{2N-1}\mathbf1_I(\{s\omega\})
   e\left(T10^{-\{s\omega\}}\cos(2\pi s\tau+\gamma)\right)\right|
                    \ll T^{-1/4}.                                  \tag{2}
$$
Choose $H_0=\lceil T^2\rceil$. Pigeonholing the rotation pairs gives
$1\le q\le H_0^2$ with signed remainders $q\omega,q\tau$ modulo one
equal to $a\delta,b\delta$, where $\max(|a|,|b|)=1$ and
$H_0^{-11/5}\ll\delta\le H_0^{-1}$. On each progression of step
$q$ take blocks of $M=\lfloor1/\delta\rfloor$ terms.
The omitted parts cost $O(qM/N)=O(T^{8.4}/N)$ in the mean.

On each block use $t=j\delta$, $0\le j<M$, to replace the sum times
$\delta$ by the integral over $[0,M\delta]$, with error
$O(T\delta)$. The interval restriction and wraps cost only boundedly
many cuts. Between cuts the phase before multiplying by $T$ is
$$
          G(t)=10^{-(u+at)}\cos(2\pi bt+v),\qquad 0\le u+at\le1.
$$
Its derivative is the same positive factor times a sinusoid with
amplitude bounded above and away from zero. If $|b|\ge T^{-1/4}$,
the part where $|G'|<T^{-1/2}$ has length $O(T^{-1/2}/|b|)$.
On the rest, split into boundedly many monotonicity intervals for
$G'$ and use integration by parts, at cost $O(T^{-1/2})$.
The number of intervals is bounded because $G''$ is also the
positive factor times a sinusoid of bounded frequency.

If $|b|<T^{-1/4}$, then $|a|=1$. Outside blocks with initial cosine
of modulus $<100T^{-1/4}$ the derivative has modulus
$\gg T^{-1/4}$ throughout, giving the same required estimate.
In every excluded block all cosines have modulus $\le110T^{-1/4}$.
Such terms cost $O(T^{-1/4})$ in the total mean. Indeed, approximate
$\tau$ by a reduced $p/h$ with $h\le\lfloor\sqrt N\rfloor$ and
$|h\tau-p|\le 1/\lfloor\sqrt N\rfloor$. Then $h\gg N^{5/11}$.
Each block of $h$ consecutive terms lies within $O(N^{-1/2})$
of a translated uniform grid. Counting full blocks and allowing
one more gives this estimate since $T\le N^{1/10}$. This proves (2).

## Removing the unknown common digits

For fixed integers $h\ne0,k$, put
$$
 A_n=J^{-1}\sum_{j=0}^{J-1} e\left(10^{m_n+j}(h y_n+k\pi)\right).
$$
We claim $N^{-1}\sum_n|A_n|^2\ll_{h,k}J^{-1/2}$. Replace $y_n$
using (1), at a uniform cost $O_h(10^J/N)$. In the square group
terms by lag $1\le l<J$ and write $D=10^l-1$. The sum off the
diagonal for this lag, before division by $J^2$, is a sum over
$0\le j<J-l$ of the means over $n$ of
$$
 e\left((h+k)D10^{m_n+j}\pi\right)
 e\left(-hD10^jH(n)\right).
$$
For each $j$ change index to $s=n+d_j$, $d_j=\lfloor j/\omega\rfloor$.
Return to $[N,2N)$ at cost $O(J/N)$ per mean. We have
$$
 m_n+j=m_s+r,\qquad
 r=j+\lfloor\{s\omega\}-d_j\omega\rfloor\in\{0,\ldots,6\}.
$$
For fixed $r$ its indicator $I_{j,r}$ is an interval condition on
$\{s\omega\}$. The first factor now depends just on $s,l,r$.
The second factor, including that indicator, is
$$
 Z_{j,r}(s)=I_{j,r}(s)\,
 e\left(-hDc\,10^{r-\{s\omega\}}10^{d_j\omega}
                  \cos(2\pi(s-d_j)\tau+\psi)\right).
$$
For $j>j'$ with the same $d_j=d_{j'}$ the indicators for the same
$r$ are disjoint. Otherwise the cosine difference with its two
amplitudes is a single cosine with amplitude between
$(1-10^{-\omega})10^{d_j\omega}$ and $2\cdot10^{d_j\omega}$.
Thus (2) bounds the mean of $Z_{j,r}\overline{Z_{j',r}}$ in
modulus by $O_h(10^{-(j+l)/4})$. Indeed $T\asymp_h10^{j+l}$,
with fixed constants from $c,\omega$, and the small bounded values
are covered by increasing the constant. The upper cutoff holds
eventually since $j+l<J$.

Consequently $\mathbb E_s|\sum_{j<J-l}Z_{j,r}|^2\ll_h J-l+1$.
Cauchy against the common first factor, followed by summing the
seven $r$ and then all $l$, gives $O_h(J^{3/2})$. The diagonal
adds $J$. This proves the claimed mean square bound.

By Markov's inequality and compactness, outside a proportion tending
to zero the empirical joint laws of the two decimal tails approach
the product of Lebesgue measure and their own second marginals
in the weak topology. To obtain the stated result for half-open
cells even if the second marginal has atoms, repeat the square
argument with an arbitrary bounded function of
$\{10^{m_n+j}\pi\}$ multiplying $e(h10^{m_n+j}y_n)$ in place
of the character with $k$. After expansion at fixed lag the two
additional weights depend only on $s,l,r$, since the later tail
is ten to the power $l$ times the earlier one modulo one.
Thus one may take the indicator of the exact desired second cell.
Approximate the first cell from both sides by continuous functions
and use trigonometric polynomials. This proves the word assertion.

## All words at the same absolute place

For $m_N+J\le p<m_{2N}$ write $E_p=\{n:0\le p-m_n<J\}$.
Then $E_p\subset[N,2N)$ and $|E_p|=J/\omega+O(1)$. For every
integer $1\le h\le J^2$ we have
$$
 \sum_p\left|\sum_{n\in E_p}e(h10^p y_n)\right|^2\ll NJ.           \tag{3}
$$
Remove the common phase $e(h10^p\pi)$ and use (1), at cost
$O(J^3 10^J/N)$ per inner sum. Each pair $(n,j)$ with $p=m_n+j$
appears exactly once in the preceding reindexing at $s=n+d_j$
and $p=m_s+r$. Here $N\le s<2N$ since $r\ge0$. Conversely if the
indicator holds and $p$ is in range then $m_{s-d_j}=p-j\ge m_N$,
so there are no extra terms. A given $p$ has at most two such
representations $m_s+r$, since $0\le r\le6$ and successive $m_s$
are spaced at least five apart. Thus the main term in (3) is bounded
by twice the sum over $s,r$ of $|\sum_{0\le j<J}Z_{j,r}(s)|^2$,
now with $D=1$. The same pair estimate applies uniformly as
$T\asymp h10^j$ and $J^2 10^J=o(N^{1/10})$. This proves (3).

For the empirical measure at each $p$ of the points $10^p y_n$
modulo one, (3) gives root mean square $O(J^{-1/2})$ for each
of these Fourier coefficients over $p$. For an interval enlarge
or contract it by $1/J$ on each side and convolve with the uniform
density on $[-1/J,1/J]$, using full or empty intervals as necessary.
These majorants and minorants have integral error $O(1/J)$ and
nonconstant coefficients $O(\min(1/h,J/h^2))$ for $h>0$.
Summing up to $J^2$ by the triangle inequality in mean square and
bounding the rest trivially gives root mean square
$O((\log J)/\sqrt J)$ even for the maximal interval discrepancy,
since the coefficient bounds were uniform in the interval.
This is $o(J^{-1/2+\epsilon})$. Markov gives the simultaneous word
assertion. There are $O(((1+\sqrt5)/2)^l)$ menu words by the
Fibonacci recurrence, proving the bound for the full union.

## Exact editing costs

Uniform fixed-word frequencies give the following simultaneously
for every choice of background $a$ and isolated digit $b\ne a$.
For deletions, retain every $a$ and one $b$ in each gap between
consecutive $a$'s containing a $b$, also at the ends. This is optimal
since each such gap can contribute at most one $b$. There are
$(1/10+o(1))J$ copies of $a$. The number of contributing gaps
up to a bounded endpoint error counts the patterns $a S b$ with $S$
avoiding both letters. Their limiting density is
$\sum_{j\ge0}10^{-2}(8/10)^j=1/20$. Truncation at length $B$
omits at most the starts having $B$ successive digits outside the
two-letter set, of limiting density $(8/10)^B$. This gives
$1-1/10-1/20=17/20$ deleted.

For general edits each outsider needs one operation. In every
maximal run of $b$ of length $l$, the $\lfloor l/2\rfloor$ disjoint
adjacent pairs each require a further insertion, deletion or
substitution. These costs are attained by changing every outsider
and every second $b$ in a run to $a$. The density of the additional
cost is $(1-p)^2\sum_{l\ge1}\lfloor l/2\rfloor p^l=p^2/(1+p)$
with $p=1/10$. Long runs are negligible by first truncating at
$B$ and counting windows $b^B$ on runs of length at least $2B$.
Adding $8/10$ gives $89/110$.

This excludes the full restricted tree, even allowing edits, on the
rational strings **after** $m_n$. No digit restriction imposed on
$\pi$ alone requires its nearest rational to continue shadowing it
there. For a control take $x=3+\sum_{k\ge2}10^{-k^2}$ and round
$x-10^{-m_n}H(n)$ to $m_n+\lceil2\log_{10}n\rceil$ fractional
places. This rational sequence satisfies (1) with $x$ replacing
$\pi$, including the very same leading signed term, so all of the
word and editing conclusions apply, while $x$ has only three recurrent
pairs. These rounded controls do not satisfy the defining simultaneous
grid conditions. The argument proves no fourth recurrent pair of $\pi$.


## Before the approximation scale

**Label** — `proof sketch`. Read the $J$ digits **immediately before**
$m_n$. In this section one may take any $J\to\infty$ with $J=o(N)$.
Let $D_n$ count disagreements between $y_n$ and $\pi$ on these digits,
with the terminating convention at decimal boundaries. Put
$$
   \mathcal P=[m_N,m_{2N}-J)\cap\mathbb Z,\qquad
   \mathcal N_p=\{N\le n<2N:0\le m_n-p-1<J\}.
$$
For $p\in\mathcal P$ there are $J/\omega+O(1)$ such indices.
Let $L_p^0,L_p^9$ be the lengths of the runs of zeros and nines
starting **immediately after** digit $p$ of $\pi$, possibly zero.
Write $u_p=\min(1,L_p^0/J)$ and $v_p=\min(1,L_p^9/J)$.

At **every** $p\in\mathcal P$, take the empirical law over
$n\in\mathcal N_p$ of the integer $\lfloor 10^{p+1}y_n\rfloor$.
Writing $a=\lfloor 10^{p+1}\pi\rfloor$, this law is within
$O_\eta(J^{-1+\eta})$ in total variation of
$$
       (1-(u_p+v_p)/2)\delta_a+(u_p/2)\delta_{a-1}
                                       +(v_p/2)\delta_{a+1}        \tag{4}
$$
for each $0<\eta<1$. Reduction modulo any $10^l$ gives the same
estimate for the last $l$ digits of this prefix.

Let $B_p$ be one minus the largest frequency of any single digit
at $p$ among these rational strings. This statistic needs no digit
of $\pi$. Let $C_l$ be the fraction of $p\in\mathcal P$ for which
the word starting at $p+1$ on $\pi$ is $0^l$ or $9^l$. Then
$$
 \frac1{NJ}\sum_{N\le n<2N}D_n
    =\frac1{|\mathcal P|}\sum_{p\in\mathcal P}B_p
       +O_\eta(J^{-1+\eta}+J/N)
    =\frac1{2J}\sum_{l=1}^J C_l
       +O_\eta(J^{-1+\eta}+J/N).                                  \tag{5}
$$
Thus the average before the cutoff is at most $1/2+o(1)$.
A positive limsup requires, and is implied by, a fixed positive
fraction of these positions followed immediately by at least
$cJ$ zeros or at least $cJ$ nines for some fixed $c>0$ along a subsequence. In particular
this would exclude every three-pair tail whose loop digit is neither
zero nor nine. We have no such lower bound for $\pi$.

### Proof of the prefix law

On any interval of at most $J$ consecutive indices, the number of
visits of $n\tau\bmod1$ to any arc equals length times the number
of indices up to $O_\eta(J^\eta)$. Indeed the irrationality exponent
input above yields $q_{i+1}\ll_\eta q_i^{1+\eta/2}$ for consecutive
convergent denominators. A block of $q_i$ terms differs from a
translated uniform mesh by at most $1/q_{i+1}$ termwise. Greedy
decomposition takes $O_\eta(J^{\eta/2}\log J)$ such blocks, as in
[the rotation bound](20261227-narrow-powers.md#arithmetic-and-a-probability-measure).

Set $h_n=10^{m_n}(\pi-y_n)$, $s=m_n-p-1$ and
$z=\{10^{p+1}\pi\}$. By (1), $|h_n|$ is bounded, and except for
$O_\eta(J^\eta)$ indices of $\mathcal N_p$ it is at least $1/J$
and has the sign of the cosine. Indeed the exceptional arcs have
length $O(1/J)$ since $J=o(N)$. Discard the bounded number of
smallest offsets needed to ensure $10^{-s}|h_n|<1$. The prefix
difference is exactly
$$
       \lfloor10^{p+1}y_n\rfloor-a=\lfloor z-10^{-s}h_n\rfloor .
$$
For positive $h_n$ this is $-1$ when $10^{-s}h_n>z$ and zero otherwise.
Since $10^{-1-L_p^0}\le z\le10^{-L_p^0}$, the condition agrees
with $s\le L_p^0$ except within $O(\log J)$ places of the threshold.
For negative $h_n$ use $1-z$ and $L_p^9$ in the same way, obtaining
$+1$ for the carry when $10^{-s}|h_n|\ge 1-z$, including equality.
The offsets $0\le s\le d$, $s<J$, correspond to a consecutive
interval of $d/\omega+O(1)$ indices for each $0\le d\le J$.
The two signs are balanced up to $O_\eta(J^\eta)$ on each such
interval, proving (4). In particular $u_p v_p=0$ makes the original
digit a mode of the model law. Both its disagreement probability
and one minus the modal mass are $(u_p+v_p)/2$.

Now sum over $p$. At most $O(J^2)$ of the $NJ$ comparisons lie
outside $\mathcal P$, and weighting by $|\mathcal N_p|$ instead
of equal weights costs $O(1/J)$. Summing the indicators for the
first $J$ possible run lengths gives (5) and the limsup criterion.

There is also a signed estimate for the row counts. Write $Z_n,U_n$
for the trailing zero and nine run lengths in the $J$ digits of
$\pi$ before $m_n$, and use $H$ from (1). Then
$$
 \frac1N\sum_{N\le n<2N}
 \left|D_n-\mathbf1_{H(n)>0}Z_n-\mathbf1_{H(n)<0}U_n\right|
                    \ll_\eta J^\eta.                              \tag{6}
$$
Indeed the proof replaced the disagreement at $p$ by the signed
threshold indicators with $O_\eta(J^\eta)$ mistakes per column,
also for the two truncated edge ranges of $p$ since they use shorter
intervals of indices. For fixed $n$, $s\le L_p^0$ requires just
the $s$ digits ending at $m_n-1$ to be zero, so its row count differs
from $Z_n$ by at most one. Likewise for nines. Summation over the
$O(N)$ columns proves (6).

### A two-sided test on the rational strings

If $p,p+1\in\mathcal P$ and $1/8\le B_p\le3/8$, then the
**unique most frequent digit** in the rational sample at $p+1$
is either zero or nine. For all sufficiently large $N$ that digit
begins a run of length at least $J/5$ on $\pi$. Indeed (4) gives
$$
          1/4-o(1)\le u_p+v_p\le3/4+o(1).
$$
Hence at least $J/5$ copies of one endpoint digit begin at $p+1$.
At $p+1$ the corresponding run length after the digit has dropped
by one, so the mass of the original digit is at least $5/8-o(1)$.
In particular, seeing **each** mode in this test arbitrarily late,
even on separate subsequences, would force both kinds of arbitrarily
long runs and hence at least four recurrent pairs. Conversely a run
of either digit ending at position $e$ with length at least $J$ and
$p=e-\lfloor J/2\rfloor$, $p,p+1\in\mathcal P$, gives
$B_p=1/4+o(1)$ and that mode at $p+1$. Here $e$ is the position of
the last copy. Neither type of split is asserted to occur for $\pi$.

### Sharpness for the signed asymptotic

The entire range $[0,1/2]$ in (5) occurs even with the same
frequencies of **all fixed words** on the common real. Take
$J=\lfloor(\log_{10}N)/20\rfloor$. For $0<\theta<\infty$
let $t_1=1$ and set
$$
 r_k=\max\{2,\lfloor\theta\log_{10}(t_k+2)/20\rfloor\},\qquad
 t_{k+1}=t_k+1+r_k,\qquad x=3+\sum_{k\ge1}10^{-t_k}.
$$
For $\theta=0$ or $\infty$ use respectively the square root or
the square of $\log_{10}(t_k+2)$ inside the floor. Every such $x$
has just $00,01,10$ recurrent, has arbitrarily long zero runs and
has limiting frequency one for $0^l$ at every fixed length $l$.
Round $x-10^{-m_n}H(n)$ to $m_n+\lceil2\log_{10}n\rceil$ fractional
places to obtain rational strings satisfying (1) with this same
$H(n)$ and common real $x$. These controls use the asymptotic alone.

A complete zero run of length $r$ contributes
$\sum_{d=1}^r\min(1,d/J)$ to $\sum_p u_p$. The two incomplete
runs cost $o(N)$ and the proportion of marker digits tends to zero.
Since $r_k/J\to\theta$ uniformly for runs meeting the sample,
the limiting disagreement fraction in (5) is
$$
 \begin{cases}
     \theta/4,&0\le\theta\le1,\\
     1/2-1/(4\theta),&1\le\theta\le\infty ,
 \end{cases}
$$
with $1/\infty=0$. Thus the relevant information is the frequency
of constant words on the growing scale. No example here asserts
that a replacement real passes the simultaneous grids.


## Six arbitrary shifts and the seventh

**Label** — `proof sketch`. Return to the range of $J$ following
$m_n$ at the start of this note. Sample the same absolute positions
$p=m_n+j$, $0\le j<J$, on several different rational strings.
Write $x_p=\{10^p\pi\}$ and fix distinct nonnegative shifts $s_i$
and nonzero rational factors $b_i$. Put
$$
      u_i(n,p)=\{10^p b_i y_{n+s_i}\}.
$$
The rows use $N\le n<2N$ and the columns use $m_N+J\le p<m_{2N}$
with $n\in E_p$. Extend $y_n$ by the actual sequence on the bounded
overhang, or discard the last $\max s_i$ rows and their boundary
columns. The grid estimate applies to these extra indices as well.

* For **any six** shifts the six coordinates are jointly uniform in
  almost all rows and almost all columns. One may even count in a
  row with any prescribed weights $w_p$ of modulus at most one,
  including the indicator of an arbitrary event on the digits of
  $\pi$ at $p$. Replace the weighted box frequency (denominator $J$)
  by its volume times the mean weight with additive error $o(1)$.
  The exceptional set can depend on the weight sequence.
* For **any seven** shifts there are nonzero integers $f_i$ of gcd
  one, unique up to sign, found below. Take $F=\sum_i f_i>0$.
  With $b_i=f_i/F$ the law in almost all columns is within $o(1)$
  in box discrepancy of uniform measure on the translated torus
  $$
                          \sum_i u_i=x_p\bmod1.                  \tag{7}
  $$
  In almost all rows use the average of these probabilities over
  the $J$ positions, also valid with prescribed weights on both
  sides. Uniform measure here means six independent uniform
  coordinates with the seventh determined by the displayed sum.
  More strongly, at **every** sampled pair $(n,p)$,
  $$
                  \left\|\sum_i u_i-x_p\right\|\ll 10^J/N.       \tag{8}
  $$
  Thus if each coordinate is read to $l$ places, the circular error
  is at most $7\cdot10^{-l}+O(10^J/N)$. Near a digit boundary this
  need not determine that digit.
* Equivalently, for the seven unscaled coordinates ($b_i=1$) use
  $f\cdot u=Fx_p\bmod1$. With $b_i=1/F$ use $f\cdot u=x_p\bmod1$.
  These laws have uniform projections on **every** six coordinates.
  For example, each character in fewer than seven coordinates is
  nonconstant on the kernel unless it is trivial. The latter scaling
  gives circular error $\|f\|_1 10^{-l}+O(10^J/N)$ with $l$ places.

Here and below “almost all” means a proportion tending to one.
The statement concerns these rational samples. It puts no uniform
law on $x_p$.

### Why the threshold is exactly seven

Set $\lambda=\alpha/\Lambda$. The cubic $\chi$ above is irreducible
modulo 11 and has discriminant $-57(4475640000)^2$. Its Galois group
is $S_3$, so the conjugates of $\lambda$ are the six ordered ratios
of distinct roots. They are distinct in three conjugate pairs of
different moduli. Neither small root is real or purely imaginary.
The primitive minimal polynomial of $\lambda$ with positive sum is
$$
\begin{aligned}
 P(X)={}&884736(X^6+1)-1305581020416(X^5+X)\\
       &+486816128076103415(X^4+X^2)-952981005952091720X^3.
\end{aligned}
$$
This follows by taking the resultant of $\chi(Y),\chi(XY)$ in $Y$
and dividing out $(X-1)^3$ and the signed content. For consecutive
shifts $0,\ldots,6$, use its coefficients in ascending order, so
$F=20648639039843750$.

To check arbitrary gaps, $5^{-6}P(1+5U)$ has integral coefficients
and reduces to $U^6$ modulo five by direct expansion. Hence for
$d=6,7$, the polynomial $P(X)(X-1)^{d-6}$ after the same
substitution and division by $5^d$ reduces to $U^d$. No nonzero
multiple over the rationals can have at most $d$ terms. Indeed,
write a putative multiple as $R(X)=\sum_{i=1}^d a_i X^{s_i}$,
padding with zeros and clearing denominators. Put
$A_j=R^{(j)}(1)=\sum_i a_i(s_i)_{\underline j}$ with falling
factorials. The first $d$ values are not all zero by Vandermonde.
Every later one is an integral combination of these, by reducing
the falling factorial polynomial modulo $\prod_i(X-s_i)$ and
using the monic falling factorial basis. Take
$m=\min_{0\le j<d}v_5(A_j)$. In $R(1+5U)$ the first $d$
coefficients have minimum valuation at most $m+d-2$. All higher
coefficients have valuation at least $m+d-1$, since
$j-v_5(j!)\ge d-1$ for $j\ge d$, by the factorial valuation formula.
After removing the common power of five this has reduction of
degree below $d$, contradicting multiplicativity of primitive
reduction for products.

Consequently any six powers of $\lambda$ are independent over
$\mathbb Q$. Seven admit exactly one primitive relation
$\sum_i f_i\lambda^{s_i}=0$ up to sign, with every coefficient
nonzero. Its sum cannot vanish by the $d=7$ case. This proves
all the algebraic assertions.

### From the oscillation to the joint laws

For the integer character $h$ put $R_h(X)=\sum_i h_i b_i X^{s_i}$.
Equation (1) gives
$$
  h\cdot u\equiv R_h(1)10^p\pi
  - c\,10^{j-\{n\omega\}}\Re\left(e^{i(2\pi n\tau+\psi)}
       R_h(\lambda)\right)
       +O\left(\|h\|_\infty 10^J/N\right)\pmod1.               \tag{9}
$$
The constants may depend on the fixed shifts and factors. This
proves (8). In (7) the resonant characters, those with
$R_h(\lambda)=0$, are exactly $h=k(1,\ldots,1)$. Their values agree
with the corresponding fibre averages $e(kx_p)$ up to the displayed
error in phase. With the other seven-coordinate scalings the resonant
characters are $kf$ and the claim follows in exactly the same way.
Primitivity identifies the kernel by an integral unimodular change
of coordinates.

All other characters have mean zero on the comparison measure.
For $0<\|h\|_\infty\le J^2$ the nonzero amplitude satisfies
$$
           J^{-10}\ll |R_h(\lambda)|\ll J^2.
$$
Indeed clearing fixed denominators makes it algebraically integral
and the other five conjugates have size $O(J^2)$. Repeat (2)–(3)
and the row proof with $c$ multiplied by $|R_h(\lambda)|$,
$\psi$ shifted by its argument, and the common phase in (9).
After expansion of the row square the additional factor
$w_{p+l}\overline{w_p}$ still depends only on the common position
and the lag. The off-diagonal bounds become
$$
    \ll\min(1,(|R_h(\lambda)|10^{j+l})^{-1/4})
$$
for $j>j'$ (set $l=0$ in the column argument). Their sum for
one lag is $O(1+(\log J)^2)$ by splitting at $j=10\log_{10} J$.
The upper cutoff in (2) still holds. Thus the root mean square
errors for individual characters are $O(J^{-1/4})$ for rows and
$O(J^{-1/2})$ for columns, uniformly over the stated frequencies.

For boxes use products of the interval bounds following (3).
The absolute coefficient sums cost $O((\log J)^d)$ for $d$
coordinates and the tail beyond $J^2$ costs $O((\log J)^{d-1}/J)$.
The boundary strips have comparison mass $O_d(1/J)$ since every
coordinate marginal is uniform. For complex weights split into
four nonnegative parts first. Thus even the maximal box discrepancy
has the two root mean square bounds above times $O((\log J)^d)$.
In particular for six coordinates in almost all columns every tuple
of words of **total** length at most $(1/2-\epsilon)\log_{10}J$
has the predicted uniform frequency with relative error $o(1)$.
In almost all unweighted rows use $(1/4-\epsilon)\log_{10}J$.

### A test that reads just one digit on each transformed string

Take shifts $0,\ldots,6$, $b_i=f_i/F$ and
$D_i=\lfloor10u_i\rfloor$. Measure
$$
 M_N=\frac1{NJ}\sum_{N\le n<2N}\sum_{j<J}
                 e\left((D_0+\cdots+D_6)/10\right),
 \qquad J=\max(4,\lfloor(\log_{10}N)/20\rfloor).
$$
Here $0\le j<J$ as above. If $\pi$ has at most three recurrent
pairs then
$$
                     \liminf |M_N|>0.1207 .                      \tag{10}
$$
This restriction uses only the seven rational first digits in each
sample. Every strict subcollection has uniform joint law even under
that same hypothesis.

Indeed the mean under (7) of the displayed character of the digits is
$$
       C\sum_{k\equiv1\bmod10} k^{-7} e(k x_p),\qquad
       C=\left(\frac{10(1-e(-1/10))}{2\pi i}\right)^7.
$$
This follows by computing the Fourier coefficients of
$u\mapsto e(\lfloor10u\rfloor/10)$ on the ten cells and taking its
sevenfold circular convolution. The resulting series converges
absolutely. All terms except $k=1$ before multiplication by $C$
cost at most $2(9^{-7}+9^{-6}/60)<5\cdot10^{-7}$, and
$|C|=(10\sin(\pi/10)/\pi)^7>0.8908$.
The averaged difference between the samples and the fibre means is
$o(1)$ by the fixed box result. Counting each $p$ with multiplicity
$J/\omega+O(1)$ apart from $O(J)$ boundary positions costs
$O(1/J+J/N)$ compared with uniform averaging on $[m_N,m_{2N})$.
The [interval first-harmonic bound](20261228-first-harmonic.md)
gives modulus at least $0.13551-o(1)$ for the latter average of
$e(x_p)$. This proves (10).

**Label** — `conjecture`, calibrated on the finite test below.
For each dyadic $N\ge64$ the seven rational strings give $|M_N|<0.10$.
Infinitely many such bounds suffice for a fourth recurrent pair.
This conjecture can fail at a finite scale even if all words recur
on $\pi$. The estimate on $M_N$ itself remains open.

The signed asymptotic alone cannot prove it. In the rounded
square-position control above, the first harmonic on the common
real tends to one over these intervals because any fixed number
of consecutive digits are all zeros with frequency tending to one.
The same seven-coordinate proof therefore gives
$\liminf |M_N|>0.89$ for that control while all six-coordinate
conclusions still hold.

### Exact finite checks

**Label** — `experiment`. Run
`python workflows/experiments/pi_grid_projection.py` with Python
3.10 or later. The program constructs the polynomial by integer
interpolation of the resultant and certifies the cutoffs by bounding
$10^{2\omega}=108\Lambda^3/2048$ between rationals. It computes
all first digits by signed integer division and bounds the modulus
using the exact cosines at multiples of $2\pi/10$.

| $N$ | $\lfloor10^6\lvert M_N\rvert\rfloor$ | Same statistic after common term replacement |
| ---: | ---: | ---: |
| 64 | 25670 | 800719 |
| 128 | 27251 | 789343 |
| 256 | 36301 | 809198 |
| 512 | 5477 | 812776 |

For the finite control use $K=6244$ fractional places. Round each
$y_n$ down at this precision, subtract a Machin lower bound for
$\pi$ at this scale and add the truncated square-position control.
This retains the actual approximation errors up to the rounding
and enclosure errors. It does not impose the grid equations on
the replacement.

A separate check reads 26 digits of each $u_i$ with $b_i=1/F$,
takes the dot product with $f$ modulo one and compares with a Machin
enclosure for $x_p$. The circular error was below $10^{-6}$ in all
3840 samples. Filtering this prediction to $(0.1231,0.1289)$ and
requiring $u_0<1/2$ gave five hits. The independently certified
three-digit words at zero-based positions $1198,1863,2286,3689,5221$
were respectively $128,128,124,128,126$. Each uses three distinct
digits, so arbitrarily late hits of this kind would already rule out
a two-digit tail. No asymptotic frequency follows from these examples.
