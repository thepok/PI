# Fourier features, word collisions and a sharp exponent for four pairs

**Label** — `proof sketch`. At $N=10^L$ consecutive starts the effective
rank of the first $N$ Fourier features measures the reciprocal collision
probability of length-$L$ words up to absolute factors. Rank above a
Fibonacci threshold arbitrarily late forces four recurrent pairs. Rank
$N^{1-o(1)}$ on a subsequence forces every fixed word to have its uniform
frequency on that subsequence. Both rank hypotheses remain open for $\pi$.

## Features and exact identities

Index the fractional digits of a real $x$ from zero, using the terminating
expansion at decimal endpoints. Write $x_n=\{10^n x\}$ and
$e(t)=\exp(2\pi i t)$. Use all starts $n\in I_N=[N,2N)$, allowing
overlaps and words extending past the last start. For an integer $D\ge1$
define the unit vector and uncentered covariance
$$
 v_D(y)=D^{-1/2}(e(hy))_{0\le h<D},\qquad
 \Sigma_D=\frac1N\sum_{n\in I_N}v_D(x_n)v_D(x_n)^* .
$$
When $D=10^L$, this feature vector is, up to coordinate order,
$\bigotimes_{j=0}^{L-1}v_{10}(x_{n+j})$ at $y=x_n$. Expand $h$ in
base ten to see this. The feature map needs no trained classifier.
For irrational $x$ and $D\ge N$ the ordinary rank is always $N$ by
the Vandermonde determinant. To measure concentration of the spectrum
use $R_D=1/\operatorname{tr}(\Sigma_D^2)$, the reciprocal purity.
Since $\Sigma_D$ is positive with trace one, $1\le R_D\le\min(D,N)$.

Put $M_h=N^{-1}\sum_{n\in I_N}e(hx_n)$. The $(h,k)$ entry of
$\Sigma_D$ is $M_{h-k}/D$. Summing squared moduli along diagonals gives
$$
 R_D=\frac{D}{1+2\sum_{h=1}^{D-1}(1-h/D)|M_h|^2}. \tag{1}
$$
Expanding the trace in samples instead gives
$$
 R_D^{-1}=\frac1{N^2}\sum_{m,n\in I_N}K_D(\|x_m-x_n\|),\qquad
 K_D(t)=\left(\frac{\sin(\pi Dt)}{D\sin(\pi t)}\right)^2 . \tag{2}
$$
Here $\|\cdot\|$ denotes distance to the nearest integer and $K_D(0)=1$.

## Comparison at the decimal scale

Set $D=N=10^L$, $L\ge1$. Let $g_a$ count starts with
$\lfloor D x_n\rfloor=a$, including leading zeros. Put
$C=\sum_a g_a^2$ and $c=C/N^2$. Thus $c$ counts ordered matches
in probability units, including self-matches. We claim
$$
 \frac{1}{4c}\le R_N\le\frac5c . \tag{3}
$$

For each fixed cyclic shift $s$, $\sum_a g_ag_{a+s}\le C$ by
Cauchy–Schwarz. Cells at circular index distance $j\ge2$ are at
least $(j-1)/D$ apart. The bound
$K_D(t)\le\min(1,(2Dt)^{-2})$ follows from the unit vectors and
$\sin(\pi t)\ge2t$ on $[0,1/2]$. Counting both orientations for
positive distances bounds the purity by
$(3+\frac12\sum_{i\ge1}i^{-2})c<4c$. For the reverse inequality,
split each cell in two. At least half the same-cell pairs lie in
the same half, by $u^2+v^2\ge(u+v)^2/2$. For them $Dt\le1/2$,
so $K_D(t)\ge4/\pi^2$. The purity is at least $2c/\pi^2>c/5$.

## A smaller target and its sharp exponent

Let $F_0=0,F_1=1,F_{j+2}=F_{j+1}+F_j$ and
$\varphi=(1+\sqrt5)/2$. If an irrational decimal has at most three
recurrent adjacent pairs, then eventually it uses two digits $a,b$
with no $bb$. Indeed, after removing finitely many transient digits
and pairs, the directed graph is strongly connected. With as many
edges as vertices it would be a cycle, giving eventual periodicity.
Thus two vertices, both crossings and one loop remain. Call the loop
digit $a$.

For every $N=10^L$ beyond this cutoff,
$$
 R_N\le\frac{30}{29}F_{L+3}. \tag{4}
$$
There are at most $F_{L+3}$ possible length-$(L+1)$ words by the
recursion for strings avoiding $bb$. The proportion of pairs agreeing
on these words is at least $1/F_{L+3}$. For each such pair $Nt\le1/10$,
so
$$
 K_N(t)\ge\left(\frac{\sin(\pi Nt)}{\pi Nt}\right)^2
 \ge 1-\frac{\pi^2}{300}>\frac{29}{30}
$$
by the first two sine terms. Thus (4) follows from (2). The bound
only needs the stated language restriction through the extra lookahead
digit for these starts. Violating (4) for arbitrarily large $L$ would
force four recurrent pairs in $\pi$.

### An integer threshold from the order of the digits

In fact $R_N<F_{L+3}$ in the same three-pair tail. For $L\ge2$,
put $m=L+1$, $H=F_{m+2}$, and write $c_w$ for the counts of
admissible $m$-words. In each word let $z_i$ be 1 for the isolated
digit $b$ and 0 otherwise, with positions numbered from one. Set
$$
 p_w=1-\tfrac14(z_1-z_2+z_m-z_{m-1}).
$$
Summing over consecutive starts telescopes twice, so
$\sum_w c_w p_w\ge N-1/2$. By contrast the sum over all admissible
words obeys $\sum_w p_w^2\le15H/16$. For $m=3,4$ the respective sums
are $37/8$ and $15/2$. They obey the Fibonacci recurrence from there.
Indeed, for $A=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$
the number of words with $(z_1,z_2,z_{m-1},z_m)=(i,j,k,l)$ is
$A_{ij}(A^{m-3})_{jk}A_{kl}$, and $A^2=A+I$. Within a single length-$(L+1)$ cell, let $Y=Nx_n$ for a uniform
sample of its starts. Then $Y$ ranges over an interval of length
$1/10$ and has variance at most $1/400$ by comparison to its
midpoint. The Taylor bound above on two independent samples gives
a mean kernel at least
$$
 1-\tfrac{2\pi^2}3\operatorname{Var}(Y)
 \ \ge\ 1-\pi^2/600\ >\ 59/60 .
$$
Thus by Cauchy–Schwarz
$$
 R_N<\frac{60}{59}\frac{15}{16}
       \left(\frac{N}{N-1/2}\right)^2 H < 0.97 H
       \qquad(N\ge100).
$$
For $L=1$, the three counts have sum ten and sum of squares at least
34. The same within-cell average gives $R_N<100\cdot60/(34\cdot59)<3$.
In particular it suffices to attain $R_N\ge F_{L+3}$ for arbitrarily
large $L$. This strengthens the finite threshold without changing
the exponential rate.

### Sharpness

The exponent $\log_{10}\varphi$ in (4) is sharp. There is a single
decimal with no 11 and $R_N\gg\varphi^L$ at every large scale. Fill
each disjoint interval $[N,2N+L)$ with successive independent uniform
binary length-$L$ words avoiding 11, separated by a zero, truncating
the last piece as necessary. Fill the intervening gaps with zeros.
For a prescribed prefix or suffix of length $r$ the probability is at
most $F_{L-r+2}/F_{L+2}\ll\varphi^{-r}$. A sampled length-$L$ word
uses either a whole random word or parts of at most two independent
words and one separator. Hence every atom has mass $O(\varphi^{-L})$.
Pairs of starts at distance at least $2L$ use disjoint random words,
so their match probability is $O(\varphi^{-L})$. The other pairs
number $O(NL)$. Consequently
$$
 \mathbb E C\ll NL+N^2\varphi^{-L}\ll N^2\varphi^{-L}.
$$
Select a realization with at most this expectation in each interval.
Equation (3) gives the desired rank. Unbounded rank excludes eventual
periodicity, so exactly the three allowed pairs recur. This establishes
sharpness of the exponential rate only.

## What near-maximal rank implies

**Label** — `conjecture` for $x=\pi$. There is an unbounded sequence
of $L$ with $\log R_N/\log N\to1$, $N=10^L$.

**Label** — `proof sketch` for the implication. Fix $1\le k\le L$
and $q=\lfloor L/k\rfloor$. Let $p(w)$ be the frequency of a fixed
$k$-word $w$ on $I_N$. With natural logarithms,
$$
 |p(w)-10^{-k}|\le
 \sqrt{\frac{\log(5N/R_N)}{2q}}+\frac{(q-1)k}{2N}. \tag{5}
$$
Choose a start uniformly from $I_N$. The entropy of its length-$L$
word is at least $-\log c\ge\log(R_N/5)$ by Jensen and (3). Split
the word into $q$ disjoint $k$-blocks and a remainder. By entropy
subadditivity the deficits $k\log10-H_j$ of the blocks sum to at
most $\log(5N/R_N)$, since the remainder contributes at most
$(L-qk)\log10$. For block $j$, let $p_j$ be the probability of $w$.
Grouping into $w$ and its complement bounds the deficit below by
the binary relative entropy against $10^{-k}$, hence by
$2(p_j-10^{-k})^2$ (second derivative at least four and minimum zero).
Also $|p_j-p(w)|\le jk/N$ for $0\le j<q$ by shifting the starts.
Averaging and applying Cauchy–Schwarz proves (5).

On the conjectured subsequence the numerator in (5) is $o(L)$.
Every fixed $k$-word then has frequency tending to $10^{-k}$ on
these windows. In particular every prescribed word occurs arbitrarily
late, implying V1 for $\pi$. A direct finite test is also available.
If $w$ is absent at all starts in $[N,2N+L-k)$, the $q$ disjoint
positions above leave at most $N(1-10^{-k})^q$ possible $L$-words.
Equation (3) and Cauchy–Schwarz then give
$R_N\le5N(1-10^{-k})^q$.

The same estimate also controls **relative** errors for growing
word lengths if the rank loss is small enough. Set
$\delta=\log(5N/R_N)/q$ and $r=10^{-k}$. Some block has relative
entropy against uniform at most $\delta$. For that block
$z=|p_j-r|$ satisfies $z^2\le 2\delta(r+z)$, since the binary
relative entropy has second derivative $1/(t(1-t))\ge1/(r+z)$
between $r$ and $p_j$ (use continuity for endpoints). Therefore
$$
 \frac{|p(w)-r|}{r}
 \le\frac{\delta+\sqrt{\delta^2+2\delta r}+L/N}{r}.
$$
For example, if $R_N\ge N/L^B$ on a subsequence for some fixed
$B>0$, then for each $0<\epsilon<1$ the relative error tends to zero
uniformly over all words with $1\le k\le(1-\epsilon)\log_{10}L$
there. Indeed $\delta/r\ll_B(\log L)^2/L^\epsilon$.
No polynomial-loss bound has been proved here for $\pi$.

Two examples distinguish this condition from ordinary coverage and
prefix normality.

* Insert the concatenation of all decimal $j$-words at zero-based
  position $10^{j^2+3}$ for each $j\ge1$, filling gaps by zeros.
  Every word occurs. In $[N,2N+2L)$ the only possible insertion for
  large $L$ begins at $N$ and has length at most $\sqrt L\,10^{\sqrt L}$.
  All but $o(N)$ starts have $2L$ initial zeros, hence $Nx_n\le1/N$.
  Their pair kernels tend uniformly to one and $R_N\to1$.
* At each $N=10^L$ put a cyclic decimal de Bruijn word of order $L$
  followed by its first $L-1$ digits, and fill gaps by zeros. Such a
  cycle comes from an Euler tour on the $(L-1)$-words with $L$-words
  as edges. All $N$ length-$L$ words occur once in $I_N$, so (3)
  gives $R_N\ge N/4$. Yet the zero frequency in the prefix ending
  just before $10N$ is at least $0.8-o(1)$.

## Where the arithmetic input stops

**Label** — `proof sketch` using [Mick Darling, *Linear Forms with
Curve-Period Coefficients and Separation of Digit Blocks*, v1, Theorem B](https://hexagonmath.org/2612.03455v1).
For $x=\pi$, every fixed $\eta>0$ and all $D\ge10^{\eta N}$,
$R_D/N\to1$ uniformly. Indeed, take the repeated coefficient $\pi$,
integer coordinates $10^n,-10^m$ for distinct $n,m\in I_N$, and a
nearest integer $p$ to $(10^n-10^m)\pi$. The form is nonzero and both
coordinates have prime-to-$\{2,5\}$ part one. Its height $H$ satisfies
$10^N\le H\le10^{3N}$ for large $N$. The cited bound with exponent
$\eta/12$ gives $\|x_n-x_m\|>H^{-\eta/12}\ge10^{-\eta N/4}$.
Thus each off-diagonal kernel is at most $10^{\eta N/2}/(4D^2)$.

To isolate the missing estimate, write
$$
 S_N(D)=\frac{2}{N^2}\sum_{1\le h<D}(1-h/D)
 \sum_{\substack{m,n\in I_N\\m\ne n}}
 \cos\!\big(2\pi h(10^n-10^m)x\big).
$$
By (1),
$$
 D/R_D=1+(D-1)/N+S_N(D).
$$
At exponential $D$ the kernel estimate gives
$S_N(D)=-1+1/N+O(10^{-\eta N/2})$. At $D=N$ one needs an upper
bound $2-1/N+S_N(N)\le N^{o(1)}$ along a subsequence for the
conjecture. For the four-pair test it would suffice to get this
quantity at most $N/F_{L+3}$ arbitrarily late. This requires
control of the signed sum after shortening the frequency range.
Taking $\eta$ dependent on $N$ is unjustified.

The loss of scale matters even for the three-pair language. Form a
decimal by independent fair choices of blocks 11 and 12. Almost surely
only 11, 12 and 21 recur. At $D=N$ its length-$L$ support has size
at most $2\cdot2^{\lceil L/2\rceil}$ by the two start parities.
Equation (3) bounds $R_N$ by five times this size. Yet the same
exponential-$D$ rank estimate holds almost surely. With
$r=\lfloor\eta N/4\rfloor$, distance at most $10^{-r}$ forces
agreement of the first $r-1$ digits. There is no wrap, and a first
difference at place $i$ counted from one gives distance at least
$(8/9)10^{-i}$. For $m<n$, reveal the digits before $n$, then
reveal successive digits starting at $n$. Agreement forces each
new random digit to equal an already revealed digit, even for
overlaps. Its probability is at most $2^{-\lfloor(r-1)/2\rfloor}$.
The union bound over $N^2$ pairs is summable in $N$. Borel–Cantelli
and a countable intersection over rational $\eta>0$ give the claim.

The near-maximal effective rank premise excludes every fixed
word-avoider by (5). The exponential-scale separation estimate
still admits the three-pair control.
This comparison supplies no new target-signed estimate for $\pi$
and leaves the closed kernel and unsigned-energy routes unchanged.

## Finite calibration

**Label** — `experiment`. Run both scripts from the repository root
with Python 3.10+ and NumPy.

```text
python workflows/experiments/pi_kernel_audit.py
python workflows/experiments/pi_kernel_tight.py
```

Both check the tracked 4,700,000-digit input by SHA-256. Each row
uses only the digits at indices $[N,2N+L)$. The second script uses
more of the available digits per start. Rank intervals round rational
endpoints outwards to integers.

| $L$ | Distinct words of $\pi$ | $C$ for $\pi$ | $R_N$ for $\pi$, first | $R_N$ for $\pi$, second | $R_N$ for de Bruijn, first |
|---:|---:|---:|---:|---:|---:|
| 1 | 7 | 16 | [5, 8] | [6, 7] | [6, 9] |
| 2 | 61 | 198 | [43, 57] | [49, 50] | [85, 97] |
| 3 | 626 | 2,000 | [435, 571] | [499, 502] | [903, 989] |
| 4 | 6,270 | 20,154 | [4,301, 5,677] | [4,957, 4,978] | [9,178, 9,953] |
| 5 | 63,109 | 200,892 | [43,214, 56,968] | [49,792, 49,993] | [92,207, 99,653] |
| 6 | 632,498 | 1,998,724 | [433,226, 570,438] | [498,756, 500,750] | [924,770, 997,420] |

At $L=6$ these bounds imply $-0.003<S_N(N)<0.005$. At $L=4,5$
the tighter upper endpoint falls below $N/2$. Thus the stronger claim that
$R_N\ge N/2$ holds at **every** scale already fails twice.
The subsequence conjecture remains open.

For the sparse example every tested upper endpoint is below $1.036$.
For a separate finite sample of blocks 11 and 12, the $L=6$ support is
15 and the interval is $[13,16]$. Reproduce it from the script directory
with NumPy 2.5.3.

```python
from pi_kernel_audit import audit, np
d = np.ones(2_000_006, dtype=np.uint8)
d[1::2] += np.random.default_rng(20261227).integers(2, size=len(d)//2, dtype=np.uint8)
audit(d[1_000_000:], 6, "11 or 12")
```

### Why the enclosures work

Use $\operatorname{sinc}(u)=\sin(\pi u)/(\pi u)$, extended by one.
For $0\le t\le1/2$,
$$
 0\le K_D(t)-\operatorname{sinc}(Dt)^2\le D^{-2}.
$$
For $z=\pi t>0$ this follows from
$0\le\csc^2 z-z^{-2}\le1$, using $\sin z\le z$ and $\cot z\le1/z$.
The total error in the unnormalized sum is thus at most one at $D=N$.

Both methods enclose squared sinc on $u=Dt\ge0$ with $|Bu-j|\le1$
for integer grid distances $j$. On $[0,1]$ sinc decreases. Beyond
this first lobe the extrema of $|\sin(\pi u)|$ on the enclosing
interval occur at endpoints, integers or half-integers, all on the
grid because $B$ is even. Bound numerator and denominator separately
there. The codes use Machin's identity with alternating arctangent
series to bound $\pi$, then alternating sine series on $[0,\pi/2]$,
handling $\sin(\pi/2)=1$ exactly.

* The first method uses $B=10$, $K=8$ and rounds outwards to units
  of $10^{-8}$. The length-$(L+1)$ histogram gives ordered pair counts
  by cyclic index distance $j$ up to $BK$, with the diagonal counted
  separately and the antipodal shift counted only once.
* The second uses $B=1000$, $K=150$ and units of $10^{-12}$. For the
  first $N-2$ starts the $L+3$ digits give a lower grid coordinate
  $q_n=\lfloor BD x_n\rfloor$. Sort the coordinates and append a copy
  shifted by $BD$. For each positive index offset below $N-2$ count
  forward gaps up to $\min(BK,BD/2)$. Gaps from each point increase
  weakly with offset, so one may stop when all exceed the limit.
  The two orientations of each unordered pair sum to $BD$ even
  for ties. Double the retained counts except at the antipode.
* Handle the final two starts individually against all earlier ones.
  Padding their available digits with zeros gives lower coordinates
  with uncertainties 10 and 100 grid units, respectively. If the
  later uncertainty is $r$, the error of the difference lies in
  $[-r,r]$ since both individual errors are nonnegative and at most
  $r$. Circular distance is 1-Lipschitz. Thus at observed grid gap
  $j$ the unit envelopes centered at $\max(0,j+i)$ for
  $-(r-1)\le i\le r-1$ cover all possibilities. Take their minimum
  lower and maximum upper bound. These pairs enter in both orders.

For omitted $j>BK$ the coarse length-$L$ cell distance $s$ is at
least $K$, since the lower coordinates still give the exact coarse
cell and $j\le B(s+1)$. There are at most $2C$ ordered pairs per
$s$, with $Dt\ge s-1$. Their total squared sinc is at most
$$
 \frac{2C}{9}\sum_{i\ge K-1}i^{-2}\le\frac{2C}{9(K-2)}.
$$
Add the exact diagonal and the unit error allowance on the upper side.
Divide by $N^2$ and invert the purity interval. The first script
also intersects with (3) and $[1,N]$.
These enclosures allow arbitrary continuation of the sampled digits.
The six finite windows cannot certify either unbounded rank hypothesis.
