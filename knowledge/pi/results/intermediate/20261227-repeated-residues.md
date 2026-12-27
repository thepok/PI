# Repeated residues instead of a deeper return

**Label** — `proof sketch`. Use $N=2^k$, $H=\lfloor\sqrt k\rfloor$
and the largest power $q$ of three at most $2k$, as in
[the depth test](20261227-period-depth.md). For each integer
$H/2<t\le H$ put
$$
             M=M_t=\frac{10^t-1}{3^{2+v_3(t)}} .
$$
Thus $M$ is coprime to 30 and has decimal order dividing $t$.
At this $t$, and a fixed $b\bmod M$, count the **distinct**
$p\bmod Mq$ with
$$
       3\nmid p,\qquad p\equiv b\pmod M,\qquad
       |Mq10^n x-p|<10^{-H}
       \quad\text{for some }N\le n<2N+k.                   \tag{1}
$$
Call the maximum over $t,b$ of this count $R_k(x)$. It is at most
$2q/3$. Distinct labels require distinct starts. The extra $k$
starts allow a deep return close to the right endpoint to be used.

**Label** — `conjecture`. $R_k(\pi)$ is unbounded.

**Label** — `proof sketch`. Over irrational inputs both implications below are strict.
$$
 \limsup_k h_k(x)/\sqrt k=\infty
 \quad\Longrightarrow\quad \limsup_k R_k(x)=\infty
 \quad\Longrightarrow\quad \text{every word occurs in }x,
$$
where $h_k$ is the best depth in the linked note. Both separations are constructed below.
In particular, depth $H$ can be held fixed in (1). Even replacing
the radius by any larger number up to 1 preserves the second
implication. No uniform bound on the number of labels suffices.
We give both the quantitative estimate and the exact universal growth
threshold below.

## Why the labels reach a prescribed target

Take $s\ge1$ labels at one $t,b$, one start $n_i$ per label.
Write $p_i=b+Ma_i\pmod{Mq}$. The $a_i$ are distinct modulo $q$.
Use $J=\lfloor H/3\rfloor$. At offsets $0\le j<J$ the phases in
$x$ at starts $n_i+j$ are within $10^J/(Mq)$ on the circle of
$$
                   10^j\left(\frac b{Mq}+\frac{a_i}q\right).
$$
This is exponentially small in $H$ even at radius 1 since
$M\ge(10^t-1)/(9t)$. The phases share a moving translation. Its
dependence on $j$ prevents treating a single label as equidistributed.


Use **one common sampling law**. Take
$$
 z=3^{\lfloor(\log_3 k)/3\rfloor},\qquad
 L=\lfloor J/4\rfloor,\qquad A=\lfloor J/(2z)\rfloor,
 \qquad j=u+v+rz ,
$$
for independent uniform $0\le u,v<L$, $0\le r<A$, at large $k$.
Thus $L\asymp k^{1/2}$ and $A\asymp k^{1/6}$. Each offset has
probability at most $1/L$. Write $e(y)=\exp(2\pi i y)$. For frequency
$h>0$, Cauchy in $j$ bounds the squared modulus of the joint mean
of $e(h\cdot)$ on the rational points above by
$$
 \frac1{s^2}\sum_{i,i'}\left|
        \mathbb E_j e\left(\frac{h(a_i-a_{i'})10^j}q\right)
                         \right|.                       \tag{2}
$$
If the reduced denominator is at most nine then
$q\mid 9h(a_i-a_{i'})$, so such pairs make up a fraction at most
$9\cdot3^{v_3(h)}/s$. For every other pair the inner mean is
$O(k^{-1/12})$, uniformly. Here are details using
[the elementary completion bound](20261227-period-depth.md#incomplete-correlations).
For $Q>9$ a power of three and $3\nmid c$ that bound gives
$$
               |\mathbb E_{u,v} e(c10^{u+v}/Q)|\le\sqrt Q/L.
$$
Indeed the mean over the period $Q/9$ vanishes and each complete
twisted sum has modulus at most $\sqrt Q$. In Fourier inversion,
the squared absolute values of the normalized length-$L$ geometric
sums at nonzero frequencies sum to at most $(Q/9)/L$, by counting
congruent pairs of indices.

For $9<Q\le k^{2/3}$ apply this directly for each $r$, giving
$O(k^{-1/6})$. For larger $Q$ first square the mean and apply Cauchy
over $u,v$. The correlations for $r,r'$ now have numerator
$c(10^{rz}-10^{r'z})$. The reduced denominator is at most
$Q/z\ll k^{2/3}$. Its being at most nine requires
$Q\mid81 z(r-r')$ by $v_3(10^d-1)=2+v_3(d)$ for $d>0$.
Including the diagonal this costs a fraction at most
$1/A+81 z/Q\ll k^{-1/6}$. For the other pairs use the same
completion bound, then take square roots.

Consequently the joint Fourier mean has modulus
$$
              O(3^{v_3(h)/2}/\sqrt s+k^{-1/24}).
$$
For a prescribed cylinder of width $d=10^{-\ell}$ use a triangular
function of height one supported on its middle half. Its mean is
$d/4$ and its nonconstant Fourier coefficients are bounded by
$C\min(d,1/(dh^2))$ by convolution. This majorant sums to
$O(3^{-b})$ on positive multiples of $3^b$ by integral comparison,
so its absolute sum with weights $3^{v_3(h)/2}$ stays bounded.
Therefore every word with
$$
                     10^{-\ell}\ge C_1(s^{-1/2}+k^{-1/24})      \tag{3}
$$
for a sufficiently large absolute $C_1$ has a positive test and
at least $\gg J10^{-\ell}$ distinct starts in $x$. Indeed the phase
perturbation is less than $d/4$, and even if the offset windows overlap,
each integer start has total probability at most $1/L$. In particular
an eventual avoider of one word of length $\ell$ has at most
$O(100^\ell)$ labels in each class at all sufficiently large $k$.

## One deep return supplies a whole class

Suppose the previous test has a witness with multiplier $m$ of order
$T\le H$ and numerator $p$ prime to three, of depth $h$ with $h/H$
large. Choose $t=T\lfloor H/T\rfloor$. Then $H/2<t\le H$ and
$m\mid M_t$ because $m$ is coprime to 30. Use the same class at
the starts $n+jT$ with numerators
$$
                      p_j=(M_t/m)p10^{jT}.
$$
They are prime to three, coincide modulo $M_t$ and meet (1) whenever
$jT\le h-2H$ and $jT\le k$. Indeed scaling the error costs at most
$10^{H+jT}$. The residues stay distinct for the first
$q/(9\gcd(q/9,T))\gg\sqrt k$ values of $j$, the order of $10^T$
modulo $q$. Thus unbounded $h/H$ implies unbounded $R_k$. Here one
can use any integer depth actually attained, including for an exact hit.

## Strictness and the threshold for the label count

One can achieve **all** $2q/3$ labels for every sufficiently large
$k$ while keeping $h_k=O(H)$. For each $k$ take $t=H$ and put a
prefix of $4H$ digits of each fraction $p/(M_t q)$, with
$p=1+jM_t$, $0\le j<q$, $3\nmid p$, into the decimal at disjoint
starts $N+8Hi$. Fill the rest with zeros. Each fraction gives (1)
because $M_tq10^{-4H}<10^{-H}$. From any start between $N$ and
$2N$ we reach $2H$ consecutive zeros within $7H$ shifts, for large
$k$, including at the scale boundary where the next block lengths
can increase by one. A depth $10H$ return for any allowed $m$
would at that offset be within $10^{-3H}/(mq)$ of a rational
whose distance to an integer is at least $1/(mq)$. The zero block
puts the shifted point within $10^{-2H}$ of zero, impossible as
$mq\le 2k10^H$. This decimal is irrational by (3).

Conversely, an irrational decimal can be disjunctive yet have
$R_k=0$ eventually. List all words in length-lexicographic order
and insert word number $k$ at start $2^k+2^{k-1}$, using zeros
elsewhere and ignoring finitely many early $k$. Each inserted
length is $O(\log k)$. To verify the claim, suppose (1) holds and
write $z=\{10^n x\}$, subtracting the corresponding multiple
of $Mq$ from $p$. The first nonzero digit of $z$ must be within
$t+O(\log k)$ places, since otherwise $Mqz<1/2$. Consequently
$z=a10^{-l}+O(10^{-4H})$ for some integer $a$ and
$l\le t+O(\log k)$, by keeping the rest of that inserted word.
If the first nonzero digit occurs within $H/2$ places, then
$l\le H/2+O(\log k)$. Shift by $l$ places. The result is within
$O(10^{-3H})$ of zero modulo one and within $10^{l-H}/(Mq)$ of
$10^lp/(Mq)$, impossible by the denominator gap $1/(Mq)$.

Otherwise $a10^{-l}\ll10^{-H/2}$. With $D=3^{2+v_3(t)}$, (1)
gives
$$
      |q a10^{t-l}-Dp|\ll k^2 10^{-H/2}.
$$
The left side has denominator at most $10^{\max(l-t,0)}=k^{O(1)}$.
It must vanish. This contradicts $3\nmid p$, because $q>D$ for
large $k$ and both are powers of three. This proves eventual
failure of (1) even though every word occurs.

In fact for any prescribed integers $1\le s_k\le 2q/3$, infinitely
many successes $R_k\ge s_k$ force disjunctivity for every irrational
input **if and only if $s_k\to\infty$**. For necessity choose a
subsequence with $s_k\le s$ fixed. Adapt the
[periodic blocking construction](20261227-period-depth.md#why-a-fixed-multiple-of-the-order-cap-cannot-suffice).
Fix $b$ with $3\nmid b$ and $10^b>100s+100$. Take the largest
multiple $t$ of $b$ at most $H$ not divisible by three, so
$t=H-O_b(1)$ and $M_t=(10^t-1)/9$. Choose $s$ distinct units
$c_i\bmod q$ and consider
$$
                  y_i=\frac a{10^t-1}+\frac{c_i}q\pmod1 .
$$
Their numerators over $M_t q$ are $a q/9+c_i M_t$, prime to three,
distinct and in one class modulo $M_t$. Choose the $t$ digits of
$a$ in blocks of $b$ digits to prevent every $y_i$ from containing
a zero block on the aligned partition of its first $4t$ digits.
At each block position of the repeating first summand exclude the
negatives of the corresponding blocks of the $s$ second summands
in all four periods, and those negatives minus one, modulo $10^b$.
This covers either incoming carry. Also exclude the all-nine block.
At most $8s+1$ choices are forbidden. The second summands are
nonterminating and the sums retain their factor $q$, so ordinary
fractional carries suffice. Concatenate the resulting $4t$-digit
prefixes at gaps of at least $2b$ inside $[N,2N)$ at each selected
scale, filling all unused places with 5 or 6. These prefixes give
(1) because $M_tq10^{-4t}<10^{-H}$ eventually. No run of $2b$
zeros occurs. Uncountably many completions are available, hence some
irrational one. This proves sharpness for the growth requirement.

## An equivalent word count at radius one

Test the relaxed criterion without computing rational numerators.
On the same starts group equal length-$u$ words of $qx$,
$u=\lceil\log_{10} M_t\rceil$. In each group count the distinct
length-$v$ words of $x$, $v=\lceil\log_{10}(M_t q)\rceil$.
For irrational $x$, the maximum over groups and $t$ differs by
at most an absolute factor from the maximum label count at radius one.

Indeed at each start, at least one of the two neighboring integers
to $M_tq10^n x$ is prime to three, and both are within one.
For any admitted label, the $qx$ tail lies within $1/M_t$ of
$b/M_t$ modulo one. A word of length $u$ therefore permits only
a bounded number of $b$, and each $b$ permits a bounded number
of such words. Likewise for the length-$v$ word and the full
label $p\bmod M_tq$. These two comparisons give the assertion.
In particular an eventual avoider has uniformly bounded multiplicity
in this word count. The test needs information about $x$ and $qx$
at the same positions.

## What arithmetic separation gives

**Label** — `proof sketch`, conditional on the cited Darling estimate
used in [initial multipliers](20261227-initial-multipliers.md). For
each sufficiently large $k$, $1\le s\le H$ and $10^{-H}\le\rho\le1$,
some integer
$$
     1\le r\le\left\lceil (10/3)M_t10^{s-1}/\rho\right\rceil,
                 \qquad t=\lfloor H/2\rfloor+1 ,
$$
has at least $s$ labels for $r\pi$ at radius $\rho$. Indeed use
the first row of the initial multiplier argument at radius
$\eta=\rho/(M_t10^{s-1})$. The proof applies since $1/\eta$ is
at most polynomial in $N$. It supplies $|rq10^n\pi-p|<\eta$
with $p$ prime to three. For $0\le j<s$ take starts $n+j$ and
numerators $M_t10^jp$ in the class zero. These pass at radius
$\rho$ and are distinct modulo $M_t q$ because $q/9>H$ eventually.
Taking $s=\lceil\log k\rceil$ gives a multiplier cost
$10^{(1/2+o(1))H}/\rho$. The witness can change at every scale.
This does not select $r=1$.

For $\pi$ itself, one can also see exactly where a diversity
argument loses information. At radius 1, every start supplies
a numerator prime to three, by rounding in one of the two directions.
For each $t$ at least $\gg H$ distinct labels modulo $Mq$ must occur
among the starts in $[N,2N)$. Indeed one label restricts the phase
to an arc of length $2/(Mq)$ meeting at most two decimal words of
length $\lfloor H/3\rfloor$ for large $k$. By
[interval rank](20261227-interval-rank.md) those words affinely
span, so there are at least $1+\lfloor H/3\rfloor$ of them. The
number of available classes modulo $M$ is much larger. The
arithmetic statement missing for the relaxed criterion is
unbounded diversity **inside a single class**.

## Experiment

**Label** — `experiment`. Run
`python workflows/experiments/pi_repeated_residues.py`
from the repository root with Python 3.10 or later. At $k=9,\ldots,21$
the counts from (1) on the tracked decimal are
$$
           1,2,1,4,2,4,6,2,3,3,5,7,9.
$$
The control of aligned 11 or 12 blocks selected by binary digit-sum
parity gives one at levels 9 through 15, then zero through 21.
At $k=21$, nine distinct unit labels share $b=29$ modulo $M_3=37$.
The script encloses each tested phase using 19 fractional digits
and requires equality of the certain and possible sets of labels.
A repeat at 23 digits agreed. A stronger, finitely falsifiable
calibration is $R_k(\pi)\ge\lfloor k/6\rfloor$ at every $k\ge9$.
This fits the displayed sample. It has not been proved.

For a uniform random input even $R_k=2q/3$ eventually holds almost
surely. Fix $t=H$ and $b=0$. Each of its $2q/3$ target intervals
has width $2\cdot10^{-H}/(M_tq)$ and contains a full cylinder of
length $3H$ eventually. At the $\lfloor N/(3H)\rfloor$ disjoint
samples of that length in $[N,2N)$ a specified cylinder is missed
with probability at most $\exp(-\lfloor N/(3H)\rfloor10^{-3H})$.
A union bound over the labels is summable in $k$. This supplies no
pointwise estimate for $\pi$.
