# Translated lift grids at logarithmic depth

**Label** — `proof sketch`. In the radius-one word count of
[repeated residues](20261227-repeated-residues.md), shorten the
common prefix of the multiple to logarithmic length in its multiplier.
Here the correct growth threshold changes.

For $k\ge3$ put
$$
 q=3^k,\quad u=\lceil k/3\rceil,\quad G=10^u,\quad N=qG.
$$
Write $x_i=\{10^i x\}$ for $N\le i<2N$.
At a translation $0\le\theta<1$ form
$$
 j_i=\lfloor N x_i-\theta\rfloor\bmod N=Ga_i+b_i,
 \qquad 0\le a_i<q,\quad 0\le b_i<G .
$$
For each $b$ let $s_b(\theta)$ count the distinct $a_i$ with
$b_i=b$. Thus one translated output cell of width $1/G$ in $qx$
has $q$ possible lifts in $x$. At zero translation it means one
common length-$u$ word of $qx$, keeping the integer part of $qx_i$
as the label. Crossing zero in a translated cell cyclically adjusts
the label. Define
$$
 S^-=\min_\theta\max_b s_b(\theta),\qquad
 S^+=\max_\theta\max_b s_b(\theta).
$$
A translated output cell splits across at most two cells of any
other grid, with a fixed relabelling on each piece, so
$S^-\le S^+\le2S^-$.

**Label** — `conjecture`. For $\pi$, $S^-\ge5q/8$ at every
$k\ge3$. A stronger calibration chosen after the finite experiment
also requires $S^-\ge 5q/8+\sqrt{qu/3}$ at every $k\ge4$.
A single failure refutes the corresponding version.
Neither is proved. Infinitely many passes of the first suffice for V1.

## What one cell buys

**Label** — `proof sketch`. For any $1\le t_k\le q$, infinitely
many successes $S^-\ge t_k$ force disjunctivity for every irrational
input **if and only if**
$$
                    \frac{\log t_k}{\log q}\longrightarrow1.       \tag{1}
$$
This holds also for $S^+$ or for
$\max_b\int s_b(\theta)\,d\nu_k(\theta)$ with any probability laws
on the translations, even chosen from the data. In fact the proof
works for any score between $\inf_\theta G^{-1}\sum_b s_b(\theta)$
and $S^+$. The equivalence (1) holds more generally for arbitrary
$u=u(k)\ge1$ with $u=O(\log q)$, retaining $N=q10^u$.

For a finite bound, fix one cell with $s$ distinct lifts and choose
one start per lift. Let $d\ge1$, $W=10^\ell$ for $\ell\ge1$ and
$B=\lfloor d/(2W)\rfloor$. Every word of length $\ell$ has at least
$$
 \frac{B}{5d}
 \left(s-10^d\left\lceil q10^{-d}+G^{-1}\right\rceil(9/10)^B\right)
                                                                  \tag{2}
$$
distinct starts in $[N,2N+d)$. Indeed each original $d$-digit prefix
allows at most $\lceil q10^{-d}+G^{-1}\rceil$ possible labels.
After multiplying its cylinder by $q$, the possible integers $a$
modulo $q$ lie in an open interval of that length before rounding,
by intersection with $[a+(b+\theta)/G,a+(b+\theta+1)/G)$.

In a uniform random $d$-digit word take $B$ disjoint chunks of
$2W$ digits each. The number $Z$ of occurrences of a given target
at the first $W$ starts of a chunk has mean one and second moment
at most $2+2/9$. Disjoint pairs cost at most one in total, overlapping
pairs at distance $h$ have joint probability at most $10^{-\ell-h}$.
Hence $\Pr(Z>0)\ge9/20$. For the number $Y$ of successful chunks,
$\mathbb E 2^{-Y}\le(31/40)^B$ by independence. Therefore
$\Pr(Y<B/5)\le(2^{1/5}31/40)^B\le(9/10)^B$.
Discard the possible lifts of all these bad prefixes. Each other
representative contributes at least $B/5$ hits and a given start
can be counted at most $d$ times. This proves (2).

Taking $d=\lfloor\log_{10}q\rfloor$, every word with
$$
                 W\le\frac{d}{100(1+\log(q/s))}
$$
has at least $s/(40W)$ distinct starts there. Indeed the prefactor
of $(9/10)^B$ in the subtraction is at most $3q$ and
$B\ge49+50\log(q/s)$. This proves sufficiency in (1).

## High-entropy controls and the converse

Fix $r\ge1$ and use the alphabet of $A=9\cdot10^{r-1}$
decimal blocks of length $r$ whose first digit is below nine.
Concatenate all lists of $n$ such blocks, once each, in successive
epochs $n=1,2,\ldots$, in any order within an epoch. This misses
$9^r$ everywhere. Its word entropy in base ten is
$h=\log_{10}(A)/r$, by counting aligned lists for the lower bound
and allowing all $r$ alignments for the upper bound. In particular
the decimal is irrational. Uniformly over all translations,
$$
             G^{-1}\sum_b s_b(\theta)\gg_r N^h/G .                \tag{3}
$$
To see this, epoch $n$ has length $rnA^n$, with all preceding
epochs together having length at most $rnA^n/(A-1)$.
Thus $[N,2N)$ meets at most two epochs for large $N$. Choose one
meeting it in at least $N/2$ digits. Its index $n$ satisfies
$rnA^n\asymp_r N$, using also the preceding epoch for the upper
bound. Hence $\gg_r A^n$ complete lists lie inside the sample.
For $l=\lfloor(\log_{10}N)/r\rfloor$ we have $l\le n$ eventually
since $h<1$. Truncating to $l$ blocks retains $\gg_r A^l$ distinct
prefixes. Each translated lift cell of length $1/N$ meets at most
two such prefix cells, including at the circular boundary. This
proves (3). Since $N\le q^{O(1)}$ and $h\uparrow1$, for every
$\epsilon>0$ one of these controls attains $q^{1-\epsilon}$
even in the translation-uniform mean for every sufficiently large
$k$. This proves necessity in (1). In particular mere unboundedness
cannot be transferred from the longer grids in repeated residues.

For the specified $u=\lceil k/3\rceil$, even $S^-=q$ at every
large level permits all nonzero digits to have density zero.
Use $2q$ disjoint prefixes of length $\lceil\log_{10}(100N)\rceil$
inside $[N,2N)$ approximating $(Ga+c)/N$ for every label $a$
and $c=1/4,3/4$. The error in $Nx_i$ is at most $1/100$.
For any $\theta$ one of the two choices of $c$ is at distance
at least $1/4$ from $\theta$ modulo one. That entire set of $q$
labels lands in one output cell. The prescribed digits cost
$O(q\log N)=o(N)$ and consecutive levels grow by at least three.
Fill everything else with zeros. Conversely, placing the $k$th
word in length-lexicographic order at $\lfloor5N/2\rfloor$ and
using zeros elsewhere gives a disjunctive decimal with $S^+\le2$
eventually, since all sampled tails are then below $1/N$.

## Metric benchmark

For almost every $x$ and the specified $u=\lceil k/3\rceil$,
uniformly in $b,\theta$,
$$
                  s_b(\theta)/q\longrightarrow 1-e^{-1}.        \tag{4}
$$
Here are details to account for overlapping starts. Take the $k$
translations $j/k$ and bracket the lift intervals for translations
in $[j/k,(j+1)/k]$ by shrinking or enlarging one endpoint by
$1/(kN)$. Each bracket family has intervals $C$ of length
$p=(1\pm1/k)/N$ spaced by $1/N$ across all rows.

Put $T(x)=10x\bmod1$ and $H=\lfloor(\log_{10}q)/2\rfloor$.
At most $O(10^H)$ intervals per family have
$C\cap T^{-a}C\ne\varnothing$ for some $1\le a\le H$.
Each such interval lies within $O(1/N)$ of a fixed point of $T^a$,
and there are $10^a-1$ fixed points. This exceptional count is
$o(q)$ even if charged to one row. For any other interval the
probability of a hit in the sample tends uniformly to $1-e^{-1}$.
Indeed for measurable $E$ the measure of $C\cap T^{-a}E$ is
$(p+O(10^{-a}))|E|$ by partition into full branches. For each
fixed $m$, sum the joint hit probabilities over increasing
$m$-tuples of starts. Gaps at most $H$ contribute zero. A specified
gap between $H$ and $3\log_{10}N$ costs in the iterated upper
bound $O((\log N)/N+10^{-H})$ after summing, while every other
gap costs $O(1)$ and the first start costs $Np=O(1)$.
For larger gaps throughout, each probability is
$(1+o(1))p^m$ and the tuple count is $(1+o(1))N^m/m!$.
The sum thus tends to $1/m!$. Bonferroni inequalities give the claim.

For concentration truncate each tail to
$D=\lceil4\log_{10}N\rceil$ digits. The probability of changing
any bracket membership over all starts and families is
$O(kN^2 10^{-D})$, summable. A bracket row count on these truncated
tails has variance $O(qD^3)$. Indeed resampling one input digit
affects at most $D$ starts. Each affected start, before or after,
has probability $O(1/G)$ of lying in the row by uniformity on the
$10^{-D}$ grid. Thus a change has probability $O(D/G)$ and size
at most $2D$. Sum the expected squared changes over $O(N)$ input
digits by the independent-variable variance bound. The truncation
changes the mean by $o(q)$. Chebyshev and a union bound over
$2kG$ rows cost $O_\epsilon(kGD^3/q)$ at error $\epsilon q$.
This is summable because $10^{1/3}<3$. Bracketing gives (4).
Both conjectured thresholds therefore hold eventually almost
everywhere. This does not select $\pi$.

## Finite sweep

**Label** — `experiment`. Run `python workflows/experiments/pi_translated_grids.py --full`
with Python 3.10+, NumPy and the tracked file
`workflows/experiments/data/pi_digits_4700000.txt`.
The default stops at level 6. The control orders the $A^n$ lists
by writing $j+30j^2\bmod A^n$ in $n$ base-$A$ slots for
$0\le j<A^n$. This permutes the lists because
$1+30(j+j')$ is prime to $A$.

| $k$ | $q$ | $N$ | $\pi$ at zero | $\pi$ $S^-$ | $\pi$ $S^+$ | avoid 9 $S^-$ | avoid 99 $S^-$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 27 | 270 | 21 | 19 | 23 | 17 | 18 |
| 4 | 81 | 8100 | 61 | 59 | 64 | 50 | 61 |
| 5 | 243 | 24300 | 174 | 167 | 176 | 139 | 164 |
| 6 | 729 | 72900 | 499 | 483 | 507 | 398 | 471 |
| 7 | 2187 | 2187000 | 1476 | 1443 | 1485 | 1050 | 1420 |

At zero translation the cells and the fractional parts of $Nx_i$
are enclosed from $u+36$ digits. Multiplying the integer prefix
by $q$ and dividing by $10^{36}$ gives the lower endpoint, with
open upper endpoint displaced by $q/10^{36}$. The script uses
nine-digit pieces, checks that each enclosure stays inside a single
integer cell and that the fractional enclosures are pairwise disjoint.
In increasing order of fractional parts, each event moves one point
to the preceding cell just after equality. Maintaining cell counts
and a histogram of row occupancies gives both extrema for the
continuum of translations. The avoid-99 control passes the basic
test on all five levels and fails the stronger version at levels
5 and 6. Both controls must eventually fail even the basic test.
