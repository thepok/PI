# Remote decimal windows of the polynomial residue lists

**Label** — proof sketch, with a separate finite experiment and
conjecture. Logs use base ten. Take the [noisy polynomial observations](20261229-noisy-grids.md)
on $N\le m\le 2N$ with $|r_m-xg_m|\le 5$, $x\in[3,4]$,
$r_m\in8\mathbb Z$ and total mismatch weight at most $0.03N$.
Count different integer lists $r$, allowing any passing center
for each. Put
$$
   \lambda=3\log e=1.302883\ldots,\qquad
   \kappa=\lambda-2\log 4=0.09876\ldots .
$$
There are $10^{\kappa N+o(N)}$ lists. The test below imposes no
digit restriction before the specified window. Index digits
from zero and take the terminating expansion at a decimal endpoint.

* In **any** window of length at least $(\lambda+\epsilon)N$
  within $[0,8N)$, the number of lists with even one center having
  at most three distinct adjacent pairs there is at most
  $10^{(\kappa\log\varphi)N+o(N)}$, with $\varphi=(1+\sqrt5)/2$.
  Here and below $\epsilon>0$ is fixed.
* For all but an exponentially small fraction of lists, on **every**
  such window, every center needs at least
  $(89/110-\epsilon)\kappa N$ digit substitutions to get down
  to three pairs.
* For each fixed $a>0$, all but an $O_a(N^{-a})$ fraction of
  lists have $\gg N/10^l$ occurrences of every word of length $l$ up to
  $\lfloor\log N-\log\log N-C_a\rfloor$ in every such window
  of every passing center, for a sufficiently large $C_a$.

The distinguished list $R$ could be exceptional in all three
statements. It is the only one with translation exactly zero.
The experiment at the end tests **all** the lists at one scale,
including this one.

## The common translation step

Write $P_m=\prod_{3m<p<4m}p$ over primes, and
$$
          s=\frac{8}{\gcd_{N\le m\le 2N}(g_m/P_m)} .
$$
For rational inputs the gcd is the positive generator of their
additive subgroup. Thus $s$ is the smallest positive shift for which
every $s g_m$ is in $8P_m\mathbb Z$. The exact alternative step
$S$ of noisy grids is a multiple of $s$. In particular $s\le
10^{-\kappa N+o(N)}$ and $\pi+s<4$ eventually. All translates
of $\pi$ in $[3,4]$ by integer multiples of $s$ pass
with the same observations and errors. The upper count in noisy
grids gives the reverse rate. Write
$$
        s=2^v/B,\qquad Q=\lfloor 1/s\rfloor
          =10^{\kappa N+o(N)}
$$
in lowest terms. Indeed $g_m/P_m$ is dyadic for large $N$ since
$P_m$ divides $D_m$ and $g_m=D_m u_m/4^m$ with $u_m$ integral.
Applying the valuation bounds of noisy grids to the translation
$d=s$ gives $v\ge4N-o(N)$, and $s\mid S$ gives $v\le 4N+O(1)$.
Therefore $\log B=\lambda N+o(N)$. Moreover $v_5(B)=o(N)$ since
$B$ divides the odd gcd of the minors in [grid length](20261229-grid-length.md#the-odd-common-divisor-of-the-two-column-minors)
and the excess over the odd part of $D_N$ has log $o(N)$.

By noisy grids every list is $R+d g$. Group the lists by $d$
modulo $s$. Inside each group the translations differ by $k s$,
with $|k|\le Q+O(1)$ relative to a representative. Each group
contains $Q+O(1)$ lists. Indeed translating any passing center
by $k s$ preserves the test whenever it stays in $[3,4]$.
Conversely all centers of a given list lie within
$6/g_{2N}=10^{-8.8835\ldots N+o(N)}$ of $\pi+d$. This also
shows that there are only $10^{o(N)}$ groups.

## Two pieces of a remote window distinguish the lists

At any desired start $j\ge0$ use $\alpha=10^j s$. Take a reduced
Dirichlet approximation $a/q$ with $1\le q\le Q$ and
$$
       h=|q\alpha-a|\le 1/Q .
$$
The reduced denominator of $\alpha$ is at least $B/5^{v_5(B)}>Q$,
so $h\ge1/B$. Put
$$
       m=\lfloor\log Q\rfloor,\quad A=\lfloor\log q\rfloor,
       \quad b=m-A,\quad T=\lceil\log(1/h)\rceil .
$$
Here $m\le T\le\lceil\log B\rceil$. Use the first $A$ digits
and last $b$ digits of $[j,j+T)$. The pieces are disjoint, with
lengths totaling $m=\kappa N+o(N)$, and common to all groups.
When $j+T\le8N$, **each prescription of the two pieces admits
at most a constant number of lists per group**, even allowing
the center to vary.

Indeed up to a common phase the centers at shift $j$ have
fractional parts given by $k\alpha$ with a perturbation
$o(10^{-T})$. These lie within $O(1/q)$ of the translated
$q$-grid indexed by $ka\bmod q$. The first piece has width
$10^{-A}<10/q$, leaving $O(1)$ classes of $k$ modulo $q$.
Within a class the unperturbed points lift to a progression of
spacing $h$ and span $O(Qh/q)$. The second piece selects intervals
of width $10^{-T}\le h$, repeated every $10^{b-T}$. The span
meets $O(1)$ intervals since $(Q/q)h10^{T-b}<100$. Each admits
only $O(1)$ points, including the perturbations. This also covers
an empty piece. The proof uses no distribution assumption about
the phase of the actual list.

## Counting exceptional lists

The two pieces fit into the prescribed window for all large $N$.
For any property of the two pieces, the proportion of lists
admitting a center with that property is at most an absolute
constant times its probability under independent uniform digits.
Indeed there are $10^m\le Q$ possible prescriptions. Apply the
multiplicity bound in each group and sum. There are only $8N$
possible starts to consider.

With at most three allowed edges in the digit graph, there are
$O(\varphi^l)$ words of length $l$. If there are at most two
possible initial vertices of edges, all digits except perhaps
the last belong to those two. The graph on them either misses a
loop, giving the Fibonacci bound, or misses a crossing, giving
at most $O(l+1)$ words. If there are three initial vertices each
has at most one possible successor and there are at most three
paths of any given positive edge length. There are only finitely
many graphs. Thus the number of two-piece prescriptions is
$O(\varphi^m)$, giving the first claim.

For the substitution claim use the same cases. A fixed target
word costs $0.9l$ changes on average under uniform digits.
For two letters $a,c$ with $cc$ missing, the minimum number of
changes is the number of foreign digits plus the sum of
$\lfloor r/2\rfloor$ over runs of $c$ of length $r$. Replace
foreign letters by $a$ and change every other $c$ in a run.
The expected cost is
$$
      0.8l + 0.9l\sum_{k\ge1}10^{-2k}+O(1)
        = (89/110)l +O(1).
$$
Indeed each run contributes once for each even length it reaches.
Boundary effects are bounded by a convergent geometrically
weighted sum. Use the two pieces separately, dropping their
last digits if necessary. Distance to a set is 1-Lipschitz in
Hamming distance, so the bounded differences inequality gives
an exponentially small probability of costs below the claimed
threshold. Union over the fixed menus, the polynomially many
deterministic or one-crossing targets and all starts.

For the word claim use the longer of the two pieces, of length
at least $m/2$. For a fixed length-$l$ word count its occurrences
on the first $10^l$ starts of a chunk of $2\cdot10^l$ digits.
The mean is one and the second moment is at most
$2+2\sum_{i\ge1}10^{-i}$ by separating disjoint pairs of starts
from overlap at lag $i$. Thus the chance of at least one
occurrence is bounded below by an absolute positive constant
by Cauchy–Schwarz. For $10^l=o(N)$ there are $\gg N/10^l$
disjoint chunks. Their indicators of success are independent.
By the Chernoff lower tail bound the chance that fewer than
$c'N/10^l$ chunks succeed is at most $\exp(-cN/10^l)$ for
absolute $c,c'>0$ sufficiently small. Take $C_a$ large enough
at the asserted cutoff and union over the $O(N)$ starts and
all words up to that length. There are at most twice as many
such words as words of the largest length, and the estimated
failure probability only decreases at shorter lengths.
These calculations count finite strings, with no randomness
postulated for $\pi$.

## A test of the exceptional set

**Conjecture.** For infinitely many $N$, **every** passing center
needs at least $N/100$ substitutions on $[6N,8N)$ to have at most
three distinct adjacent pairs there. The second count above has
a larger coefficient for typical lists. The conjecture would
give a fourth recurrent pair of $\pi$, since the actual list with
center $\pi$ passes for all large $N$. An explicit control replaces
the observations by the residues of
$8\operatorname{round}(xg_m/8)$ at
$x=3+\sum_{j\ge1}10^{-j^2}$. These lists always pass for the
replacement data, and the control needs zero changes.
The counting proof uses actual arithmetic and need not apply to
the replacement.

**Experiment.** At $N=100$ the bound is at least **16**.
Run the exact Python 3.10+ check with assertions enabled.

```text
python -B workflows/experiments/pi_remote_lists.py
```

There are exactly **1,857,228,999,360** possible lists. All are
covered, with no assumption on the first 600 fractional digits
of their centers. The following finite argument is independent
of any asymptotic onset in noisy grids.

### Exact reduction at N = 100

Use $M=200$ and independently evaluate the polynomial residues
via logarithmic differentiation of the generating function for
$V(m,p)$ in [the residue test](20261229-shell-residues.md).
The rational recurrence verifies them against $R_m$. The weight
budget 3 permits exactly zero or one mismatched coordinate, since
$4M<1000<(3N)^2$. Write $p_*$ for its prime or 1. Thus
$p_*(r_i-R_i)\in 8P_i\mathbb Z$ for all rows $i$.

* On each four-row interval take the primitive integer recurrence
  vector $v$ obtained from $T_z(i)/w_{i+z}$ for $0\le z\le3$.
  Then $p_*\sum_z v_z r_{i+z}$ is divisible by
  $\gcd_z(8P_{i+z}v_z)$. This exceeds $4M\cdot5\sum_z |v_z|$
  by direct check, forcing the recurrence by subtracting $xg$.
* Put $F_i=\det[R,g,r]_{i:i+2}$. Then $F_i=J_i F_N$, where
  $J_N=1$ and $J_{i+1}/J_i=-v_0/v_3$. Subtract $R$ from the
  last column. It follows that $p_* F_N$ is a multiple of
  $64\gcd(g_i,g_{i+1},g_{i+2})\gcd(P_i,P_{i+1},P_{i+2})/|J_i|$.
  The rational lcm of these quantities exceeds $4M$ times
  $5\sum_{N\le i<j\le N+2}|\Delta_{ij}|$ for
  $\Delta_{ij}=R_i g_j-R_j g_i$. The latter sum with factor 5
  bounds $|F_N|$ by subtracting $xg$. Thus $F_N=0$ and the
  common recurrence gives $r=cR+d g$.
* On every pair $i,j$ in a consecutive triple with $\Delta_{ij}\ne0$,
  $p_*(c-1)$ is a multiple of
  $8\gcd(P_i g_j,P_j g_i)/|\Delta_{ij}|$. The lcm exceeds
  $4M(1+5(g_N+g_{N+1})/|\Delta_{N,N+1}|)$, an upper bound
  for $|p_*(c-1)|$ by the two first rows. Hence $c=1$.
  Here the rational lcm is the smallest positive common multiple.
* Now $p_*d/s$ is integral. Even omitting the entire possibly faulty
  row from the gcd defining $s$ enlarges the gcd only by a power
  of two, checked separately for every row. Thus $d/s$ also has
  power-of-two denominator, and $p_*$ is odd, so $d/s$ is integral.

Write $x_0=R_M/g_M$ and $t=5/g_M$. The last row confines each
center to $[x_0-t,x_0+t]+ks$ for an integer $k$.
All the translates meeting $[3,4]$ lie wholly in it, are disjoint,
and pass every row even at the endpoints by direct check before
translation. A separate alternating-series check with Machin's
identity verifies that $\pi$ is included. This last check is
not used to exclude any word.

### Searching the shifts without iterating over them

Write the consecutive allowed indices as $k_0+k$ for $0\le k<K$.
For a block at shift $j$ the center phase is
$u+k\alpha$ modulo one with error at most $t'=10^j t$,
where $u,\alpha$ are the fractional parts of $10^j(x_0+k_0s)$
and $10^j s$. Choose a reduced approximation $a/q$ to $\alpha$
with $q\le K$. Write $C=\lfloor qu\rfloor$ and
$E=\lceil q((K-1)|\alpha-a/q|+t')\rceil$. For the length-$l$
word with integer value $w$, let $H=10^l$. A necessary condition
is that $ka$ modulo $q$ have a representative in
$$
     [\lfloor qw/H\rfloor-C-E,\
        \lfloor q(w+1)/H\rfloor-C+E].
$$
Indeed $C+ka$ can differ from the scaled phase by the approximation
error and the fractional part of $qu$. The strict bound of one on
the latter justifies the lower floor. Invert $a$ modulo $q$ to
enumerate all such indices. Recheck by rounding $u,\alpha$ down
in units of $1/U$ with $U=10000KH$, enlarging both sides by
$K+\lceil Ut'\rceil$ units and allowing wrap. Both filters are
outward bounds.

Enumerate exactly the words using at most three ordered adjacent
pairs, adjoining a digit only if it keeps that property. For
lengths 11, 12 and 13 there are 25,840, 38,890 and 59,950 words
respectively. Split $[600,800)$ into blocks of length 12 except
for length 11 at starts 636, 743, 778 and 789. The 17 sets of
surviving indices are pairwise disjoint. Thus at least 16 blocks per center
have four or more different pairs, and each
needs an internal substitution. A second partition into 15 blocks
of length 13 leaving five digits unused gives the weaker bound 14
by the same check. This finite separation leaves the unbounded
conjecture open.
