# A fixed target for three recurrent decimal digits

Status of the reduction: `proof sketch`, with a finite integer check below.
The proposed π input is a `conjecture`. No new occurrence theorem for π is claimed.

## Smaller target

Show that at least three distinct decimal digits occur infinitely often in π.
The repository already proves [two recurrent digits](../../../../TheoryLib/PiDigits/T13PiDigitsTwoRecurrentDigits.lean).
A sufficient input is **R3-9PI**: arbitrarily late decimal shifts of 9π
have fractional part in (109/1000, 180/1000). In particular, it suffices to
show that the single block `15` occurs infinitely often in 9π.

## Reduction

If at most two digits recur in π, then beyond some cutoff every digit is
in some pair {a,b} with a < b. Put h = b−a. For every sufficiently large n,
the fractional part of 10^nπ has the form a/9 + h c_n/9, where all decimal
digits of c_n belong to {0,9}. Hence the fractional part of 9·10^nπ equals
the fractional part of h c_n.

The first three digits of c_n place it in [p/1000,(p+1)/1000] for
p in {0, 9, 90, 99, 900, 909, 990, 999}. For each h=1,…,9 these
intervals, multiplied by h and reduced modulo 1, all miss the open
interval (109/1000, 180/1000). The complete finite check, in integer
arithmetic (j is a possible integer part), is:

```python
prefixes = (0, 9, 90, 99, 900, 909, 990, 999)
assert all(
    h * (p + 1) <= 1000 * j + 109 or h * p >= 1000 * j + 180
    for h in range(1, 10)
    for p in prefixes
    for j in range(10)
)
```

An arbitrarily late hit contradicts the purported two-digit tail. The
calculation checks the exclusion intervals, not a single digit of π.


## A wider set of sufficient hits

For irrational x with a two-digit tail as above, write C = 0.(9e₁)(9e₂)… with bits eᵢ
and put h = b−a. In hC, after scaling by 10^i, the unprocessed 0/9
tail contributes floor zero when e_(i+1) = 0 and h−1 otherwise:
that tail is respectively in (0, 0.1) or (0.9, 1). Subtracting ten
times the preceding floor gives the ith digit of 9x after the same
shift as D_h(eᵢ,e_(i+1)) = (10−h)eᵢ + (h−1)e_(i+1).

The permitted adjacent words come from overlapping bit pairs. The
following exact enumeration leaves **56 forbidden two-digit words**,
including `15`. Arbitrarily late hits of any of these cylinders by
9π would suffice. More generally, for each fixed gap h one can use
a different word outside its own allowed set.

```python
pairs = {
    h: {10*((10-h)*u + (h-1)*v) + (10-h)*v + (h-1)*w
        for u in (0, 1) for v in (0, 1) for w in (0, 1)}
    for h in range(1, 10)
}
forbidden = set(range(100)) - set().union(*pairs.values())
assert len(forbidden) == 56 and 15 in forbidden
```

Even a pair of distinct recurrent digits of 9π other than 0 or 9
whose sum is not 9 suffices: for each h the two available interior
digits are complementary. These are one-way tests. For instance let
C have bit blocks 0^k1^k with increasing k. Then C and {C+1/9} have
the same fractional part after multiplication by 9, but the latter
has digits 1−eᵢ+e_(i+1) and has three recurrent digits, not two.
No late hit for π is proved; the multiplier bound below is only
for the original interval, not this wider collection of targets.


## A signed test that allows gaps between digits

For the ith digit of 9x after the decimal point, write φᵢ = +1 on
1,…,4, −1 on 5,…,8, and 0 on 0 or 9. On an eventual two-digit tail
of x, the digit formula gives φᵢ = σ_h(e_(i+1)−eᵢ), where σ_1=0,
σ_h=+1 for h=2,…,5, and σ_h=−1 for h=6,…,9. The 00 and 11
transitions emit the ignored endpoints; the two other transitions
emit opposite signs. Thus every sum over a consecutive interval of
starts beyond the tail cutoff has absolute value at most one.

A single signed target for 9π is therefore: for every cutoff find
a finite interval beyond it with |Σφᵢ| ≥ 2. Equivalently, after
deleting 0 and 9, the remaining sign sequence has arbitrarily late
equal consecutive signs. The two offending digits need not be
adjacent in the original expansion. No such unbounded statement
is proved here. The [Ridout separator](../negative/20261213-ridout-decimal-separator.md)
on a two-digit Cantor tail also satisfies the bound of one, so
the finite-prime Ridout estimates alone do not contradict it.

**Finite check, not recurrence.** If P is the integer from
[T173's certified 10,015-place interval](../../../../TheoryLib/PiQuantitativeBlockHitting/T173T173MachinIntegerCertificate10015.lean),
then `(9*P)//100 == (9*(P+1)-1)//100` determines 10,013
fractional digits of 9π exactly. At one-based positions 10,011 and
10,012 it gives `78`, a signed sum of −2. This tests the convention
and the arithmetic, not the existence of violations beyond every
cutoff.

## A top-prime test for the Bellard shadow

`proof sketch` (exact finite checks below). [Kim's folded Plouffe–Bellard
formula](https://hexagonmath.org/2612.00527v1) suggests checking whether an
explicit large-prime component could select the interval J. Put
$S_N=2\sum_{k=0}^N k!/(2k+1)!!$. For a prime $q>5$, let
$h=(q-1)/2$ and $N=h+j<q$ with $j\ge0$, and set
$B_j=\sum_{i=0}^j 8^{j-i}\binom{2i}{i}$. The $q$-primary component of
$9\,10^nS_N$ modulo 1 is $R/q$, where $R$ is the least residue
satisfying

$$
 R \equiv 18\left(\frac{-2}{q}\right) B_j\,
            5^{3j}10^{n-3j}\pmod q \qquad(n\ge3j).
$$

Here the parenthesis is the Legendre symbol. In particular for fixed
$j$, the component cannot vanish for $q>B_j$ and $q>5$.

Indeed no term before $h$ has $q$ in its denominator, and later
terms through $N<q$ have exactly one such factor. At $h$,
Wilson's theorem gives $q\cdot2h!/(2h+1)!!\equiv 2^{h+1}(-1)^h=2\left(\frac{-2}{q}\right)\bmod q$.
The ratio at step $h+i$ is $(h+i)/(q+2i)\equiv(2i-1)/(4i)$;
its product through $i$ is $\binom{2i}{i}/8^i$. Summing and
multiplying by $9\,10^n$ gives the formula. Checked against reduced
exact rational partial sums in 20,928 cases over primes $7\le q<401$,
all $0\le j\le h$, and $n-3j\in\{0,1,7\}$.

**Stop rule.** For any cofactor denominator $D$ coprime to $q$, the
same $q$-component is compatible with every point of the circular grid
$\{R/q+s/D:0\le s<D\}\bmod1$. For $D\ge15$ this grid hits both J
and its complement. Even a nonzero, explicit local residue
therefore does not give a directed hit. Reopen only with joint
Archimedean control of the other prime components and of the scaled tail
at unbounded $n$, not with more isolated top-prime residues.

**Orbit-level control (proof sketch).** More strongly, for any $Q>1$
coprime to 10 and residue $R$, a single purely periodic decimal on
$\{2,3\}$ realizes the entire local orbit $10^n R/Q\bmod 1$, while
every real shift misses J. A second periodic decimal has that same
local orbit but hits J at least once per period. Here “local” means the
component supported on the primes dividing $Q$.

To see both, choose $b=10^p\equiv1\bmod Q$ and let $A$ be the full
divisor of $b-1$ supported on those primes. Choose $r\equiv1\bmod A$
large enough to leave $A-1$ free $p$-digit blocks after any prescribed
leading word. Write $b^r-1=AD$; the geometric sum is $r\bmod\ell$ for
each prime $\ell\mid Q$, so $\gcd(D,Q)=1$. Make a numerator $C$ whose
$r p$ digits are the prescribed word followed by 2s. Increment the
last digit in $m$ of the free blocks, where
$m=(RD(A/Q)-C)\bmod A$ in $[0,A-1]$. Each increment is $1\bmod A$
and creates no carry. The resulting numerator $X$ satisfies
$X\equiv RD(A/Q)\bmod A$, so $X/(AD)-R/Q$ has denominator dividing
$D$. Use no prescribed word for the miss, or a leading 15 for the
recurrent hit. Checked the congruence and word constraints on 1,580
exact cases (including composite moduli and leading zeros).

In particular, arbitrarily accurate rational shadows with arbitrarily
chosen components on a **moving** finite set of primes can still
approximate one fixed irrational two-digit avoider. At each stage
extend a sufficiently long prefix of that avoider by the construction
above. For a prescribed component after scaling by $10^n$, apply the
inverse of $10^n\bmod Q$ before constructing the shadow. A shadow
strictly below the avoider is obtained by changing a sufficiently late
3 to 2 in the prescribed prefix. This controls no height, truncation,
or cofactor of the actual Bellard partial sums; a proof would need to
use such additional structure.

## Correcting the Bellard endpoint changes its real phase

**Proof sketch.** Put $t_k=2k!/(2k+1)!!$, $A_N=\sum_{k<N}t_k$
and $c_N=4t_{N+1}$. A sharper lower endpoint is $C_N=A_N+c_N$.
Using $t_k=2^{1-k}\int_0^1(1-x^2)^k\,dx$, sum the geometric
series to express $(\pi-A_N)/t_N$ as the average of $2/(1+x^2)$
under the density proportional to $(1-x^2)^N$.
Sandwich $1/(1+x^2)$ between $1-x^2$ and $1-x^2+x^4$.
The corresponding second and fourth moments are $1/(2N+3)$ and
$3/[(2N+3)(2N+5)]$, by integration by parts. Hence
$
0<\pi-C_N<\frac{3c_N}{2(N+1)(2N+5)}.
$

Put $u_N=-\log_{10}c_N$ and $n_N=\lfloor u_N\rfloor$.
The corrected endpoint has scaled error $O(1/N)$ for
$n_N\le n\le n_N+\lfloor\log_{10}N\rfloor$.
In contrast, $u_N$ is equidistributed modulo one: its consecutive
differences tend to the irrational $\log_{10}2$ by the term ratio.
For each nonzero integer $m$, telescoping
$e(mu_{N+1})-e(mu_N)$ shows that $(e(m\log_{10}2)-1)$ times
the average of $e(mu_N)$ tends to zero; apply Weyl's criterion.
Thus $10^{n_N}c_N=10^{-\{u_N\}}$ lies in $[1/4,1/3]$ on a set
of cutoffs of natural density $\log_{10}(4/3)$.
For those cutoffs, eventually the circle distance between
$10^{n_N}A_N$ and $10^{n_N}\pi$ is at least $1/4$.
A pointwise transfer at these starts must use the corrected phase
or estimate its rotation; this is not a bound on a Fourier mean.

### An increment-preserving control for corrected packets

**Proof sketch and experiment.** Let $a_i/D_i$ be a packet of reduced
scaled corrected endpoints, put $H=\gcd_i D_i$ and
$G=H/\operatorname{rad}(H)$, where $\operatorname{rad}$ multiplies the
distinct prime divisors. Translating every endpoint by the same $u/G$
preserves the *exact rational differences*, not just congruences.
It also preserves every reduced denominator: for each prime
$q\mid D_i$, $D_i/G$ is divisible by $q$, so the numerator changes by
a multiple of $q$. The local components at primes absent from $G$
are unchanged. For example this preserves all primes above
$\sqrt{2(N+K)+3}$ for cutoffs $N,\ldots,N+K-1$, by the factorial
valuation bound. Translating the target by the same amount keeps all
signed approximation errors.

For eight consecutive corrected endpoints starting at $N=1000$,
scale by $9\cdot 10^{301}$. The common denominator $H$ has 855 decimal
digits and $G$ has 17. To move the first phase $x$ to within $1/G$
below a desired phase $y$, take $u=\lfloor G\{y-x\}\rfloor$.
Exact rational checks with $y=.15$ and $.23$ place all eight phases
in $[.149999999999,.150000695967]$ and
$[.229999999999,.230000695967]$ respectively. This switches the
marked interval decision while preserving the increments and large
prime components. It does not preserve the absolute Bellard numerator
or show that $G$ grows on an unbounded sequence of cutoffs.

## A conditional count over the missing cofactor

**Proof sketch.** Split a scaled corrected endpoint into a fixed
prime part $R/p$ and a coprime cofactor part $b/Q$. For fixed $m$
and $0\le j<L$, set $\alpha_j=e(m10^jR/p)$ and
$Z_j(b)=\alpha_j e(m10^jb/Q)$. Over uniform $b\bmod Q$, if
$Q>|m|(10^L-1)/9$, then for each $\delta>0$,
$
\Pr\left(\left|L^{-1}\sum_j Z_j\right|\ge\delta\right)
\le 4\exp(-L\delta^2/4).
$
For real $v\in[-1,1]$, convexity gives $e^{tv}\le\cosh t+v\sinh t$.
Apply this to each real projection of $Z_j$. In the product of these
bounds every nonconstant term averages to zero: its frequency is
$m\sum_j \epsilon_j10^j$ with $\epsilon_j\in\{-1,0,1\}$, nonzero
by its largest term and strictly smaller than $Q$ in modulus.
The exponential moment is at most $(\cosh t)^L\le e^{Lt^2/2}$.
Use the four signed real and imaginary projections with threshold
$\delta/\sqrt{2}$. The bound allows arbitrary fixed $\alpha_j$ of
modulus one, so no independence of the prime phases is needed.

For $C_N$ above and $p=2N+3$ prime, the denominator of $C_N$ is
exponential in $N$ by the irrationality exponent $2$ and the
exponential upper error. Multiplying by $10^{n_N}$ loses at most
a polynomial factor: each $t_k$ has 5-adic denominator exponent
at most $\lfloor\log_5(2k+1)\rfloor$ by the factorial formula.
Removing $p$ still leaves exponential $Q$. For $L$ of order $\log N$
the count therefore applies, even after restricting to reduced
cofactor numerators: the bound increases by at most
$Q/\varphi(Q)=O(\log N)$ since every denominator prime is $\le2N+3$.
Thus almost all cofactors on these grids pass any fixed positive
two-mode cap. This says nothing about whether the actual cofactor
avoids the exceptional set. Separate phase averages and additional
prime residues are not a substitute for locating that numerator.

## A guard-digit bound for the real comparison

**Proof sketch from [Yu's Ridout bound](https://arxiv.org/abs/2612.11441).**
With $\|z\|$ denoting distance to an integer, every $\varepsilon>0$
gives, for all sufficiently large $t$,
$$
  \|9\cdot10^t\pi\| > 9^{-1-\varepsilon}10^{-\varepsilon t}.
$$
Indeed use the nearest integer $p$ and the unreduced denominator
$q=9\cdot10^t$ in Yu's estimate with numerator prime set empty and
denominator prime set $\{2,5\}$. The denominator's supported part is
$10^t$; multiplying the lower bound by $q$ proves the claim. In
particular, for $t=n+k$ the scaled value $9\cdot10^n\pi$ stays further
than $9^{-1-\varepsilon}10^{-k-\varepsilon(n+k)}$ from the entire
decimal grid $10^{-k}\mathbb Z$. Taking $k=3$ covers both boundaries
of J and all wrap points at once.

Thus for any fixed $\eta>0$, the exact Bellard enclosure at
$N=\lceil(1+\eta)(n+k)\log_2 10\rceil$ eventually certifies the
$k$-digit block at every such shift: its scaled error is at most
$9\cdot10^n\,2^{1-N}\le18\cdot10^{-k-\eta(n+k)}$, smaller than the
grid clearance with $\varepsilon=\eta/2$. This gives a sufficient
asymptotic guard budget, not an effective cutoff or a bound by a
fixed number of extra digits. It removes one reason a correct
cofactor computation might be inconclusive; it does not select a
side of either boundary or prove a late hit.

**Actual denominator growth (proof sketch).** The certified truncation
schedule above does not have bounded prime support. Fix $k,\eta$ with
$\eta>0$. For every fixed $K$, [Maynard's bounded prime
clusters](https://arxiv.org/abs/1311.4600) give arbitrarily large clusters
of $K$ primes in intervals of bounded length. For each such cluster
take the first $n$ for which $2N_n+1$ reaches its largest prime,
where $N_n=\lceil(1+\eta)(n+k)\log_2 10\rceil$. The increments of $N_n$
are bounded. Every prime $q$ of the cluster then satisfies
$N_n<q\le 2N_n+1$ for large clusters, and its offset
$j=N_n-(q-1)/2$ is bounded independently of the cluster's location.
Thus eventually $q>B_j$ for every member, and the top-prime formula
forces all $K$ distinct factors to survive in the reduced denominator
of $9\cdot10^nS_{N_n}$. They are each comparable to $n$.

In particular, even after deleting any fixed number of prime factors,
the remaining denominator exceeds $n^C$ along a subsequence for every
fixed $C$: choose $K$ larger than $C$ plus the deletion budget. This is
a worst-subsequence bound, not a density or phase result. It rules out
a uniformly bounded number of exact local pieces or a uniformly
polynomial-size exact cofactor on this schedule, but not estimating
their combined Archimedean contribution without reconstructing it.

## Test of simultaneous adelic tensor comparison

**Proof sketch, with exact finite controls.** Apply [OpenAI's simultaneous
adelic comparison, Theorem 1.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)
to a signed algebraic encoding of J. Let $\eta=\exp(2\pi i/2000)$,
let $z=\exp(2\pi i R/D)$ be the phase of a reduced Bellard shadow, and
set $w=\eta^{-289}z$ and $\kappa=\eta^{71}$. The real algebraic integer
$F=w+w^{-1}-\kappa-\kappa^{-1}$ is positive exactly when $R/D$ modulo 1
lies in J. The strict comparison is at the chosen complex embedding.

**What the comparison sees.** Factor $F=(w-\kappa)(w-\kappa^{-1})/w$.
If $D$ has two distinct prime divisors outside $\{2,5\}$, both endpoint
ratios $w/\kappa^{\pm1}$ retain them in their orders. For a root of
unity $u$ of order $m>1$, $1-u$ is a unit if $m$ is not a prime power:
its cyclotomic norm is $\Phi_m(1)=1$. Thus $F$ is a unit and *all*
finite-place scalar losses in Theorem 1.3 are zero. The same holds
for the two-leg tensor $\operatorname{diag}(1,F)$, which is integrally
equivalent to the identity at every finite place. The bounded-cluster
argument above yields arbitrarily late actual truncations satisfying
this unit condition. It gives no sign at the chosen embedding.

**Actual Bellard test, not a free residue completion.** At $N=67100$,
exact binary splitting puts the fractional parts of $9\cdot10^n S_N$
at $n=20000$ in $[.834708851891,.834708851892]$ (miss) and at $n=20039$
in $[.162248145268,.162248145269]$ (hit); the positive tail fits in
the same brackets. The top-prime residues $B_5\bmod134191=46124$ and
$B_{12}\bmod134177=51430$ show both encodings are units. Moreover the
reduced denominator at $n=20000$ is coprime to 10: the unscaled terms
have odd denominators, and Legendre's factorial formula bounds the
5-exponent of any term by $\lfloor\log_5(2N+1)\rfloor=7$. For the
same truncation the later phase is $z^{10^{39}}$. Since
$\gcd(D,2000)=1$, this is a Galois conjugation fixing $\eta$. Thus the
two actual values of $F$ have the same conjugate multiset but opposite
signs in the distinguished embedding. Averaging over embeddings
cannot distinguish these two decisions.

This rules out this scalar/diagonal application, not tensor methods
that genuinely couple successive truncations and retain a specified
real embedding. Reopen with a linked tensor and an embedding-specific
estimate that does not take the sign of $F$ as input. First require
opposite, certified decisions on the two exact controls above.

## Growing-window test and a marked sign certificate

**Proof sketch, with exact finite controls.** Use the same relative
schedule $N_j$ in two windows starting at $n$ and $n+d$. Put
$z_j=e(9\cdot10^{n+j} S_{N_j})$ and
$u_j=e(9\cdot10^{n+j+1}(S_{N_{j+1}}-S_{N_j}))$, where $e(t)=\exp(2\pi it)$.
Then $z_{j+1}=z_j^{10}u_j$. If the decimal scales clear the powers of 5
in the term denominators, all these phases have a common order $D$
coprime to 10. The automorphism with exponent $10^d\bmod D$ and
$1\bmod 2000$ carries the whole tuple, including individual term phases
and corrections, to the second window. The same holds for any rational
algebraic construction from the tuple and the endpoint marker.
Consequently any conjugacy-invariant measurement of that construction
gives the same answer for both windows. This compares aligned
truncations; it does not rule out using the cost of changing the
truncation schedule in a specified embedding.

For $N_j=67100+4j$ and $j=0,1,2,3$, exact brackets of width
$10^{-12}$, including the scaled true tail, have lower endpoints
(in units of $10^{-12}$) as follows:

| Start $n$ | Lower endpoints |
| --- | --- |
| 20000 | 834708851891, 347088518919, 470885189194, 708851891942 |
| 20039 | 162248145268, 622481452685, 224814526857, 248145268573 |

To test whether a **marked** estimate supplies enough sign information,
take $c=.1445$, $t=2\pi(x-c)$ and
$
P(x)=(\cos t-.97523)\left|\sum_{j=0}^{13} a_j e^{ijt}\right|^2,\qquad
a=(208,407,588,743,866,951,995,995,951,866,743,588,407,208).
$
Since $\cos(.071\pi)<.97523$, $P\le0$ off J. Write
$C_h=\sum_j a_j a_{j+h}$, with out-of-range coefficients zero,
and $b_h=100000(C_{|h-1|}+C_{h+1})-195046C_h$.
Then $P=(b_0+2\sum_{h=1}^{14} b_h\cos(ht))/200000$,
$b_0=4377579904$, and $\sum_{h=1}^{14}|b_h|=222114102160$.
A bound of $.0098$ on the magnitudes of all the first 14 empirical
Fourier moments on the same window is sufficient for a positive mean;
a direct bound on the signed weighted mean suffices as well.
Frequency 10 can use the frequency-1 bound with a $2/L$ endpoint
correction for a true decimal-orbit window of length $L$.

The two marked four-step mean scores lie in $[-24060,-24059]$ and
$[297128,297129]$, respectively. These bounds use outward rational
interval arithmetic: reduce each cosine angle to $[-\pi,\pi]$,
use the degree-40 cosine series and its next term as remainder, and
allow a full bracket width times
$16\sum_{h=1}^{14}h|b_h|/200000$ for endpoint uncertainty.
This verifies the sign test on the controls, not a late-window estimate.

Degree 14 is minimal among positive-mean trigonometric polynomials
nonpositive off J: place a gap of a uniformly spaced 14-point grid
at $c$. The gap has width $1/14>.071$; the grid integrates every
polynomial of degree at most 13 exactly and all its points miss J.
This grid need not be invariant under multiplication by 10. A separate
invariant control is the uniform grid $(1+9j)/99$, $0\le j<11$:
it misses J between $10/99$ and $19/99$, has zero first ten moments,
and multiplication by 10 permutes it. Thus just forcing those ten
moments small, even for an invariant measure, is insufficient.

The missing input is a bound for the actual Bellard numerator in the
specified embedding on windows starting arbitrarily late. Reopen with
a new estimate for that input, not a norm invariant under the
conjugation above or further finite-digit scans.

## Direct two-frequency criterion for three recurrent digits

**Proof sketch.** This bypasses the specific interval for $9\pi$.
For each of $m=1,2$ it suffices to find arbitrarily late finite
windows $I$ of length at least 9 satisfying
$
\left|\frac{1}{|I|}\sum_{n\in I} e(m10^n\pi)\right|\le .410 .
$
The two frequencies need not use the same windows.

If a tail uses only $a<b$, set $h=b-a$. Its shifts have first
digit $d\in\{a,b\}$ and lie in $[d/10+a/90,d/10+b/90]$.
After multiplication by $m$, the two bands fit in a circular arc
of length $\|mh/10\|+mh/90$. For $h=1,\ldots,9$, take
$m=(1,1,1,2,2,2,1,1,1)$; the arc lengths in units of $1/90$
are $(10,20,30,26,10,30,34,26,18)$. Except for $h=7$, they
are at most $1/3$, giving a projection of at least $1/2$ on the
arc midpoint for every term.

For $h=7$ and $m=1$, let $x=\{10^n\pi\}$ and use projection
$-\cos(2\pi(x-(a+b)/18))$. Encode $a$ by 0 and $b$ by 1. For the
eight three-bit words in binary order, certified lower bounds on
this projection in units of $1/1000$ are
$(760,730,415,374,374,415,730,760)$. Indeed for the three-bit
word $uvw$, write $A=100u+10v+w$; then the cosine argument divided
by $2\pi$ lies in $7[9A-500,9A-499]/9000$. The endpoint closest
to zero gives the least projection; the bounds follow by bounding
$\pi$ with Machin's alternating series and using the cosine series
through degree 40 with the next term as remainder. Put
$g(00)=g(11)=0$ and $g(01)=g(10)=41$. Each lower bound is at
least $415+g(vw)-g(uv)$. Summing telescopes: the average projection
is at least $(415-41/|I|)/1000>.410$ for $|I|\ge9$.
An eventual one-digit tail is covered by enlarging its alphabet.

**Experiment.** For the two existing control starts $20000$ and
$20039$, length-9 Bellard windows with $N=67200$ and the factor of
9 removed give squared moment brackets, in units of $10^{-6}$:
$(20708,20709)$ and $(45266,45267)$ for the first start,
$(50030,50031)$ and $(132184,132185)$ for the second
(frequencies 1 and 2, respectively; endpoints included).
The positive Bellard tail was included before interval evaluation.
All four satisfy the criterion locally; these two finite controls
give no late-window theorem.

**One-mode controls.** Center at $(a+b)/18$. The balanced
mixture of constant-digit orbits and the alternating two-cycle
give centered coefficients $\cos(\pi mh/9)$ and
$\cos(\pi mh/11)$, respectively. Their signs differ for
$(m,h)=(1,5)$ and $(2,7)$, so an appropriate convex mixture
cancels the indicated mode. An irrational two-digit stream
realizes the mixture: concatenate stages of linearly growing
length, allocating the stage in the chosen proportions to
constant-$a$, constant-$b$, and alternating runs. Rounding and the
summed approximation error from the end of each run cost $O(1)$
per stage by geometric decay. Thus either individual average
can tend to zero on a two-digit irrational with any prescribed
finite prefix.

**A π-specific margin at the exceptional gap.** For a gap-seven
two-digit tail, let $D_I$ count equal adjacent pairs starting in a
window $I$, and put $A=-\cos(7\pi/11)$ (about $.415415$).
The same marked first-mode projection has sum at least
$
 A|I|+.260D_I-.055 .
$
Compare each shift with the alternating continuation of its first
digit. Its baseline is $A$. At an equal adjacent pair the three-bit
bounds above give a gain of at least $.730-A>.314$; more precisely
the nonconstant equal-pair words $001,110$ have projection above
$.733$, by the same endpoint check, so the gain is above $.317$ for
every equal pair. At any other shift, if the first equal pair is
$j$ positions ahead ($j\ge1$), the first differing decimal digit is
at position $j+2$. The loss in projection is at most
$2\pi(7/9)10^{-j-1}$. Charge that loss to the first equal pair.
The total charge per pair is below $.055$ by summing the geometric
series, and at most one pair beyond the window is charged. If there
is no future equal pair the baseline is exact. This gives the bound.

Under the gap-seven hypothesis for actual π, at most two words
alternate. Thus the [consequence of Yu's bound](20261213-ridout-word-frequency.md)
gives $D_{[N,2N)}\to\infty$, and a count $\omega(\log N)$ for prefixes
(after discarding the finite initial segment). The two rates differ.
The first moment modulus would therefore exceed $A+C/N$ on all
sufficiently late dyadic windows and $A+C\log N/N$ on all sufficiently
long prefixes, for every fixed $C$. An upper bound with the
corresponding $O(1/N)$ or $O(\log N/N)$ margin, along an unbounded
sequence, suffices when paired with a separate strict bound below
$1/2$ on arbitrarily late mode-2 windows. The other gap cases use
the $1/2$ projection directly. The exact alternating control has
first moment modulus $A$, but it has no equal pairs and does not
satisfy the Ridout premise. No such upper bound for π is proved here.

**Unconditional but small cancellation for actual π.** For any fixed
$m\ge1$, put $z_n=e(m10^n\pi)$ and let $M$ be its mean in a window
of length $L$. Then
$4L(1-|M|^2)\ge\sum |z_{n+1}-z_n|^2$, summing only internal jumps:
use the squared triangle inequality around $M$ and count each point
at most twice. If the first two digits of $\{9m10^n\pi\}$ differ,
the jump has modulus at least $2\sin(\pi/100)$, since the decimal
fraction lies in $[.01,.99]$. Apply the affine factor-separation
argument to $9m\pi$. The graph on equal-digit pairs consists of
ten isolated loops, so the number of differing adjacent pairs
tends to infinity on $[N,2N)$ and is $\omega(\log N)$ in prefixes;
discarding the last jump does not affect either rate. Consequently
$N(1-|M|^2)$ has those same respective lower growth rates. This
uses actual π but also holds for Ridout two-digit replacements;
it gives no constant upper bound below $1$ in the limit.

**Missing input.** Bound the two averages of the actual
unmultiplied Bellard phases $e(m10^n S_{N_n})$ at arbitrarily late
starts with margin. The transfer error per term is at most
$2\pi m\,10^n 2^{1-N_n}$. Neither interval recurrence for $9\pi$
nor either late-window bound for $\pi$ follows from the controls.

## Completion into a full orbit exceeds the Bellard precision window

**Proof sketch.** Let $Q_N$ be the reduced denominator of $S_N$.
The irrationality-exponent bound for π and $0<\pi-S_N<2^{1-N}$
give $\log Q_N\gg N$. The denominators tend to infinity since $S_N$
converges to an irrational. Legendre's formula shows that $Q_N$
divides the least common multiple of the odd integers up to $Y=2N+1$:
each term is odd in the denominator, and for each odd prime $p$ its
$p$-exponent is at most $\lfloor\log_p Y\rfloor$ (each floor difference
in the factorial quotient is 0 or 1). Thus $\gg N/\log N$ distinct
primes divide $Q_N$, even after excluding 2, 5 and the divisors of
a fixed harmonic $m\ge1$.

Let $P$ be the eventual decimal period of $m S_N$. Each remaining
prime $p$ has $d=\mathrm{ord}_p(10)\mid P$. For fixed $d\le\sqrt Y$,
there are $O(\sqrt Y)$ possibilities for $p$ since they all divide
$10^d-1$. For $d>\sqrt Y$, there are at most $Y/d$ since $p\equiv1\bmod d$.
Consequently $\tau(P)\gg \sqrt N/\log N$, where $\tau$ counts divisors.
The elementary inequality $\tau(M)=O_\varepsilon(M^\varepsilon)$
for every $\varepsilon>0$ now gives $P>N^A$ eventually for every
fixed $A$. Scaling by a power of 10 leaves the period unchanged.

The first omitted term gives $\pi-S_N\ge 2^{-N}/(2N+3)$ using
$\binom{2k}{k}\le4^k$ at $k=N+1$. A fixed absolute scaled-error
budget allows only $O(N)$ successive shifts, starting at any
$n\ge0$. Thus even a deeper fixed cutoff cannot make room for a
complete period in such a transfer window.

**A pointwise wrapped transfer still needs a different scale.**
Suppose $\|m10^{n+j}(\pi-S_N)\|\le\rho$ for each $0\le j<L$,
with fixed $\rho<1/11$. The centered errors satisfy $e_{j+1}=10e_j$:
their difference is an integer of magnitude at most $11\rho<1$.
For the starting error, use Yu's inequality with denominator
$q=m Q_N10^n$, denominator prime set $\{2,5\}$, and empty numerator
set. The nearest integer to $m10^n(\pi-S_N)$ gives a rational of
this denominator approximating π; multiplying the inequality by
$m10^n$ gives
$$
 |e_0|>m^{-1-\varepsilon} Q_N^{-2-\varepsilon}10^{-\varepsilon n}.
$$
Hence $L\le \varepsilon n+(2+\varepsilon)\log_{10}Q_N+O_{m,\rho}(1)$
eventually for every fixed $\varepsilon>0$. The least common multiple
bound gives $\log Q_N=O(N\log N)$ directly. In particular $L=o(P)$
if $n=O(P)$, including polynomially bounded starts in $N$.
This does not exclude cancellation of transfer errors in an average,
a larger wrapped tolerance, incomplete sums, or moving truncations.
The complete-subgroup result of
[Bourgain–Chang](https://math.ucr.edu/~mcc/paper/122%20NewExp.pdf)
also has a bounded-prime-support condition not available here.

## Research stop rule

Do not use the [finite-prime Ridout bounds alone](../negative/20261213-ridout-decimal-separator.md):
the same packing proof applies to a Cantor measure on any two allowed
digits, and keeps any chosen finite prefix. In particular a finite search
for hits cannot establish R3-9PI. Continue only with a π-specific input
that gives a certified late hit in the stated interval for every starting
cutoff, or with a different restriction on all two-digit tails.

[Xiang's special-value independence preprint](https://hexagonmath.org/2612.02052v1)
reports a joint algebraic-independence theorem including π (linked Lean
code not replayed here). Keeping the other generators fixed, their
field over the algebraic numbers and its algebraic closure are countable.
An uncountable two-digit continuation family with any finite π prefix
therefore contains a replacement preserving the joint independence.
This excludes the qualitative conclusion alone as a route to three
recurrent digits, not further use of effective analytic inputs.

## Why a bounded multiplier is not enough

For the same interval J = (109/1000, 180/1000), the sharp universal
adaptive bound is 82: every irrational x has **some fixed** m ≤ 82
with arbitrarily late hits of {m·10^n·x} in J. There are irrationals
for which **all** m ≤ 81 miss J at every shift. This is a `proof sketch`
with a reproduced exact integer check, not a Lean theorem.
[Mahler (1973)](https://doi.org/10.1017/S000497270004243X) supplies the
qualitative precedent for prescribed digit words, not this threshold.

- **Lower certificate.** Put K = [404/405, 1]. Prefixing either
  9989 or 9998 sends K strictly into K, with disjoint images.
  For each nonempty suffix U of either block, let p = 10^length(U),
  keeping U's length even if it has leading zeros. Each
  m(U+K)/p misses every (j+109/1000, j+180/1000) for 1 ≤ m ≤ 81
  and 0 ≤ j ≤ m. This is 648 interval checks by cross-multiplication.
  Each shift of an infinite concatenation starts at one of these
  suffixes and then another concatenation in K. The resulting Cantor
  set contains uncountably many irrationals, all with only digits
  8 and 9, both recurrent.
- **Upper certificate.** For M = 82, use denominator
  D = 1000·lcm(1,…,M). Merge the hole intervals with endpoints
  (1000k+109)/(1000m), (1000k+180)/(1000m) for 1 ≤ m ≤ M and
  0 ≤ k < m. Partition [0,1] at their endpoints and the tenths,
  closing the endpoint numerators forward under z ↦ 10z mod D.
  There are 354 open atoms. Retain the 51 atoms outside the holes.
  From (a,b), in integer numerator units with d = floor(10a/D),
  draw an edge to every retained atom contained in
  (10a−dD, 10b−dD). There are 99 edges. For each vertex, at most
  one of its outgoing neighbors can reach it again. Thus any
  infinite surviving path eventually follows a cycle. The first
  digit is constant on each atom, so surviving forever forces
  eventually periodic digits. All endpoints are rational, hence
  irrelevant for irrational orbits. If every m ≤ 82 hit only
  finitely often, an irrational orbit would survive after the
  last hit, a contradiction.

This result does not select m = 9 for π. Reopen this approach only with
a π-specific mechanism selecting that multiplier, or a new estimate
directly ruling out every two-digit π tail.

## A cross-constant transport test (2026-12-26, `proof sketch`)

The new [heat-flow preprint on Rudolph–Johnson rigidity](https://arxiv.org/html/2612.41089v1)
motivates comparing the actual base-ten orbit to its image under doubling.
It requires common invariance (and positive entropy for the rigidity
conclusion); neither is established for an empirical measure of $\pi$.
The two-digit rung instead admits the following direct quantitative test
that uses no ergodic-measure theorem.

Write $x_n=\{10^n\pi\}$, $\mu_N=N^{-1}\sum_{n<N}\delta_{x_n}$ and
$\nu_N=N^{-1}\sum_{n<N}\delta_{\{2x_n\}}$ (the orbit of $2\pi$).
Let $D_N$ count adjacent changes in the first $N$ decimal digits of $\pi$,
and use the Wasserstein-1 distance $W_1$ for circle distance. If $\pi$
has at most two recurrent digits, then
$$
N W_1(\mu_N,\nu_N)\ \ge\ D_N/45-O(1).
$$
Consequently $N W_1=o(D_N)$ along any unbounded subsequence,
or even $\liminf NW_1/D_N<1/45$, would prove three recurrent digits
and therefore four recurrent pairs. In view of
[Darling's Theorem D](https://hexagonmath.org/2612.03143v1),
$D_N\gg(\log N)^{5/4}/(\log\log N)^{3/4}$, so a bounded
unnormalized discrepancy would also suffice. This is distinct from
invariance of an unspecified weak limit, which permits sublinear changes.

**Exact geometry.** Suppose the tail alphabet is $\{a,b\}$, $a<b$.
Put $J=[a/10+a/90,a/10+b/90]\cup[b/10+a/90,b/10+b/90]$
on the circle. Every late phase is in $J$. A phase starting with the
crossing $uv\in\{ab,ba\}$ lies in
$[(10u+v)/100+a/900,(10u+v)/100+b/900]$. For every alphabet pair
one of the two doubled crossing intervals has circle distance at least
$40/900=2/45$ from $J$. This finite bound is verified exactly
(90 crossings, with the three neighboring periodic copies of both intervals):

```python
for a in range(10):
    for b in range(a+1, 10):
        J = [(100*a, 90*a+10*b), (90*b+10*a, 100*b)]
        dist = []
        for u, v in [(a,b), (b,a)]:
            l, r = 18*(10*u+v)+2*a, 18*(10*u+v)+2*b
            s = 900*(l//900)
            l, r = l-s, r-s
            dist.append(min(max(0, p+900*k-r, l-q-900*k)
                            for p,q in J for k in (-1,0,1)))
        assert max(dist) >= 40
        assert any((2*u + (v >= 5)) % 10 not in (a,b)
                   for u,v in [(a,b), (b,a)])
```

Use the 1-Lipschitz observable $g(y)=\mathrm{dist}(y,J)$.
It vanishes at every sufficiently late $x_n$ and is nonnegative
at every $\{2x_n\}$. The selected crossing occurs at least
$(D_N-O(1))/2$ times: after the fixed cutoff the two directions of
change alternate, with counts differing by at most one.
Summing $g(\{2x_n\})-g(x_n)$ and using the Lipschitz bound in
any transport coupling proves the claimed inequality. This checks
an alphabet geometry, not a finite scan of $\pi$.

Qualitatively, at least one of the crossing output digits
$(2u+\mathbf 1_{v\ge5})\bmod10$ is outside $\{a,b\}$;
the same finite enumeration verifies this. So inclusion of the
recurrent digit alphabet of $2\pi$ in that of $\pi$ would alone
suffice for the three-digit rung. Inclusion does not follow from
rational scaling or from the new heat-flow theorem. Two-digit
word-avoiders with positive change density also fail the transport
test, as the proof itself shows. The missing input is an actual
cross-constant estimate at the scale of $D_N$, not another
equidistribution statement for arbitrary seeds. No new recurrence
or local Lean proof is claimed.


## A finite three-multiplier recurrence theorem (2026-12-26, `proof sketch`)

For every irrational real $x$, **at least one of $x,9x,81x$ has three
distinct recurrent decimal digits and at least four recurrent adjacent
pairs.** In particular this holds for the family $\pi,9\pi,81\pi$,
without any new approximation hypothesis.

Indeed, if $x$ has fewer than three recurrent digits, it has exactly two,
say $a<b$. Discard the finite prefix containing all other digits; put
$h=b-a$ and encode the remaining digits by bits. Both crossings
$01,10$ recur, since both bits recur. At least one of $00,11$ also
recurs, since otherwise the tail alternates periodically. The exact
transducer above for $9x$ gives the respective outputs
$h-1,10-h$ and $0$ or $9$. If $2\le h\le9$, these three outputs are
distinct: the two interior digits sum to 9 and cannot be equal.
If $h=1$, the transducer is $D_1(u,v)=9u$, so $9x$ has exactly
the two recurrent digits 0 and 9. Apply the preceding case with
gap 9 to $9x$: then $81x$ has at least three recurrent digits.
All multiples remain irrational.

The recurrent-pair graph is strongly connected: beyond the last
transient pair, any recurring digit is followed eventually by any other.
A strongly connected graph on at least three vertices with at most
three edges must be a directed three-cycle (or cannot exist).
The corresponding decimal tail would be periodic. Thus the
three-digit conclusion implies the four-pair conclusion.

The last multiplier cannot simply be dropped: take any irrational
with a tail on two adjacent digits, for example an irrational
concatenation of blocks `11` and `12`. Its $9x$ has only the
recurrent digits 0 and 9. Such tails also occur in the
[Ridout control](../negative/20261213-ridout-decimal-separator.md);
the shared approximation properties do not select $x$ itself.
This finite-family statement is unconditional, but neither a
new occurrence in $\pi$ nor a proof of the active four-pair rung
for $\pi$. No further multiplier variants without a mechanism
selecting the original number.
