# Two independent readings at the same largest shell primes

**Label — proof sketch, conditional on Dirichlet GRH.**
Use the [Artin assertion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22706-L22724)
in [the correspondence](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L37684)
as a mathematical hypothesis. The trivial representation over
each cyclotomic field gives GRH for its Dedekind zeta function.
Its factorization into primitive Dirichlet functions and absence
of poles in the open strip then give Dirichlet GRH. This uses
the mathematical interpretation of the statements, with no Lean
verification of the transfer claimed here. For fixed $r$ the length in
[largest primes](20261229-largest-primes.md) rises from
$\asymp\log\log N$ to $\asymp\log N$, of optimal order by counting
possible starts, even on intervals $N^\theta$ for every $\theta>1/2$.
There is an additional independent observation in actual multiples
of $\pi$, with the same integer projectors on all rows.

Use $D_m,\Phi_m,R_m,g_m,V(m,p)$ from [shell residues](20261229-shell-residues.md)
and the [denominator coefficient](20261228-denominator-sieve.md).
Set
$$
 M_m=b_m/4^{m+1}=2^{\lfloor5m/2\rfloor-4-2m}\Phi_m u_m,
$$
a positive integer for large $m$. For a shell prime $p$ let $E_{m,p}$
be the unique integer in $[0,D_m)$ congruent to 1 modulo $p$ and
to 0 modulo $D_m/p$.

Fix $1/2<\theta\le1$ and any $\delta>0$. For fixed $r$ take
$L=\lfloor c\log N\rfloor$, with $c>0$ sufficiently small.
In $[N,N+N^\theta]$, at least $N^{\theta-\delta}$ starts $m$ realize
**any prescribed pair** of $r$ by $L$ decimal arrays, read as the
first digit after the decimal point in each row of
$$
 \frac{V(m+j,p_i)\bmod p_i}{p_i},
 \qquad
 \{ E_{m,p_i} M_{m+j}\pi\},\qquad 0\le j<L.
$$
Here $p_1>\cdots>p_r$ are the largest primes below $4(m+j)$,
unchanged across the block, and $D_{m+j}=D_m$ throughout.
Alternatively read $L$ leading fractional digits on row $j=0$ alone
in each coordinate. Both assertions allow any prescribed residue
class of $m$ modulo any integer $B\le L$.

For any fixed $0<\eta<1$, one can instead use
$$
 L=\lfloor(\log N)^{1-\eta}\rfloor,\quad
 r=\left\lfloor c'\frac{\log\log N}{\log\log\log N}\right\rfloor
$$
with $c'>0$ sufficiently small. The count here is $N^{\theta-o(1)}$.
If all primes are assigned the same pair of targets, one can take
$r=\lfloor c'\log\log N\rfloor$ with this same $L$ and count.

## Separating the two dyadic prescriptions

Let $t=\lfloor5m/2\rfloor$. The [grid approximation](20261228-grid-rigidity.md#why-approximate-hits-obey-an-exact-recurrence)
gives $|D_m M_m\pi-2^{t-4}\Phi_m R_m|<10^{-.15m}$ for large $m$.
Indeed every prime of $\Phi_m$ lies below $2m/3$ or in
$(3m/2,2m]$, so $\log\Phi_m\le(7/6+o(1))m$ in natural logs by the
prime number theorem, and $1.42-(5/2)\log_{10}2-(7/6)\log_{10}e>.15$.
Since $E_{m,p}=(D_m/p)h$ with $h(D_m/p)\equiv1\bmod p$, the second
observation is within $10^{-.15m}$ on the circle of the residue
divided by $p$ of
$$
 5\chi\,2^{-2m}V(m,p)
 = 5\chi\,(2/p)\,2^{-k-1}V(m,p)\pmod p,\qquad
 \chi=(-1)^{(p-1)/2}.
$$
Indeed the factor $20\cdot 2^{2-2m-t}$ in the shell residue
times $2^{t-4}$ gives $5\cdot 2^{-2m}$.
Here $(2/p)$ is the Legendre symbol, $k=(4m-1-p)/2$ and
$2m=(p-1)/2+k+1$. This uses the actual numerator identity.
The projectors have no target-dependent choice once the row is fixed.

As in [the dyadic calculation](20261229-largest-primes.md#a-dyadic-calculation-at-the-top-of-the-shell),
$V(m,p)$ is represented by $A_k/2^{e(k)}$ with $A_k$ odd,
$|A_k|\le\exp(O(k+1))$ and $e(k)=2k+v_2(k!)=3k-O(\log(k+2))$.
The two representatives thus have odd numerators $A_k$ and
$5\chi(2/p)A_k$, with respective dyadic exponents
$e(k)$ and $e(k)+k+1$. For either $A/2^f$, the circle value
equals $-A p^{-1}/2^f+A/(2^fp)$ modulo one, using a dyadic inverse.
The second term is $o(2^{-f})$ for $k$ at most a sufficiently small
multiple of $\log N$. Fixing the starting parity freezes both signs.

Start at $n$ and use candidate forms $p=4n-a_i$. Choose all
$a_i\in[.80H,.90H]$, separated by $>10T$, where $T$ is the total
number of trial rows and $H>200T$. Thus $k=(a_i-1)/2+2j$ for
$0\le j<T$. Every first exponent is smaller than every second by
$\gg H$ since $3(.45+.01)<4(.40)$. Within each list the exponents
increase by at least five at successive prescribed rows of a prime,
and by more than $5L$ between candidate primes. For the one-row
version require gaps of at least $L$ rows between trials, giving
jumps of at least $5L$. A fixed residue of $n$ modulo $2^v$ makes
$p$ range over one class modulo $2^{v+2}$, so for $f>v+2$ the
dyadic term fills a translated grid of $2^{f-v-2}$ points.
Read the exponents in increasing order, extending $n$ to a class
modulo $2^{f-2}$ at each step. The first jump also has ample room
after fixing parity and the two-part of $B$. Each grid reaches
the middle half of every desired decimal cell. The tiny errors
above do not affect the choices. Both lists cost together
only one modulus $2^{O(H)}$.

## Trials and prime counts

Fix $\rho>0$ smaller than $\min(\delta/4,(\theta-1/2)/5)$.
Use $K=\lceil \exp(C_0 r)\rceil$ candidate forms, increasing the
fixed $C_0$ as needed for Maynard below. Order candidates by
increasing $a_i$. Compress the
[trial construction](20261229-largest-primes.md#forcing-the-primes-without-knowing-which-forms-win)
using $s=\lceil r^r(1+r\log K)\rceil$ maps $[K]\to[r]$ such that
every increasing $r$-subset receives labels $1,\ldots,r$ in order
under some map. Independent uniform maps miss a fixed subset with
probability at most $\exp(-s/r^r)<K^{-r}$, so such maps exist.
Give each map a trial block padded to $B\lceil L/B\rceil$ rows.
Prescribe both targets indexed by the candidate's label at that
trial. For identical targets across primes one trial suffices,
prescribing every candidate. Thus $T\le 2L s$ in general, $T\le 2L$
in the identical case.

For the prescribed class $m\equiv v\bmod B$, $0\le v<B$, use
$a_i=4v+q_i$ with $q_i$ prime. For fixed $r$ take $H=C_K L$ for
a sufficiently large fixed $C_K$. Fixed proportional subintervals
and the prime number theorem supply the required offsets. In the
growing cases take $H=\lfloor(\log N)^{1-\eta/2}\rfloor$.
Choose $c'$ small so $KT\log H=o(H)$ and $K^2\log\log N=o(\log N)$.
These follow from $\log K=O(r)$, $\log s=r\log r+O(\log(r+1))$
and the two bounds for $T$.
Also require $K=o(\sqrt H)$ by decreasing the constant in $r$. Greedy selection from the $\gg H/\log H$ primes gives the offsets.

Use the odd CRT of the same construction. Impose $n\equiv v$
modulo the odd part of $B$ and all odd primes through $\sqrt{2H}$.
Among unintended odd offsets $a\in[-4T,a_K]$, every composite
$|a-4v|$ now yields composite $4n-a$. Each of the remaining
$O(H/\log H)$ offsets is killed by one new distinct prime between
$2H$ and $C H$ for large absolute $C$, imposing $4n\equiv a$
there. No candidate is killed. Combining all prescriptions gives
$n=Ju+b$, $J\le\exp(O(H))\le N^\rho$, $J\le b<2J$, by decreasing
$c$ in the fixed case. Also $J>H$ eventually. The forms
$4Ju+4b-a_i$ are admissible, since primes dividing $4J$ kill
none, and every other prime exceeds $K$.

Apply [Maynard, Hypothesis 1 and Theorem 3.1](https://arxiv.org/pdf/1405.2593#page=2)
with coefficient parameter 1, distribution exponent $\rho$ and
exceptional modulus 1. Take the interval of $u$ with
$N\le n\le N+N^\theta/2$, of size $Y\asymp N^\theta/J$ in
$[x,2x)$ with $x\sim N/J$. Its residue counts have error $O(1)$.
For each form [Dirichlet GRH, e.g. Lee (35) and partial summation](https://arxiv.org/pdf/2301.13457#page=22),
gives the prime count in a permitted class of $u\bmod q$ as the
logarithmic integral over its full image interval divided by
$\phi(4Jq)$, with error $O(\sqrt N\log^2 N)$. This applies since
the class corresponds to one reduced progression modulo $4Jq$.
The main term is the one at $q=1$ divided by
$\phi(4Jq)/\phi(4J)$, exactly as required. Summing the errors costs
$O(N^{1/2+\rho}\log^2 N)$, negligible even after the required
$(\log x)^{100 K^2}$ loss since $Y\gg N^{\theta-\rho}$.
The prime density parameter can be $1/3$ by the same estimate
at $q=1$ and $\log x/\log N\ge1-\rho-o(1)$.
Hence for sufficiently large $C_0$ at least $r$ candidates are prime
at $Y\exp(-O(K\log\log N))$ or more starts.

Discard $O(T\sqrt N\log N)$ starts for which a proper prime power
lies in $(4n,4(n+T)]$. This is negligible. There are no primes
there by the offset exclusions, so $D$ stays fixed. Use the trial
for the $r$ largest surviving primes. The map to its first row loses
a factor at most $T$. This proves all counts.

Without GRH the same independent pair of prescriptions works
for fixed $r$, $\theta>7/12$ and $L=\lfloor c\log\log N\rfloor$
by the earlier Maynard Theorem 3.4 argument, with
$N^\theta/(\log N)^{O(1)}$ starts.

The projections are essential. These are decimal readings of
specific integer multiples of $\pi$, and the underlying shell
primes have only $O(r\log N)$ log weight per row. The result gives
neither prescribed digits of $\pi$ itself nor prescription of the
fully normalized $R_m\bmod p$.

## Exact finite check

**Label — experiment.** Run with Python 3.10+ and assertions enabled.

    python -B workflows/experiments/pi_projected_rows.py

The [script](../../../../workflows/experiments/pi_projected_rows.py) uses the repository's rational recurrence, its modular
coefficient $V$, and outward-rounded Machin bounds for $\pi$.
For all 394 observations with $8\le m\le64$ and $3m<p<4m$, it
checks the exact reduced residue and bounds the distance from
$E_{m,p}M_m\pi$ to the corresponding rational lift by
$10^{-\lceil3m/20\rceil}$. At $m=35,36,37$ the same two largest
primes and projectors persist. The first digits across the three
rows are $093$ and $586$ for the raw and projected readings at
$139$, and $434$ and $534$ respectively at $137$.
