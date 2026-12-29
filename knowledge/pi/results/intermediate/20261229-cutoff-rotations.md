# Two rotations recoverable from the cutoff digits

**Label** — proof sketch, with exact finite checks. Take $A_n,B_n,m_n$
from [cutoff words](20261229-cutoff-words.md). Put
$\omega=\log_{10}(\Lambda/|\alpha|)$ and $\tau=\arg(\alpha)/(2\pi)$
with $\Im\alpha>0$. Use the [signed asymptotic](20261228-grid-words.md)
$$
  10^{m_n}(\pi-y_n)=H(n)+O(1/n),\qquad
  H(n)=K10^{-\{n\omega\}}\cos(2\pi(n\tau+\psi)).
$$
Below we certify $7<K<14$. The proof uses the externally checked
[Schanuel statement](https://math.mit.edu/~drew/schanuel/#Schanuel),
and for the quantitative bounds the
[integer Subspace Theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
as in [joint ranks](20261228-joint-ranks.md). No local formalization.

* If just three decimal pairs recur in $\pi$, there is **one fixed**
  $q\in\{1,2\}$ such that on every sufficiently long interval $I$,
  $$
       \left|\frac1{|I|}\sum_{n\in I}\exp(2\pi i q A_n/100)\right|
                           >0.126 .                             \tag{0}
  $$
  Thus two unweighted harmonic tests on a **single two-digit sample
  per approximant** suffice for a fourth pair, even allowing the two
  small values on separate subsequences. Both moduli were below
  $0.10$ at all six tested scales. We do not prove this persists.
* If just three decimal pairs recur in $\pi$, an approximate repeat
  of **two-digit** observations at **any** lag $r\ge1$ has
  $$
    \#\{0\le j<k:A_{n+j}\ne A_{n+r+j}\}
               \ge c k\|r\omega\|-O_\epsilon(k^\epsilon)             \tag{1}
  $$
  for every $k$, every sufficiently late $n$, and every $\epsilon>0$.
  Exact repeats require $r\ge k^{1-o(1)}$ as $k\to\infty$.
  More rigidly, every minimal subsystem of the two-sided limit
  sequences of $A$ has rotation by $(\omega,\tau)$ on the full
  two-torus as a continuous factor.
* Suppose additionally only finitely many recurrent rectangle lags
  exist. For **either stream**, all fixed word frequencies converge
  uniformly on intervals as their lengths tend to infinity. Exactly
  $\Theta(k^2)$ length-$k$ words have **positive limiting frequency**.
  Including all recurrent words gives $O(k^3)$. For the single bit,
  on **every** interval of length tending to infinity,
  $$
                \Pr(B_n\ne B_{n+185})<0.243                       \tag{2}
  $$
  eventually. This is a fixed two-sample test, without growing words
  or seven simultaneous inputs.
* If the digits of $\pi$ throughout $[m_N,m_{2N}]$ contain an interval
  of length $H\to\infty$ with period $p=1,2$ or $3$, then for each
  stream $P_D(N)\gg(\log H)^2$. No alphabet or recurrence hypothesis
  is needed here. In particular this gives a quadratic lower bound
  in $\log N$ for any polynomial-length periodic stretches. It does
  not give a power of $N$.

## What survives arbitrary three-pair tails

The four logarithms $\log(\Lambda/|\alpha|),\log 10,i\arg\alpha,2\pi i$
are rationally independent. Separate real and imaginary parts and
use irrationality of $\omega,\tau$ from grid words. All exponentials
are algebraic, so Schanuel gives algebraic independence. In particular
$1,\omega,\tau$ are rationally independent, and both frequencies
belong to the real curve-period field as quotients of logarithms.

Under three pairs the integer part of $10^{m_n}\pi$ modulo 100
is eventually one of $aa,ac,ca$ for distinct digits $a,c$.
Its fractional part lies in an interval of length $h/9$ where
$h=|a-c|$. Set $q=2$ for $h=4,5,6$ and $q=1$ otherwise. On the
circle of circumference 100 the three two-digit values multiplied
by $q$ have the same covering arc length as $\{0,qh,10qh\}$.
For $h=1,\ldots,9$ the shortest lengths $L_h$ are respectively
$$
                   10,20,30,28,10,20,37,28,19 .
$$
Adding the possible fractional parts and allowing the floor
error puts $q(A_n+H(n))$ in one fixed arc of length
$L_h+q(1+h/9)$ up to $o(1)$. Project the character onto the
midpoint of this arc. Undoing $qH(n)$ costs at most
$2\pi q|H(n)|/100$. Uniform equidistribution of the two rotations
on long intervals gives mean $|H|$ tending to
$2K\cdot0.9/(\pi\log10)$. The limiting lower bound is therefore
$$
         \cos\left(\frac{\pi(L_h+q(1+h/9))}{100}\right)
               -\frac{0.04q\cdot14\cdot0.9}{\log10}>0.126 .
$$
The two smallest bounds are above $0.1264$ for $h=7$ and $0.1271$
for $h=4$. This proves (0).

We use a strip estimate on this torus. In $k$ consecutive steps,
every product of an interval of length $d\le1$ and an arc of any
fixed positive length receives at least
$c k d-O_\epsilon(k^\epsilon)$ visits, uniformly in the initial
phase. This works also with $\omega/p$ for fixed positive integer $p$.
Write $\gamma=\omega/p$. For each bounded integer $j$,
$$
       \|a\gamma+j\tau\|\gg_{\epsilon,j}(1+|a|)^{-1-\epsilon}
            \qquad ((a,j)\ne(0,0)).
$$
For $j=0$ use the irrationality exponent input of grid words. Otherwise
use the Subspace Theorem at infinity on $(a,m,1)$ with rows
$(a\gamma-m+j\tau,a,1)$ evaluated there, $m$ nearest. A fixed rational
relation for unbounded $a$ would contradict $m/a\to\gamma$. For
$|a|\asymp L$ the reciprocal distances thus sum to
$O_{\epsilon,j}(L^{1+\epsilon}\log(2L))$ by spacing using $j=0$.
Minorize the arc by a fixed translated trigonometric polynomial with
positive integral, obtained by uniform approximation from below of a
continuous bump. Multiply by a nonnegative tent of height one on the
first interval. Its Fourier coefficients are $O(d/(1+|a|^2d^2))$.
The geometric sum bound and dyadic summation give error
$O_\epsilon(d^{-2\epsilon})$ for small $\epsilon$. Use $d\ge1/k$
and adjust $\epsilon$, or use the trivial bound for smaller $d$.

Equal observations at two late starts therefore require
the corresponding difference of $H$ to have distance at most
$1+h/9+o(1)$ from
$$
                 100\mathbb Z+\{0,\pm h,\pm9h,\pm10h\}.
$$
For $h=1,2,3$ respectively, the values $3,3.6,1.5$ violate this
condition with a fixed margin. For $4\le h\le9$ use $2.25$.

Let $\delta=\|r\omega\|>0$. Exchange the two samples so the horizontal
phase increment is $-\delta$ modulo one. On $0<u<\delta/10$ the
difference of the two signals as a function of angle is a sinusoid
of amplitude at least $7(10^{-1/20}-10^{-1/2})>4$. Its derivatives
in both variables there are bounded absolutely. A rectangle of width
$\gg\delta$ and height $\gg1$ inside the strip therefore forces an
unequal observation, by using the indicated forbidden value at the
midpoint in $u$. This proves (1) by the strip estimate. Use the
irrationality exponent of $\omega$ for the return-distance claim.

For the factor statement lift the limit sequences to the compact
joint limit space with the two phases at the origin. Both shifts
act by homeomorphisms, with torus translation on the phases. Over
any minimal component take a minimal joint lift. Two points above the
same sequence with difference $z$ in phase make the lift intersect
its translate by $z$, hence invariant under that translation by
minimality. A nonzero horizontal difference is impossible by the
open rectangle argument above and density of the rotation. For a
nonzero vertical difference take a multiple with distance at least
$1/3$ to zero. At $u$ near zero the sinusoidal difference now has
amplitude greater than four as well. This gives the same contradiction.
Thus projection to the sequence is injective on the minimal lift,
so its continuous inverse followed by the phase projection gives the
claimed factor. No continuity of the floor at edges was assumed.

## Periodic stretches and sparse exceptions

By [fixed rectangles](20261229-fixed-rectangles.md), in the sparse
case the digits have a common periodic background of period $p\le3$,
apart from bounded clusters with separations tending to infinity.
The phase may change at clusters. On a purely periodic stretch let
$Y_s$ be the two-digit integer ending at phase $s$ plus the infinite
periodic continuation as a decimal fraction. We allow a continuation
of all nines. The resulting coding on
$(\mathbb R/p\mathbb Z)\times(\mathbb R/\mathbb Z)$ is
$$
   F(u,v)=\left\lfloor
   \frac{Y_{\lfloor u\rfloor}-K10^{-\{u\}}\cos(2\pi v)}q
                     \right\rfloor\bmod M ,
   \qquad(q,M)=(1,100),(5,2)
$$
for $A,B$ respectively. Use rotation by $(\omega,\tau)$. The initial
phase absorbs the alignment of the periodic stretch. Fixed word cells
have boundary of area zero. Equidistribution is uniform in initial
phases by the geometric sum for every fixed nonconstant character.
Discard fixed neighborhoods of each defect, of vanishing density on
all long intervals. The remaining segments are long except for a
vanishing fraction, and truncation of the periodic tail after $L$
digits costs at most $10^{-L}$. Discard the corresponding neighborhoods
of the coding boundaries, then let $L$ tend to infinity. This gives
the stated uniform frequencies, equal to Haar areas of the cells.

For (2), $|185\tau-3|<0.0374$ and $|185\omega-1086|<0.0008$.
The second integer is divisible by each possible $p$. At fixed $u$
the number of bit boundaries in $v$ is at most
$2(1+2K10^{-\{u\}}/5)$ by the two monotone half-circles. At fixed
$v$ each unit of $u$ has at most $2+0.9K/5$ boundaries, counting
the seam. Translating one axis at a time gives probability at most
$$
     0.0374\cdot2(1+2\cdot14\cdot0.9/(5\log10))
              +0.0008(2+0.9\cdot14/5)<0.243 .
$$

For the positive-frequency word count use one initial unit of $u$
at a time and the complex coordinate
$Z=K10^{-\{u\}}e^{2\pi i v}$. Put
$d_t=\lfloor\{u\}+t\omega\rfloor$. The phase seams are circles, and
the quantization boundaries are straight lines
$$
             10^{d_t}\Re(Z\lambda^t)=Y_s-jq,\qquad
             \lambda=\alpha/\Lambda ,
$$
with $s=(\lfloor u\rfloor+d_t)\bmod p$. Each $t<k$ contributes
boundedly many lines, since $d_t$ has at most two choices and all
amplitudes are bounded. The arrangement has $O(k^2)$ faces, including
edges and vertices.

For the lower bound choose a small open disk in this coordinate
about an interior parameter point with fractional first coordinate
near zero. Choose a phase $s$ and threshold with
$0<|Y_s-jq|\le q$. At a translate with phase $s$ and fractional
horizontal coordinate near zero the amplitude exceeds $q$. There
are two angular translates placing the center on this threshold,
with nonparallel line normals since the level is nonzero and strictly
inside the range. Take two small open neighborhoods of these
translates. For times in either neighborhood the seam stays outside
the disk and just the selected threshold cuts it, by first shrinking
the disk and then the neighborhoods. Every pair from opposite
families intersects in the inner half of the disk. Each family
has $\gg k$ times by equidistribution. Distinct times have nonparallel
normals by irrationality of $\tau$. At most four selected lines concur,
by the exact five-boundary exclusion of cutoff words applied to the
same periodic tail, with $q=1$ or $5$. Thus there are $\gg k^2$
vertices and regions. Their sign patterns are distinct by convexity,
and changing side changes the symbol at that time. This proves the
quadratic lower bound.

The regions just counted contain disks of radius $\exp(-O(k))$ with
the same margin from every selected line. Indeed every normalized
line has algebraic coefficients in a fixed number field, with heights
$O(k)$ logarithmically, and normal length between $1/10$ and $10$.
The same height bound for intersections, the norm bound on nonzero
values and nonzero determinants give this scale for distances to
nonincident lines and angles at each vertex. Use the sectors at
the vertices in the inner half of the disk. More explicitly, on
inserting a line the consecutive intersections in that inner disk
give at least as many new regions touching an inner vertex as there
are distinct such intersections, and later subdivision preserves
at least one such region for each earlier one.

Now work in the first half of a period-$p$ stretch of $H$ digits,
discarding the first two positions. There are $\gg H$ consecutive
cutoff starts, with errors $O(H^{-1}+10^{-H/4})$ for $k\le c\log H$
observations. The two-torus orbit of these starts hits every disk
of radius $H^{-1/10}$ for large $H$. Indeed for integer
$(a,j)\ne(0,0)$ and $V=\max(|a|,|j|)$ the Subspace Theorem gives
$\|a\omega/p+j\tau\|\gg V^{-3}$. Use the small linear form and
two coordinate forms at infinity. On each exceptional rational
subspace repeat with the restricted form and enough coordinate
forms in integral basis coordinates. Independence with one excludes
a zero of the restricted form on any nonzero rational vector.
For a product of two fixed smooth bumps scaled to side $\eta$,
the coefficient bound $O(\eta^2(1+\eta V)^{-6})$ and the geometric
sum give unnormalized error $O(\eta^{-3})$ against main term
$\asymp H\eta^2$. The coordinate transformation has bounded inverse
derivatives in the disk. Taking $c$ small enough therefore realizes
all the preceding distinct patterns on actual observations. Extend
to the required length $\lceil\log_M N\rceil$ on the right, reducing
$c$ if necessary.

For clarity, to count **all** recurrent words under the sparse
assumption, fix $k$ and take local limits in the decimal digits and
the two phases. At most one bounded cluster is visible in any such
two-sided limit. Through $Ck$ future digits there are $O_C(k)$
possible strings including two preceding digits. For each string
use the same circles and lines, now taking the two-digit value
with its tail truncated at the common endpoint. It depends only
on $d_t$ and the fixed string. Include both edges of an
$O(10^{\lceil k\omega\rceil-Ck})$ neighborhood at each threshold.
Choose $C$ large enough that at most four times can be ambiguous,
by the short-block lemma of cutoff words with $N$ there taken
exponentially large in $k$. Equivalently take a sufficiently late
actual realization of each recurrent word. The arrangement still
costs $O(k^2)$ faces and the four ambiguities cost a bounded factor.
This proves the cubic bound.

## Bounding the actual amplitude

Take the polynomials $P_j$ and integral $I_n=a_n+b_n\pi$ of the
[signed asymptotic](20260906-salikhov-mod5-support.md).
Write $\rho=|\alpha|$, $I_n\sim n^{-1/2}(A\alpha^n+\bar A\bar\alpha^n)$
in the additive sense with error $O(n^{-3/2}\rho^n)$, and
$b_n\sim B n^{-1/2}\Lambda^n$, so $K=2|A|/B$.
For either solution $f$ form $v_n=(\sqrt{n+j}f_{n+j})_{0\le j<3}$.
Let $V$ have columns $(1,z,z^2)^T$ at $z=\Lambda,\alpha,\bar\alpha$,
$D=\operatorname{diag}(z)$, and $S=\operatorname{diag}(10^{11},1,1)$.
Then $W_n=SV^{-1}v_n$ satisfies
$$
              W_{n+1}=D(I+E_n)W_n,\qquad
              \|E_n\|_\infty\le85/n^2.
$$
Indeed, for $r_j=(-2048,138304,-2359989)_j$,
$$
  \left|\frac{108P_j(n)}{r_jP_3(n)}
                  \sqrt{\frac{n+3}{n+j}}-1\right|\le 1/n^2
$$
by the squared test below and positivity. Thus the companion error
is in its last row with entries bounded by $(19,1281,21852)/n^2$.
Put $L(t)=19+1281t+21852t^2$. The row sum of $n^2 E_n$ at $z$ is
at most
$$
 \frac{S_{zz}\big(10^{-11}L(\Lambda)+2L(\rho)\big)}
 {|z|\prod_{\xi\ne z}|z-\xi|},
$$
by the last column of $V^{-1}$. This is below 85 using
$21800<\Lambda<21900$, $0.029<\rho<0.03$, $0.0292<\Re\alpha<0.0294$
and $0.003<\Im\alpha<0.0031$, immediate from the bracket below,
$\rho^2=2048/(108\Lambda)$ and $2\Re\alpha=2359989/108-\Lambda$.

Set $n=1024$, $U=\sqrt n b_n/\Lambda^n$. For the $b$ solution the
finite ratios below imply
$$
 0.99<\frac{W_{n,\Lambda}}{10^{11}\sqrt n b_n}
 \le\frac{\|W_n\|_\infty}{10^{11}\sqrt n b_n}<1.02 .
$$
Use the inverse row at $z$ equal to
$(\xi\xi',-\xi-\xi',1)/((z-\xi)(z-\xi'))$ for the other roots
$\xi,\xi'$. Iterating forward divided by $\Lambda$ at each step,
the difference from the diagonal product has norm at most
$\exp(85/(n-1))-1<0.09$ by telescoping. Hence $0.89<B/U<1.12$.

For $I$ iterate **backwards**, multiplying by $\rho$ at each step.
The analogous difference bound is $\exp(86/(n-1))-1<0.09$ since
$\|(I+E_j)^{-1}-I\|\le86/j^2$ for $j\ge n$. In the limit this gives
$$
       0.91|A|\le |W_{n,\alpha}|/\rho^n \le1.09|A|.
$$
Indeed the normalized terminal vector tends to
$(0,A(\alpha/\rho)^j,\bar A(\bar\alpha/\rho)^j)$ up to $o(1)$.
The check below puts the three coordinates of $v_n/(\rho^n U)$
in $(9.27,9.28),(0.286,0.287),(0.008,0.009)$ respectively.
The inverse row at $\alpha$ therefore gives
$4.5<|W_{n,\alpha}|/(\rho^n U)<5.6$. For the upper bound use
$\sqrt{(0.287-0.0292\cdot9.27)^2+(0.0031\cdot9.28)^2}$
for the modulus of the second entry minus $\bar\alpha$ times the
first, and for the lower bound use its imaginary part. For inputs
$(x,y,z)$ the imaginary numerator $\Im\alpha\,(\Lambda x-y)$
cancels the factor $\Im\alpha$ in the denominator exactly in modulus. This proves
$7<K<14$.

Run `python workflows/experiments/pi_cutoff_harmonics.py`
with assertions enabled. Use `--fast` with gmpy2 for speed. The squared checks use nonnegative
forward differences at one through the degree bound 21. For the
small torus shifts direct interval substitution gives
$5.87027448<\omega<5.87027450$ and $0.0164181<\tau<0.0164183$,
using the tighter root bracket from the same bisection continued
to denominator $10^{16}$. One can use the alternating arctangent
series for $\arg\alpha$ and the series for
$\log x=2\operatorname{arctanh}((x-1)/(x+1))$ after extracting a
power of two to reduce each argument to $[1,2]$.

**Experiment.** For $[N,2N)$ the first two statistics are the
floors of a million times the two moduli in (0). The third is
the number of bit disagreements in (2). Repeat the three statistics
on the rounded square-marker replacement of cutoff words.

| $N$ | $q=1$ | $q=2$ | bit | control $q=1$ | control $q=2$ | control bit |
|---:|---:|---:|---:|---:|---:|---:|
|64|71449|17391|28|977878|914668|9|
|128|75868|46156|65|972869|897035|19|
|256|32250|96317|127|974702|904419|28|
|512|63247|23771|261|975179|905227|68|
|1024|40878|32716|537|975071|905246|134|
|2048|2841|28869|1021|975922|907889|257|

Use the same sample construction through index 4281 at precision
25150. To reproduce the two moduli on a list $V$ of observations
starting at index zero use the cosine routine in the same script. The degree-40 cosine
Taylor series at angles at most $\pi$ has error below $10^{-28}$.
Allowing also the scripted truncation of $\pi$ and flooring,
the scaled cosine errors are below ten units.

Infinitely many actual disagreement fractions above $1/4$ would
exclude the sparse alternatives. No unbounded assertion follows
from the samples.

## Why the signed phase alone gives no unconditional growth

Prescribe **any** sequence $a_n^*\in\{0,\ldots,99\}$, including a
constant. Beyond a fixed prefix, prescribe the three digits of $x$
from position $m_n-1$ through $m_n+1$ to be the padded residue
$$
              \lceil 10(a_n^*+H(n)+0.4)\rceil\bmod1000 .
$$
These blocks are disjoint with at least two intervening places.
Fill every other late place independently with zero or one.
Then $10^{m_n}x-H(n)$ lies modulo 100 between $a_n^*+0.4$ and
$a_n^*+0.6$. Round $x+y_n-\pi$ down to $m_n+3n$ decimal places
to obtain rational approximants. Their **entire** scaled errors
agree with the original ones up to $10^{-3n}$, yet they read
$a_n^*$ eventually. The real $x$ avoids four consecutive nines
on its tail.

One can retain the [sparse integer Subspace Theorem property](20261227-sparse-subspace.md)
over the countable field there, including $\pi,\omega,\tau$.
Indeed the prescribed-site proof with independent fair bits still
applies with the fixed digits above in place of fixed zeros. The gaps
between choice sites are bounded, the cylinder masses are unchanged,
and two branches differing first at a choice site have separation
at least $8/9$ of its place value because all prescribed digits cancel.
The conditional small-interval and interpolation bounds used in that
proof follow unchanged. This control does not have the actual rational
recurrence or simultaneous grid constraints.
