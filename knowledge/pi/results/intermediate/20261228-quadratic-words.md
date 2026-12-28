# Every word in quadratic images of quadratic-growth morphic expansions

**Label** — `proof sketch`. Fix an integer base $b\ge2$ and an irrational
$x$ with a morphic expansion of polynomial growth degree two. Let
$\widetilde x$ agree with its fractional digits except at
$O(N^{1/2-\eta})$ places through $N$, for some fixed $\eta>0$.
Let $F\in\mathbb Q[X]$ have degree exactly two. Allow also
$$
          y=F(\widetilde x)+\sum_{n\ge0}e_n b^{-n},
$$
where $e_n\in U^{-1}\mathbb Z$ for a fixed positive integer $U$, are polynomially
bounded, and have at most $O(N^{1-\epsilon})$ nonzero terms through
$N$ for some $\epsilon>0$. In the first $N$ fractional digits of $y$,

* **every fixed nonempty word** occurs $\gg N\log\log N/\log N$ times,
* for some fixed $t\ge1$ only $o(N)$ digit pairs at lag $t$ disagree,
* the distance in differing digits from **any fixed morphic word**
  of arbitrary growth is $\gg N\log\log N/\log N$.

The bounds hold for all large $N$ with constants allowed to depend
on the fixed data. The lag property implies failure of normality, since normality
would give disagreement proportion $1-1/b$ by counting length-$(t+1)$ words.
If $\pi$ lies within the stated digit distance of such an
**irrational** morphic $x$, all three conclusions hold for $\pi^2$
in the same base. For example, take the base-ten number with ones
at the positive square positions and zeros elsewhere. Its square
has every decimal word and is nonnormal. This follows directly
from the representation in the next section with $d=1$ and
$c_m=1$, without a morphic classification.

The result covers the asymmetric cases of the
[reflection test](20261228-tiling-reflection.md). It is a joint
restriction and leaves the expansion of $\pi$ alone open.

## A square with sparse additional coefficients

By the [row decomposition](20261228-tiling-reflection.md#computing-the-test),
for an integer $d\ge1$ we can write
$$
 x=a+\sum_{m\ge1} c_m b^{-Q(m)},\qquad Q(m)=\lfloor m^2/d\rfloor ,
 \qquad a\in\mathbb Q,\quad c_m\in\mathbb Q\ \text{periodic}.
$$
Indeed the nonconstant part of the row sum is a rational
combination of $\sum_{n\ge0} b^{-A n(n-1)/2-(C+j)n}$ for the
cumulative lengths $j$ in that notation. Take $d=8A$. Completing the square gives
$m=2An+2(C+j)-A$ with exponent $(m^2-(2(C+j)-A)^2)/d$.
Replacing this exponent by $Q(m)$ only requires a fixed rational
factor on this progression, as $m^2\bmod d$ is fixed there. Extend each progression to all positive
indices in its class, adjusting $a$. The period $M$ of the coefficient
list can be taken divisible by $d$. Irrationality ensures the list
is nonzero. The rest of the proof works for **any** such nonzero list.

Write $Z=x-a$, $\widetilde x=a+Z+R$ with $R$ the digit differences
including any integer part change. In $F(\widetilde x)$ keep only
$\alpha Z^2$ where $\alpha=[X^2]F$. All other terms are rational
combinations of $1,Z,R,ZR,R^2$. The support sizes through $N$ for
$Z$ and $R$ are $O(\sqrt N)$ and $O(1+N^{1/2-\eta})$. For products
multiply these bounds, since exponents are nonnegative. Thus for
some fixed $\nu>0,D\ge0$ and positive integer $B$ we have
$$
 B y=\sum_{n\ge0}(A_n+E_n)b^{-n},\qquad
 A_n=\kappa\sum_{Q(m)+Q(l)=n}c_m c_l,\qquad \kappa=B\alpha ,
 \tag{1}
$$
where $m,l$ run over positive integers and $E_n$ contains all
remaining terms, including $Be_n$. Choose $B$ to clear every
individual summand. Then $E_n$ is integral, $|E_n|\ll(n+1)^D$
and $\#\{n\le N:E_n\ne0\}=O(N^{1-\nu})$. Moreover
$\sum_{n\le N}|A_n|=O(N)$ and $|A_n|=O(\sqrt{n+1})$, since each
$m$ allows boundedly many $l$.

## Choosing the coefficient that forces a word

Let $m_*$ be the least positive index with $c_{m_*}\ne0$,
$a_*=2m_*^2$ and $r_*=m_*^2\bmod d$ in $[0,d)$. Fix a word.
On the circle the union of open cylinders with this word at some
offset $k\ge0$ is open dense, by appending the word to any prefix.
Intersect the translates by $-j/B$ for $0\le j<B$. Around one
point of the intersection choose an open arc $I$ and margin $\rho>0$
such that for each $j$ there is a fixed offset $k_j$ giving the
word for $u+j/B$ whenever $u$ is within $\rho$ of $I$. Indeed
choose one witnessing cylinder per $j$ and shrink the arc.

Choose fixed integers $h,J\ge1$ such that
$$
     \frac{T_*}{B b^h}\bmod 1\in I,\qquad
     T_*=4(J+1)\kappa c_{m_*}^2 .
$$
First take $h$ so the absolute step $4|\kappa|c_{m_*}^2/(B b^h)$
is smaller than the arc length. Then choose $J$ as large as desired
since the progression sweeps the circle in steps of this size,
in either sign.

The norm $a_*$ is nonsquare, so no Gaussian integer of this norm
lies on an axis. Choose $\delta>0$ so rotating any of these finitely
many points through any angle of magnitude at most $(J+2)\delta$
preserves its open quadrant. Call a rational prime allowed if it
is the norm of a Gaussian prime congruent to $1\bmod M$ with
argument in $(0,\delta)$, taking $\delta<\pi/4$. The number of
allowed primes in $(T,2T]$ is $\gg T/\log T$ by
[Mitsui's theorem in Kai, Theorem 1.2.1](https://arxiv.org/pdf/2209.11816#page=2)
on a fixed open rectangle scaled by $\sqrt T$ within the sector
and annulus. Each split prime has bounded multiplicity.

Choose a fixed allowed prime $P>2a_* M$, put $H=a_*P^J$, and
use pairs of allowed primes
$$
     2HM<p\le X^{1/20},\qquad X<pq\le 2X .
$$
Their count is $\gg X\log\log X/\log X$ by summing the estimate
for $q$ over $p$, using $\sum 1/p\gg\log\log X$ by dyadic summation.
They give distinct integer indices
$$
                  n=(Hpq-2r_*)/d
$$
because $P,p,q$ are $1\bmod M$, $d\mid M$ and $p<q$.
Writing $\gamma_P,\gamma_p,\gamma_q$ for the chosen Gaussian primes,
each Gaussian integer of norm $Hpq$ factors uniquely as
$$
 z_0\gamma_P^i\bar\gamma_P^{J-i}\gamma'_p\gamma'_q,\quad
 |z_0|^2=a_*,\quad 0\le i\le J,\quad
 \gamma'_v\in\{\gamma_v,\bar\gamma_v\}.
$$
Absorb units into $z_0$. Thus each positive ordered representation
of $a_*$ generates exactly $4(J+1)$ positive ordered representations,
preserving both coordinates modulo $M$. The sole positive
representation at $a_*$ with nonzero product of weights is
$(m_*,m_*)$ by minimality. Hence at norm $Hpq$ the contribution
to (1) is exactly $T_*$ at $n$ and zero elsewhere, since for these
nonzero products both square residues modulo $d$ are $r_*$.

For each fixed nonzero integer $j$, the number of pairs for which
$Hpq+j$ is a sum of two squares is $o(X\log\log X/\log X)$.
To see this take a fixed finite set of primes $r\equiv3\bmod4$ coprime
to $Hj$. Omitting $p$ in this set costs $O(X/\log X)$. Among unit
classes for $q\bmod r^2$, precisely $r-1$ give valuation one, so
proportion $1/r$ is forbidden. Count all primes $q$, dropping sector
restrictions, by the prime number theorem in fixed progressions.
This is uniform in $p$ since the modulus is fixed and $X/p$ tends
uniformly to infinity. Sum using $\sum_{p\le X}1/p=O(\log\log X)$
and then enlarge the finite set. Thus for any fixed $L$ all but a
negligible fraction of pairs have
$$
          A_n=T_*,\qquad A_{n+i}=0\quad(0<|i|\le L) .           \tag{2}
$$
Indeed each norm for index $n+i$ equals $d(n+i)+r+r'$ for
two residues in $[0,d)$, hence $Hpq+j$ with $|j|\le d(L+2)$.

## Controlling carries

We need bounded average tails on these sparse candidate indices.
For $1\le |j|\le C\log X$ with $C$ fixed and $p$ as above,
write $r_2(v)$ for the number of ordered signed representations as
a sum of squares. We claim
$$
 \sum_{\substack{q\ {\rm prime}\\ X<pq\le2X}} r_2(Hpq+j)
             \ll (1+|j|)\frac{X}{p\log X}.                     \tag{3}
$$
Here are details of the elementary upper sieve. Count points
$(u,v)$ in a square of side $O(\sqrt X)$ centered at zero with
$u^2+v^2\equiv j\bmod p$. There are at most $2p$ such residue pairs.
For primes $r\nmid 2Hpj$ up to $Z_0=X^{1/40}$ sieve out
$r\mid u^2+v^2-j$, since $q>Z_0$. The density is
$g(r)=(r-\chi_4(r))/r^2$, where $\chi_4$ is the nonprincipal character
modulo four. Indeed the split equation is a product equal to a
nonzero constant and the inert equation is a finite-field norm.
Extend $g$ multiplicatively on squarefree products of the sieve primes.
For any such $e$ the count imposing all congruences at $e$ is
$$
                Y g(e)+O(\sqrt X e+p e^2),\qquad Y\ll X/p,
$$
where $Y$ is the square's area times the density modulo $p$.
Count residue pairs modulo $pe$ with error $O(1+\sqrt X/(pe))$
per pair and at most $2pe^2$ pairs.

Put $\omega(r)=g(r)/(1-g(r))$ and extend multiplicatively on these same
products. Write $G=\sum_{e\le Z_0}\omega(e)$ over them, including one.
Then $G\gg\log Z_0/(1+|j|)$. Indeed $\omega(e)\gg1/e$ since
$r\omega(r)\ge1-2/r^2$. In the ordinary harmonic sum separate the
square part, costing at most $\zeta(2)$, and the forbidden prime
factors of the squarefree part, costing at most
$\prod_{r\mid2Hpj}(1+1/r)\ll1+|j|$.

Sum the majorant $(\sum_{e\le Z_0,\ e\mid u^2+v^2-j}\lambda_e)^2$,
where $\sum_{e\le Z_0,\ f\mid e}g(e)\lambda_e=\mu(f)\omega(f)/G$ for
every sieve product $f\le Z_0$. Möbius inversion gives $\lambda_1=1$
and $|\lambda_e|\le \omega(e)/g(e)\le e$. The main term is $Y/G$ by
$1/g(\gcd(e,e'))=\sum_{f\mid\gcd(e,e')}1/\omega(f)$.
The total error is $O(Z_0^4(\sqrt X Z_0^2+pZ_0^4))=o(X/(p\log X))$.
This proves (3).

Consequently among all candidate pairs the mean of
$\sum_{i>L}|A_{n+i}|b^{-i}$ is $O((L+1)b^{-L})+o(1)$.
For $L\ge2$ and $L<i\le 10\log_b X$ each coefficient uses boundedly many norms
with $0<|j|\ll i+1$, so apply (3) and sum over $p$. Further terms
are negligible by $|A_m|=O(\sqrt{m+1})$.

Fix $L>h+2$ sufficiently large. A positive fraction of the pairs
satisfy (2) and have this tail smaller than $\rho B b^h/2$.
Discard indices $n$ with any $E_m\ne0$ within $(D+10)\log_b X$
places. This loses $O(X^{1-\nu}\log X)$ pairs by distinctness.
Later $E_m$ have total absolute contribution $o(1)$ in units at $n$,
by polynomial growth. Thus
$$
        b^{n-h}y\equiv j/B+T_* /(B b^h)+\xi\pmod1,
        \qquad |\xi|<\rho
$$
for some residue $j$, because all terms through $n-h$ contribute
only the rational grid. The word starts at $n-h+k_j$ with digits
indexed from zero. Each start arises at most $B$ times. Taking
$X=dN/(4H)$ ensures all these words fit for large $N$.

## Lag disagreements and morphic comparisons

Write $D_t(N)$ for the number of $0\le i<N$ where digits at
$i$ and $i+t$ differ. The support of $A_n$ has density zero.
Indeed $dn+j$ must be a sum of two squares for some $0\le j<2d$.
At each prime $r\equiv3\bmod4$ not dividing $d$, valuation one
is impossible, removing proportion $(r-1)/r^2$ modulo $r^2$
for each fixed $j$. Apply the Chinese remainder theorem and
divergence of the sum of reciprocals of those primes, then take
the finite union.

Choose fixed $s\ge0,t\ge1$ with $B\mid b^s(b^t-1)$. For all but
$o(N)$ indices $0\le i<N$, $b^i y$ is within $1/(2B b^{s+t+1})$
of a rational with denominator $B$. Indeed truncate through $i$
and discard indices meeting the support of $E$ in the next
$(D+10)\log_b N$ places, leaving negligible tails from $E$.
For any fixed $L$ also ignore the $o(N)$ indices meeting the
support of $A$ in the next $L$ places. The remaining tails from $A$
in absolute value sum over $i<N$ to at most
$O((N+L+1)b^{-L})$ after scaling by $b^i$, by the cumulative
bound in (1). Let $L$ tend to infinity after $N$.
At such a rational the digits at $s,s+t$ agree, including in
either expansion at a terminating point. The stated radius crosses
no distinct boundary of either digit grid. Thus $D_t(N)=o(N)$ by
a bounded shift. On the other hand, using any word of length
$t+1$ with distinct endpoints gives $D_t(N)\gg N\log\log N/\log N$.

For a fixed morphic word, at each fixed lag $t$ the disagreement
count is either $\gg N$ or $O(N/\log N)$. Use the
[morphic normalization](20261228-morphic-powers.md) with nonerasing
output $\rho$ and substitution $\sigma$ prolongable at $a$.
On the prefixes $\rho\sigma^j(a)$ both the lengths $S_j$ and
the internal disagreement counts $F_j$ satisfy eventual constant
coefficient linear recurrences. Indeed take these statistics over
all reachable letters. Lengths use the incidence matrix and counts
use that same matrix plus an eventually constant vector, because
the cross-boundary contributions are determined by the stabilized
prefixes and suffixes of length $t$ and lengths capped at $t$.

Each nondecreasing nonnegative recurrence here is either eventually
zero or comparable to $\lambda^j j^d$ for some $\lambda\ge1$ and
integer $d\ge0$. In the exponential polynomial formula divide by
this dominant scale. The surviving leading sum of distinct unit
phases has absolute value bounded below somewhere in every bounded
run of length equal to its number of terms, by Vandermonde inversion.
Use monotonicity on the preceding run. Thus either $F_j\gg S_j$
or $F_j=O(S_j/j)$, since $F_j\le S_j$. Interpolate by monotonicity
and the bounded ratios of consecutive lengths, with $j\gg\log S_j$.
This proves the dichotomy. In either case the internal
lag counts for $y$ and the comparison word differ by
$\gg N\log\log N/\log N$, since restricting both digits to the
prefix changes a count by at most $t$. Each digit change affects
at most two comparisons.

## Optional strengthening

For **any fixed** integer $k\ge1$ the same proof gives
$\gg N(\log\log N)^k/\log N$ for both lower bounds.
Take $p$ to be a product of $k$ distinct allowed primes in
$(2HM,X^{1/(20k)}]$. Replace $4$ in $T_*$ and its step by
$2^{k+1}$ and $J+2$ in the angular condition by $J+k+1$.
The sum of $1/p$ over these products is comparable to
$(\log\log X)^k$, by expanding the $k$th power and removing
repeated factors using convergence of the reciprocal square sum.
Omitting products divisible by any fixed prime loses
$O((\log\log X)^{k-1})$ in this sum. The sieve changes only by
fixed factors, since the number of residue pairs modulo $p$ is at
most $2^k p$ by the Chinese remainder theorem and the excluded
prime factors of $p$ cost at most $2^k$ in the harmonic bound.
The large prime $q$ is still distinguished by size, so distinctness
and all counting arguments persist.
