# Which Salikhov observations distinguish the center?

**Label** — proof sketch. Use decimal logs and $R_m,g_m$ from
[noisy grids](20261229-noisy-grids.md). There exists a **single** irrational
decimal $x\in[3,4]$ with just $00,01,10$ recurrent, with the
following properties. The denominators and prime sets are the
actual ones throughout.

* With the nearest multiples of eight to $g_m x$ as numerators,
  the [remote-list counts and all three rarity bounds](20261229-remote-lists.md)
  hold with the same rates, including the simultaneous assertion
  for all windows of all centers of almost all lists. The
  [small rational representative](20261229-small-shell.md)
  exclusion holds on **every** large row for these observations.
  The wider-shell test against moving rational templates even
  works on every large row up to denominator $10^{0.02m}$.
  Nevertheless the distinguished center needs zero substitutions
  on $[6N,8N)$.
* With the larger allowed tolerance $5\cdot10^{0.06m}$ we can
  retain the **actual polynomial values** for every
  $31m/8<p<4m$ in every row. This is one eighth of the shell
  by log weight, including for each large prime the entire initial
  stretch $p/4<m<8p/31$. The same rarity, moving-template and
  zero-substitution conclusions hold. The small representative
  exclusion now holds with the original density-one quantifier.
  In both versions the multiplier bound in the small-shell note
  holds on every sufficiently late row with $x$ in place of $\pi$.
  The strip version can also have uniform additive cancellation
  for **every** prime and every fixed number of consecutive rows
  off the strip, after undoing the polynomial normalizations.
* There is a sharp threshold for recovering a **fixed** center
  $x\in[3,4]$ with lifts in $8\mathbb Z$ just from a strip
  $(4-\rho)m<p<4m$, $0\le\rho\le1$,
  with tolerance $5\cdot10^{tm}$, $0\le t\le0.06$. If
  $\rho\log e<t$ every center has matching lifts there on all
  late rows. If $\rho\log e>t$ only $\pi$ does. At constant
  tolerance even the **homogeneous recurrence checks** at
  eighteen common primes per four rows suffice eventually, using
  one coherent sequence of lifts across the overlapping tests.
  No boundary assertion is needed.

These are comparisons with modified observations. In both
examples the extra weight of true matches beyond the prescribed
strip is $o(m)$ per row. The [full-shell conjecture](20261229-remote-lists.md#a-test-of-the-exceptional-set)
for the original polynomial data is unaffected.

## Why the list statistics transfer exactly in the interior

Take any reference $x\in(3,4)$ and integers $a_m\in8\mathbb Z$
within $5\cdot10^{tm}$ of $xg_m$. Use observations $a_m\bmod p$
on $3m<p<4m$ and the usual total mismatch budget $0.03N$.
On $N\le m\le M=\lfloor\tau N\rfloor$, $\tau\ge2$ fixed,
every passing list eventually has the form
$$
                      r_m=a_m+d g_m .                            \tag{1}
$$
Indeed apply the noisy-grids argument to $y=r-a$. It is integral,
approximates $(x'-x)g$ at tolerance $10\cdot10^{tm}$ for the
passing center $x'$, and is zero modulo the matched primes.
This forces the exact recurrence on $y$, regardless of whether
$a$ satisfies it. The same determinant argument with $R,g,y$
gives $y=cR+dg$. The constant doubled in the tolerance costs
$o(N)$ in the logarithms. The first prime seeds above $4N+24$
now divide the numerator of $c$ instead of $c-1$ outside
the same exceptional weight. Thus $c=0$.

The allowed increments are exactly the $dg$ in $8\mathbb Z$
coordinatewise for which
$$
         \sum_{m=N}^M\ \sum_{3m<p<4m,\ p\nmid dg_m}\log p
                       \le 0.03N
$$
and $x+d+I$ meets $[3,4]$, where
$$
     I=\{v: |a_m-(x+v)g_m|\le 5\cdot10^{tm}\text{ on all rows}\}.
$$
Here $0\in I$ and $|v|\le10\cdot10^{tM}/g_M$. This describes
the same set of increments independently of the observations
apart from the endpoint clipping. In particular the denominator
and noise bounds on $d$ in noisy grids give the same upper count
and $d=0$ for $\tau>3/\ln 4$. Its shift $S$ gives the same
lower count. At $\tau=2$ the step $s$ and grouping of remote
lists are unchanged, with the same $Q+O(1)$ lists per group.
The perturbation after shifting by $j$ decimal places is now at
most $10^{j-8.76N+o(N)}$, still $o(10^{-T})$ whenever $j+T\le8N$.
Thus the two-piece multiplicity proof and all its counting
consequences apply. In particular the rarity estimates themselves
do not test the origin of the reference observations.

## A control retaining a strip of actual polynomial values

Use the decimal with integer part 3, zeros in even positions
starting from position zero and independent fair bits in odd
positions. Almost every such $x$ works. Hence it can simultaneously
have the [all-base cofactor and Subspace Theorem properties](20261228-cofactor-controls.md)
of that law, under the same specialization input. A computable
choice for the shell and list statements alone is described below.

Use either $(t,\rho)=(0,0)$ or $(0.06,1/8)$. Put
$T_m=\prod_{(4-\rho)m<p<4m}p$, and take $a_m$ nearest $xg_m$
in the class $R_m\bmod 8T_m$. Only the strip residues and the
known divisibility by eight are needed. Then
$|a_m-xg_m|\le4T_m\le 4\cdot10^{tm}$ eventually by the prime
number theorem, also trivially when $T_m=1$.

For $d_0=(\log 2)/2>0.15$, all $A\ge1$ and all $u$,
$$
          \Pr(\|Ax-u\|\le v)\ll v^{d_0}.                          \tag{2}
$$
Condition on $\lceil\log A\rceil$ digits. At most three intervals
of relative length $\le20v$ in a prefix cell are relevant for
small $v$. An interval of relative length $10^{-l}$ costs at
most $3\cdot2^{-\lfloor l/2\rfloor}$ conditionally by the next
$l$ digits. A constant $10^4$ in (2) more than suffices.

Let $P$ be any product of primes in $3m<p<4m$ outside the
strip. Agreement of $a_m$ with a prescribed integer modulo $P$
fixes one class modulo $8T_m P$ by CRT. Apply (2) with
$A=g_m/(8T_m P)$ and $v=1/(2P)$ to bound its probability
by $O(P^{-d_0})$. The same applies to fractions with denominator
prime to $P$. There are $O(P^{0.08})$ fractions of height
at most $P^{0.04}$ in ordinary multiplicative height. Include
also the one target $R_m$. There are $10^{o(m)}$ possible products.
Thus almost surely, simultaneously for every fixed $\delta>0$,
on every sufficiently late row none of these matches holds with
$\log P\ge\delta m$, by summability.

For the first control this excludes all subexponential rational
representatives with missed weight at most $\eta m$ for any
$\eta<\log e$. For the second, a match would need positive linear
log weight inside the retained strip. There it is an actual match
to $R_m$, excluded on a density-one set by small shell for each
fixed height function and $\eta$, using a slightly larger $\eta$
if necessary. The extra match assertion for $R_m$ follows as well.
Independently, for products from the **entire** shell, (2) gives
$$
        \|qg_m x/P\|>P^{-0.95}\qquad (1\le q\le P^{0.05})
$$
on all sufficiently late rows with $\log P\ge\delta m$.
Indeed the probability cost per product is $O(P^{0.05-0.95d_0})$.
This proves the claimed multiplier assertion even with the strip.

## Wider shells with moving rational templates

Use $a_m\bmod p$ also at $2m<p\le3m$. Suppose a rational $u/q$,
$1\le q\le10^{0.02m}$, and integer $r$ satisfy
$|r-(u/q)g_m|\le 5\cdot10^{0.06m}$ and match these observations
on $2m<p<4m$ outside weight $0.03m$. The product $P$ of matched
primes has $\log P\ge0.835m$ eventually. Since $4^m g_m=D_m u_m$
is divisible by $P$, multiplication by $4^m q$ gives
$$
            \|4^m q g_m x/P\|\le 10\cdot4^m10^{0.08m}/P .
$$
This uses $|a_m-xg_m|\le4\cdot10^{0.06m}$ and does not lose
primes dividing $q$. By (2) and the union bound the probability
on row $m$ is at most
$$
       10^{(0.02-d_0(0.835-\log4-0.08))m+o(m)} .
$$
The exponent coefficient is below $-0.003$, giving the assertion
by summability.

For a computable choice let $k_m$ count primes in $(2m,4m)$.
In the first two probability estimates for products use
$\log P\ge100(k_m+\lceil\sqrt m\rceil)$. In the wider test only
use products with $\log P\ge0.835m$ and rows with $2^{k_m}\le
10^{0.001m}$. Test the displayed necessary norm inequality
directly. Skip any individual test with $A<1$ in (2).
All cutoffs have the claimed eventual scope by the prime number
theorem and the growth of $g_m$. The bounds above with at most
$2^{k_m}$ products give a computably summable tail, for instance
$10^8(10^{-5\sqrt m}+10^{-0.001m})$ per row including both
controls. Also forbid a marker-free dyadic band, a summable
extra restriction. Each finite union has computable measure by
prefix approximation since the interval endpoints are algebraic
and the law has no atoms. Start sufficiently late for total cost
below one. Use closed necessary intervals for all tests. At step
$j$ find a strictly deeper cylinder disjoint from the first $j$
tests and of positive remaining measure. Such cylinders exist by
openness of the finite complement, and positivity can be certified
by increasing precision. This gives the claimed computable choice
for the shell and list statements. It is irrational because a
rational $x=u/q$ would eventually pass the wider test by $r=a_m$.
Infinitely many isolated ones and infinitely many double zeros
then follow, since otherwise the digits would be eventually periodic.

## Strong cancellation outside the retained strip

For this additional assertion in the strip version, add to the
nearest CRT lift $8T_m L_m$, with independent $L_m$ uniform on
$\{0,\ldots,\lfloor10^{0.003m}\rfloor\}$ and independent of $x$.
Continue to denote the lifts by $a_m$. Since
$(\log e)/8+0.003<0.06$, the tolerance is still met.
Conditional on any sequence of $L_m$, the argument with (2) is
unchanged. Only the prescribed residue of the nearest lift shifts
in the CRT calculation. This proves the earlier conclusions almost
surely. The additional assertion is for this probabilistic choice.

For $3m<p<4m$ write $U_{m,p}$ for the inverse of the known unit
in the [polynomial formula](20261229-shell-residues.md#the-observed-residues),
so $U_{m,p}R_m=V(m,p)\bmod p$ for large $m$. Put
$Y(m,p)=U_{m,p}a_m\bmod p$ and $e_p(t)=\exp(2\pi\mathrm i t/p)$.
Almost surely for every fixed $d\ge0$, uniformly over primes $p$,
nonzero $h\in\mathbb F_p^{d+1}$ and intervals $I\subset[N,2N)$
of integers with $3(m+d)<p<4m$ on $I$,
$$
 \sum_{m\in I} e_p\Big(\sum_{j=0}^d h_jY(m+j,p)\Big)
 =
 \sum_{\substack{m\in I\\31(m+d)/8<p}}
        e_p\Big(\sum_{j=0}^d h_jV(m+j,p)\Big)
       + O_d(\sqrt{N\log N}).                                   \tag{3}
$$
Thus the true observations need only be understood on the
retained part for a local cancellation bound to persist in this
three-pair example. There is no claim of independence across
the whole prime set on one row.

Indeed condition now on $x$. Off the strip $8T_m$ is a unit at
$p$, so every nontrivial character of $Y(m,p)$ has mean of
modulus at most $p/10^{0.003m}$ by grouping complete periods.
There are at most $d$ summands crossing the strip boundary.
In the entirely unretained interval every summand has exponentially
small mean, and the summands in each residue class modulo $d+1$
are independent. Apply the bounded-variable exponential tail bound
to real and imaginary parts on each class. The probability of
exceeding $C_d\sqrt{N\log N}$ is at most $N^{-d-8}$ for $C_d$
sufficiently large. There are $O_d(N^{d+4})$ choices, since
$p<8N$, so summation proves (3). By Fourier expansion of an
interval on $\mathbb F_p$, whose normalized coefficients have
absolute sum $O(\log p)$ by the geometric series, the off-strip
linear forms also have error $O_d(\sqrt N(\log N)^{3/2})$ in
interval counts against the uniform law, for every interval.

## A local diagnostic for fixed-center recovery

Below the strip threshold the nearest CRT construction works for
every $x$, since $4T_m<5\cdot10^{tm}$. Above the threshold take
any witnessing integers on every sufficiently late row. The
integer recurrence vector of [grid rigidity](20261228-grid-rigidity.md#why-approximate-hits-obey-an-exact-recurrence)
on four rows has coefficients $O(m^{17})$. Its evaluation on the
lifts is divisible by the common strip primes by comparison with
$R$, but has size $O(m^{17}10^{tm})$ by subtracting $xg$.
The common strip has log weight $(\rho\log e)m+o(m)$, forcing
the recurrence exactly. At $t=0$ it even suffices for the
evaluation to vanish modulo any eighteen distinct common shell
primes, without the individual residues.

The determinant collapse in (1), which only needed the recurrence,
integrality and size bound up to the point $r=cR+dg$, gives this
representation on every sufficiently late $[N,2N]$. The coefficients
are fixed rationals by overlap and independence of $R,g$ on
three consecutive rows. The two-adic bound
$v_2(d)\ge4N-o(N)$ of noisy grids gives $d=0$. Since the lifts
belong to $8\mathbb Z$, the [numerator gcd](20261228-salikhov-gcd.md)
forces $c$ integral. Passing to the limit gives $x=c\pi$ and
$x\in[3,4]$ forces $c=1$. Thus exact recovery really does use
cross-row information that the rarity and small-shell properties
can all leave undetected.
