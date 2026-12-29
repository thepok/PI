# The exact length of a noisy run of polynomial residue tests

**Label** — proof sketch. Use the actual Salikhov $R_m,g_m,w_m$
and the polynomial observations $z(m,p)$ from
[residues above 3n](20261229-shell-residues.md). Logs are decimal,
except for $\ln$. Fix $\tau>1$, put $M=\lfloor\tau N\rfloor$,
and use all rows $N\le m\le M$. Consider every list of integers
$r_m\in 8\mathbb Z$ for which some common $x\in[3,4]$ satisfies
$$
 |r_m-xg_m|\le 5\cdot 10^{0.06m}.
$$
Allow mismatches with the observations of total weight
$$
 \sum_{m=N}^M\ \sum_{\substack{3m<p<4m\\
                 r_m\not\equiv z(m,p)\bmod p}}\log p\ \le\ 0.03N,
                                                               \tag{1}
$$
where $p$ runs over primes. The same prime missed on several
rows incurs the weight on each row.

Put $\tau_0=3/\ln4=2.16404256\ldots$.

* For $\tau>\tau_0$ the only passing list is eventually $R$.
  Thus even with these errors every passing center satisfies
  $|x-\pi|\le 6\cdot10^{0.06M}/g_M$.
* For $1<\tau<\tau_0$ there are at least
  $10^{(3\log e-\tau\log4)N-o(N)}$ distinct lists. They can
  preserve **all** the residues and exact signed approximation
  errors, and realize any fractional prefix of length
  $\lfloor\delta N\rfloor$ for $0\le\delta<3\log e-\tau\log4$.
* For every $\tau\ge2$ the log of the number of lists is
  $\max(0,3\log e-\tau\log4)N+o(N)$. This leaves the exact count
  at equality open.

The conclusions also hold for the tighter tolerance $5$ in
the original residue test. The sharp ratio for ordinary grids
with polynomially small tolerances was $5.25805\ldots$ in
[grid length](20261229-grid-length.md). The extra information
here comes from the polynomial residues of the actual numerator.
There is no assertion that the unique list avoids the images of
any restricted decimal language. In particular this is a result
about long runs, independent of the three-row conjecture.

## The exact alternatives

Write $D_n=\operatorname{lcm}(1,\ldots,4n)$, $g_n=D_n u_n/4^n$
with $u_n$ integral, and take
$$
   S=\frac{8\cdot4^M}{D_N}\prod_{3N<p<4N}p .
$$
Each $Sg_m$ is divisible by eight and every prime observed on
row $m$. Primes in that row above $4N$ divide $D_m/D_N$ for
large $N$. Thus $x=\pi+kS$, $r_m=R_m+kSg_m$ work for every
integer $k$ with $x\in[3,4]$. The prime number theorem gives
$\log S=(\tau\log4-3\log e)N+o(N)$ and proves the lower bounds.

## Forcing the recurrence and its first coefficient

For the upper bound assume $\tau\ge2$. The integer recurrence
row of [grid rigidity](20261228-grid-rigidity.md#why-approximate-hits-obey-an-exact-recurrence)
on $r_n,\ldots,r_{n+3}$ is an integer linear combination with
coefficients $O_\tau(N^{17})$, zero on both $R$ and $g$.
Subtracting $xg$ gives an absolute bound
$O_\tau(N^{17}10^{0.06(n+3)})$. The row is divisible by each
prime $3(n+3)<p<4n$ for which all four observations were matched,
since $z(m,p)\equiv R_m\bmod p$. Their product has log at least
$(\log e)n-0.03N+o(N)$ uniformly by (1). Hence every row vanishes.

Use [the determinant and collapse argument](20261229-grid-length.md#collapsing-the-exact-recurrence).
We spell out the dependence on precision. Write
$r=cR+d g+f w d'$ with rational coefficients and the third solution
$d'$ used there. The determinant $H_n$ of $R,g,r$ on three consecutive
rows is $fJ_n$. If $f\ne0$, its odd denominator has log $o(N)$,
by the same odd gcd estimate for $J_n$ and the odd part of $D_N$
dividing every $H_n$ in odd valuations. Also
$v_2(f)\ge 2.5M-O(\log N)$ from the last determinant. Both facts
use only integrality of $r$ and the recurrence. Therefore
$$
             \log |f|\ge 2.5M\log2-o(N).
$$
But subtracting $\pi g$ and $xg$ from the outer columns at $N$
gives $\log|H_N|\le(\sigma-\beta+0.06)N+o(N)$, with
$\sigma=4.441788\ldots$, $\beta=1.428486\ldots$ as in grid length.
Since $\log|J_N|=(\sigma-2\beta)N+o(N)$ this gives
$\log |f|\le(\beta+0.06)N+o(N)$, impossible as
$\beta+0.06<5\log2$. Hence $f=0$.

Write $\Delta_{ij}=R_i g_j-R_j g_i$ and $B$ for the odd gcd
of these minors on $[N,M]$. By the [odd gcd bound](20261229-grid-length.md#the-odd-common-divisor-of-the-two-column-minors),
$\log(B/D_N^{\rm odd})=o(N)$. The identities
$$
     c\Delta_{ij}=r_i g_j-r_j g_i,\qquad
     d\Delta_{ij}=R_i r_j-R_j r_i
$$
show that the odd denominators of $c,d$ divide respectively
$B/D_N^{\rm odd}$ and $B$. As in grid length, take an odd
$i=N+O(1)$ and $j=M-o(N)$ with $v_2(\Delta_{ij})=-2M+o(N)$.
The same identities give
$$
             v_2(c)\ge-o(N),\qquad v_2(d)\ge 2M-o(N),
$$
since $v_2(g_k)\ge-2k$ and $r,R$ are integral.
Also $|c|\le 10^{(\beta+0.06)N+o(N)}$. Indeed on the first
three rows $|x-cR_m/g_m-d|\le 5\cdot 10^{0.06m}/g_m$, and
two of their ratios $R_m/g_m$ differ by at least a constant
times $10^{-(\sigma+\beta)N}$ by the signed asymptotic there.

For every prime $4N+24<p<4M$ the first row $m=\lceil p/4\rceil$
has $v_p(g_m)\ge1$ and $R_m$ a unit by
[the first polynomial term](20261229-dyadic-gcd.md#odd-prime-seeds).
Explicitly $V(m,p)$ is $1$ or $87m+25\equiv361/4\bmod p$.
Except for primes dividing $B$ or a mismatch on that first row,
the congruence $(c-1)R_m+d g_m\equiv0\bmod p$ forces $p$ to
divide the numerator of $c-1$. The excluded prime divisors of $B$
in this range have total log $o(N)$. Thus if $c\ne1$, the log
of the absolute numerator of $c-1$ is at least
$$
      (4(\tau-1)\log e-0.03)N-o(N) .
$$
This contradicts the bound on $|c|$ and the subexponential
denominator, since $4\log e-0.03>\beta+0.06$. Therefore
$c=1$ and $|d|\le 1+o(1)$ by the first row.

## Why noise does not change the threshold

The odd denominator of $d$ must lose almost the entire initial
prime interval $(3N,4N)$ even with the noise in (1). Fix
$3N+\sqrt N<p<4N$ and consider the first
$\lfloor\sqrt N/4\rfloor$ rows. They all observe $p$, and
$v_p(w_m)=1$ there since $1/4<m/p<1/3$ and $4m<p^2$.

In every seven consecutive rows of this initial segment
some $g_m$ has $v_p(g_m)=1$. Indeed among the first five starts
choose $t$ with $p\nmid Q(t)$ for the primitive quartic in the
[backward transfer](20261228-salikhov-gcd.md#propagating-through-the-quartic).
The same polynomial cancellation starting at zero carries
$b_t,b_{t+1},b_{t+2}$ back to the initial triple with denominator
$Q(t)\prod_{i=0}^{t-1} L(i)$ a unit at $p$ because $2t+3<p$.
All the $b_j$ used are integral at $p$ by the [coefficient
formula](20261228-denominator-sieve.md#the-coefficient-and-the-lists)
with powers of two in the denominator before scaling by $w_j$. The three
values cannot all vanish modulo $p$ since $b_0=1/4$. Thus one
has the required valuation after multiplication by $w_m$.

If $p$ divides the denominator of $d$, every such witness is
a mismatch since $r_m-R_m=d g_m$ is integral but not divisible
by $p$. Disjoint groups of seven charge $\gg\sqrt N\log p$
to (1). Hence all surviving denominator primes in this range
have total log $O(\sqrt N)$. Those in the omitted strip cost
$O(\sqrt N\log N)$. Higher powers beyond $D_N^{\rm odd}$ already
cost $o(N)$ by the bound on $B$.

More precisely, let $B_0$ be $B$ divided by the product of **all**
primes $3N+\sqrt N<p<4N$. Its log is $3N\log e+o(N)$.
For each list we must allow an extra denominator factor $E$
from the surviving primes, with $1\le E\le 10^{O(\sqrt N)}$.
There are only subexponentially many such integers $E$. For
each fixed $E$ the allowed $d$ belong to a lattice of spacing
at least
$$
             2^{2M-o(N)}/(B_0 E)
             =10^{(\tau\log4-3\log e)N-o(N)}.
$$
This proves the upper count and forces $d=0$ above $\tau_0$.
There $r=R$, and comparing at the last row gives the claimed
localization. The small-error tolerance and the mismatch allowance
are convenient constants, with no optimality claim for either.
