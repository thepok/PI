# Positive proportions of rows rejecting all moving templates

**Label** — proof sketch. Use $R_m,g_m$ and decimal logarithms as
in [small representatives](20261229-small-shell.md). On a single row
use the [full companion observations](20261229-shell-residues.md#other-tradeoffs)
at all odd primes $p\le 4m$ outside $\Phi_m$. A rational template
$x$ passes if some integer $r$ satisfies
$$
   |r-xg_m|\le 5,\qquad
   \sum_{\substack{p\ \mathrm{observed}\\r\not\equiv R_m\bmod p}}
                  \log p\le0.03m.
$$
There is no bound on the integer part of $x$ and no requirement
to use the same template, lift or missed primes on different rows.

* A positive proportion of the rows of **every** sufficiently
  large $[N,20N]$ reject **all** decimal templates of the form
  $u/10^{\lfloor0.72m\rfloor}$ with $u\in\mathbb Z$.
* A positive proportion in **every** sufficiently large $[N,3N]$
  reject **all** rationals of denominator at most $10^{0.18m}$.

In the first case one may also allow templates with preperiod of
length at most $\lfloor Am\rfloor$ and eventual period of length
at most $\lfloor Bm\rfloor$ for any fixed $A,B\ge0$ with
$A+4B\le0.72$, with period zero denoting a terminating expansion.
The period and the digits can change in every row. The wider set
of prime observations is important for the exponents here.

This gives a direct bound for the actual approximation phases.
For every rejecting row and **every** product $P$ of observed
primes remaining after dropping up to $0.03m$ of log weight,
$$
          \big\|g_m(\pi-x)/P\big\|>4/P
$$
simultaneously for all the indicated $x$. Indeed a violation
would pass with $r=R_m-jP$ for the nearest integer $j$ in this
formula, since $|R_m-\pi g_m|<1$ eventually.

## Local propagation between successful triples

Write $\tau=20$ or $3$ in the two cases. Suppose along a sequence
of $N$ only $o(N)$ rows reject all templates. On each other row
choose a passing $x_m,r_m$ and put $s_m=r_m-x_mg_m$.
Starts of consecutive triples of successful rows omit only
$o(N)$ possible starts. In particular successive such triples
are at distance $o(N)$, including the distances from the ends.

On any four successful rows within $o(N)$ of one another, the
common observed primes with all four residues matched have total
log weight at least
$$
              (1.45693-4\cdot0.03)m-o(N)
$$
where $m$ is any of the indices. Indeed the full observed set
has log weight $(4-0.64527561\ldots)(\log e)m+o(N)$ by
[the denominator sieve](20261228-denominator-sieve.md).
The prime intervals differ by weight $o(N)$ by the prime
number theorem. The symmetric differences of the prime sets
in the squarefree $\Phi_i$ also have weight $o(N)$.
To see this, $\Phi_i/\Phi_j$ has logarithmic height $o(N)$
for $|i-j|=o(N)$ by expressing it through $w_i/w_j$,
$D_i/D_j$ and powers of two. Use the
[short transfer estimate](20261229-small-shell.md#transfer-on-a-short-interval)
and $\log D_i=4i\log e+o(N)$ with divisibility. All estimates
are uniform on this fixed-ratio interval by the same proofs.

Fit the normalized recurrence to one successful triple. For
each row of the next successful triple the predicted value is
a rational linear combination of the initial three values,
with coefficient heights $10^{o(N)}$ by short transfer. Take
the difference of the prediction and that row's $s_m$. Multiply
by a common coefficient denominator and also by $4^L U$,
where $L$ is the largest of the four indices and $U$ is a
common denominator of the four templates. We can take
$\log U\le0.72m+o(N)$. For decimals the powers of ten are
nested. In the periodic variant use a common power of ten for
the preperiods and multiply the at most four period factors
$10^b-1$ for positive lengths $b$. For general rationals use
the product of the four denominators.

The resulting integer has absolute value at most
$10^{(\log 4+0.72)m+o(N)}$ since $|s_i|\le5$. Every common
matched prime divides it. In fact before any reductions of the
cleared expression the $x_i g_i$ terms vanish modulo each such
prime since $4^i g_i=D_i u_i$ is divisible by it. This works
even if the prime divides $U$. The remaining $r_i$ can be
replaced by $R_i$ and those satisfy the recurrence exactly.
Since $\log 4+0.72<1.45693-0.12$, the integer must vanish.
Inducting from the first triple puts every successful triple
on one and the same exact normalized solution. No conclusion
about isolated successful rows is needed.

## Contraction and a nonzero residue

Use [two-sided contraction](20261229-small-shell.md#two-sided-contraction)
from the first and last successful triples, near $N$ and
$\tau N$ up to $o(N)$. Choose a successful triple starting at
$$
          j=\frac{\tau\sigma+\beta}{\sigma+\beta}N+o(N).
$$
It exists because the omitted starts are $o(N)$ in number.
The common saving per unit of $j$, up to arbitrarily small
losses, is
$$
       \frac{(\tau-1)\sigma\beta}{\tau\sigma+\beta}
       >\begin{cases}
           1.335 &\tau=20,\\
           0.860 &\tau=3 .
         \end{cases}
$$
This beats $\log4+0.72$ and $\log4+0.18$, respectively.
Consequently all three rational values $s_j,s_{j+1},s_{j+2}$
vanish, using the individual denominator bounds.

Use now $2(j+2)+5<p<4j$. On this band $\Phi_i$ omits $p$
for all three indices and $v_p(w_i)=1$. Exclude mismatches,
primes dividing any template denominator, and primes dividing
the quartic $Q(j)$ in [backward transfer](20261228-salikhov-gcd.md#propagating-through-the-quartic).
The denominator charge is at most $(3\cdot 0.18)j+o(N)$,
since powers of ten cost nothing on this band and $B\le0.18$
in the periodic case. The surviving weight is at least
$(2\log e-3(0.03+0.18))j-o(N)>0$. For any surviving prime
the three zero values force $p a_i\equiv0\bmod p$ there.
But the transfer back to $\lceil p/4\rceil$ has unit denominator
since $2j+3<p$. The [first polynomial term](20261229-dyadic-gcd.md#odd-prime-seeds)
gives the contradiction.

These bounds exclude whole families on single rows and allow
the failures of the families to be frequent. A general word with
only three adjacent pairs can still have denominator $10^l$ at
length $l$. The tested exponents stop well before the prefix
length $\sigma m+o(m)$ used in the residue comparison.
