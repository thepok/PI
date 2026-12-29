# Small rational representatives of the actual polynomial residues

**Label** — proof sketch. Use R,g,w and the recurrence from [grid
rigidity](20261228-grid-rigidity.md), with logs to base ten. Use the actual observations
z(m,p) from [the polynomial test](20261229-shell-residues.md) on 3m<p<4m. Charge log p
per missed prime, **separately on each row**.

## A density-one estimate for the actual observations

Fix $0\le\eta<\log e$ and $H(m)=o(m)$ nonnegative.
Use logarithmic height $\log\max(|u|,v)$ for a reduced fraction
$u/v$ with $v>0$. Outside a set of
natural density zero there is no rational s_m of logarithmic height
at most H(m) which reduces to z(m,p) except at cost eta m. Charge
a prime dividing its reduced denominator as missed.

In particular for P any product of observed primes obtained by
dropping factors of total log at most eta m, simultaneously

    ||q π g_m/P|| > 10^H(m) / P      (1 ≤ q ≤ 10^H(m), q integral)

outside a set of density zero. Indeed a violation gives a bounded
integer residue qR_m−jP of size at most 10^H(m)+1, since
R_m−π g_m decays exponentially. Divide by q and absorb its prime
divisors into a slightly larger eta, using the assertion with H+1. This conclusion is about π on
the actual reduced multipliers, with arbitrary subexponential q.
The proof below uses comparisons at *different* rows. It gives
no bound for an individual preassigned row.

### Transfer on a short interval

Every rational entry of the map between triples of consecutive
values of a solution s of the normalized recurrence (s/w solves
the original recurrence) has logarithmic height o(N) across
distance h=o(N) in [N,2N]. Here are details of this needed saving.

First use the unnormalized recurrence backwards. By polynomial
cancellation of the quartic ([Salikhov gcd](20261228-salikhov-gcd.md#propagating-through-the-quartic)), denominators divide Q(t) times the product of L(i)
over h steps ending immediately before t. At 2 this costs
O(h+log N) by Legendre. At primes above 20(h+1) it costs
O(log N + (h+1)log(N/(h+1))). Indeed each linear factor of L
runs through part of an interval of O(h+1) consecutive integers.
The large-prime part of that interval product divides a binomial
coefficient since its factorial divisor uses no such prime.

At each smaller odd prime p the cost is O(log N/log p) in
valuation. Express the map as a quotient of two consecutive-triple
matrices of the rational solutions [a,b,d] from [Salikhov density](20261228-salikhov-density.md#recurrence-and-determinant).
Each entry has valuation at least −O(log N/log p) by the rational
primitive bounds in [grid length](20261229-grid-length.md#the-odd-common-divisor-of-the-two-column-minors), and the determinant has valuation
O(log N/log p) by the displayed factorial formula and Legendre.
These primes together cost o(N), by the prime number theorem.
The archimedean norm is at most exponential in h since the one-step
matrices converge to an invertible matrix. This proves the height
claim, also forwards by inversion in fixed dimension.

Normalization does not spoil it. In w_j/w_i the powers of two
cost O(h+log N). The small odd primes cost o(N) as above, by the
lcm and squarefree factors. For the larger primes use the step
divisibilities for w_(i+1)/w_i in grid rigidity and the same interval
binomial argument for each of the finitely many linear factors.

### Two-sided contraction

Write sigma=4.441788..., beta=1.428486..., Lambda for the large
root of the characteristic cubic, and gamma=sigma−log Lambda.
For any solution consider the state

    U_j = 10^(gamma j) (s_j/w_j,s_(j+1)/w_(j+1),s_(j+2)/w_(j+2)).

Its one-step matrix tends to a diagonalizable matrix with eigenvalue
moduli 10^sigma,10^(−beta),10^(−beta), by the root formulas in
[grid words](20261228-grid-words.md). Use the maximum norm in this fixed complex eigenbasis.
If the first component dominates or ties the others, it stays
dominant forwards and the norm grows by at least 10^(sigma−eps)
per step. Otherwise the stable components dominate backwards
and the norm grows backwards by at least 10^(beta−eps) per step.
Both follow by convergence of the matrix and its inverse. Thus an
interior state is bounded by the larger of the right endpoint norm
discounted at rate sigma and the left endpoint norm discounted at rate
beta, allowing eps in the rates. The conversion factor between this
norm and the original triple has log o(N) uniformly on [N,2N], by
log w_j=gamma j+o(j).

### Three packets

Suppose a positive fraction of [N,2N] have such representatives
along a subsequence. Choose K=o(N) tending to infinity so slowly
relative to N that H and the absolute log errors in w above are
both o(K) and log N=o(K) uniformly throughout. Some length-K interval has a fixed
positive density of these rows. We can choose three packets separated by distances $\gg K$,
each consisting of three such indices in arithmetic progression
of bounded positive step, with **one set of matching primes of
total log weight $\gg N$ common to all nine indices**.

Indeed for an interval starting at $t$ the common shell has
weight $(\log e)t+o(N)$ by the prime number theorem. Each
representative in the interval matches primes of weight at least
$(\log e-\eta)t-o(N)$ on this common shell. By averaging, primes
of total weight $\gg N$ each match a fixed positive fraction of
all $K$ rows. For each such prime partition the interval into
fixed large blocks. A positive fraction of the blocks have
density bounded below, so each contains a matching three-term
progression by Roth's theorem. This gives $\gg K^3$ choices
of three separated packets. Indeed discarding blocks within a
sufficiently small fixed multiple of $K$ of a chosen packet
still leaves a positive fraction at each of the next two choices.
There are only $O(K^3)$ possible packet triples, since the block
size is fixed. Averaging the weights over them gives the claim.

A normalized solution is uniquely determined by its three values in
one packet. In unnormalized coordinates the evaluation determinant
relative to consecutive rows tends for step h to a nonzero constant
by Vandermonde on the hth powers of the three roots (their ratios
are not roots of unity by the [irrational phase](20260906-salikhov-mod5-support.md#irrational-phase)). Its entries and inverse have
logarithmic heights O(log N) for fixed h. In normalized coordinates
this remains true by the fixed-step bounds on w ratios.

Fit a solution to the first packet. Each other packet row is predicted
from these three rows with rational coefficients of height o(N) by
short transfer. Its prescribed representative equals this prediction
modulo every prime in the four common shells where all four matches
hold and the coefficients are integral, since R solves the recurrence.
Excluding primes dividing any
transfer denominator costs $o(N)$ by its height. The remaining
common matching primes still have total weight $\gg N$.
The rational discrepancy has height o(N) and must vanish.

At each outer packet start the norm of the fitted state is
10^o(K) or smaller. Two-sided contraction therefore bounds the
middle state by 10^(−Omega(K)). Its three prescribed values
are exponentially small too, hence zero by their denominator bound.

This contradicts the observations. For any common matching prime
of this packet outside a set of total log O(log N), the unnormalized
packet map above is invertible modulo p and all w_j have valuation
one. The middle packet zeros would give p a_j=0 modulo p at
three consecutive indices starting at its first row t. Exclude also the primes dividing $Q(t)$, of
total weight $O(\log N)$. Transfer the unnormalized triple of
$p a_i$ back to $J=\lceil p/4\rceil\le t$ by the same polynomial
cancellation. Its denominator divides $Q(t)\prod_{i=J}^{t-1} L(i)$,
a unit as $2t+3<p$. The [first polynomial term](20261229-dyadic-gcd.md#odd-prime-seeds)
gives $p a_J\ne0$ modulo $p$ for all large $p$, a contradiction.
This also gives the nonvanishing needed below.

## Actual exclusion of moving rational templates on a wider band

Use instead all primes 2m<p<4m with the residues of R_m. For
2m<p≤3m the extra observation only needs the j=p pole term as
well as the polynomial term, by the [rational companion formula](20260906-salikhov-mod5-support.md#full-rational-companion-and-local-pair).
For every sufficiently large N there exists m in [N,2N] where
**no** rational x of denominator ≤10^(.013m) and integer r obey

    |r−xg_m| ≤ 5,       r=R_m mod p except at cost .03m.

This allows x to change arbitrarily from row to row. In particular
on that row all decimal templates with preperiod plus period at
most .013m fail, even though no common numerical approximation
across the different rows is requested.

Otherwise put s_m=r_m−x_m g_m on each row. It reduces to R_m at
all matched primes not dividing the denominator of x_m, since
p divides g_m in this range. On four consecutive rows the integer
recurrence applied to s has denominator dividing 4^(m+3) times
the product of those four denominators, and size polynomial in N.
Its numerator is divisible by common primes of total log at least
(2 log e−4(.03+.013))m−o(N). This exceeds
(log 4+4·.013)m+o(N). Thus s solves the exact recurrence throughout.

The endpoint normalized states have norms at most 10^o(N). Apply
two-sided contraction at $j=\lfloor tN\rfloor$ with
$t=(2\sigma+\beta)/(\sigma+\beta)$, ending at $2N-2$.
The common saving per unit of $j$ is
$$
     \frac{(t-1)\beta}{t}=\frac{(2-t)\sigma}{t}
       =\frac{\sigma\beta}{2\sigma+\beta}
       >\log4+0.013 .
$$
Take the loss in the contraction rates sufficiently small.
Then $s_j,s_{j+1},s_{j+2}$ vanish by their individual denominator
bounds. On $3(j+2)<p<4j$ there remain common matched primes
of total weight at least $(\log e-3(0.03+0.013))j-o(N)$
even after excluding the template denominators. This contradicts
the same backward transfer. The argument works with any positive
exponent strictly below $\sigma\beta/(2\sigma+\beta)-\log4
=0.0132419\ldots$.

The unresolved part for three pairs is the denominator of the
digit template. A general no-cc prefix can have full denominator
10^ell. Counting it by entropy does not put its residue error in
the low-height range needed for exact transfer.
