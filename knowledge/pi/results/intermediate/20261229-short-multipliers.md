# Short multiplier cancellation for the polynomial part at infinity

**Label** — proof sketch. Use V(m,p) of the
[observed residues](20261229-shell-residues.md#the-observed-residues).
This concerns that actual coefficient, before multiplication by the
known unit 20 chi 2^(2−2m−floor(5m/2)) D_m/(p Phi_m). In terms
of z the multiplier intervals below are progressions with the
inverse of that known unit as step on each coordinate.

Let N≤m<2N and 3(m+d)<p<4m with p prime. Fix any nonzero
integer polynomial H(X)=sum_{j=0}^d h_j X^j and put

    A(m,p)=sum h_j V(m+j,p) mod p.

For every 0<delta<1/4, the number of such pairs with

    |A(m,p)|_p ≤ p^(1/4−delta)                                  (1)

is o(N²/log N). Here | | denotes least absolute residue, not
a valuation. The estimate even holds for the number of pairs
within that distance of **arbitrary centers c_p modulo p**,
uniformly in those centers.

Consequently, for all but o(N/log N) primes in [3N,8N],
outside o(Q) multipliers q in **any interval of Q consecutive
integers**, Q≥N^(3/4+eps), we have

    sum_{N≤m<2N, 3(m+d)<p<4m} e(q A(m,p)/p) = o(N).

The same holds for every fixed subinterval of the row range.
Here e(x)=exp(2 pi i x). Thus on ranges containing ≫N rows,
for fixed d, the d+1 successive multiplied coefficients are jointly
equidistributed over m for typical p and typical q. Exceptional
sets may depend on the chosen multiplier interval. The result
does not isolate q=1 or provide independence across primes.

## Proof of (1)

We use the original unnormalized third-order recurrence on a from
[Salikhov density](20261228-salikhov-density.md#recurrence-and-determinant). Its three limiting roots are Lambda>1 and
alpha, conjugate(alpha) of modulus rho<1. They are distinct, and
their pairwise ratios are not roots of unity. By the shell identity,

    p a_i = −20 chi V(i,p) mod p,      chi=(−1)^((p−1)/2),

on every observed row. Multiplication by this fixed-size factor
is harmless for (1).

Two facts about observations of an arbitrary solution u of the
unnormalized recurrence will be useful. Write T for the forward
shift. At i use the observation H(T)u_i.

1. For each fixed positive step b, the three observations at
   i,i+b,i+2b determine the consecutive state at i, with
   coefficients and inverse of logarithmic height O_b,H(log N).
   Indeed the matrix has rational-function entries in i. A nonzero
   constant-coefficient polynomial H cannot annihilate the entire
   solution space identically. Otherwise b_i (the actual denominator
   solution) obeys a constant recurrence, contradicting
   b_i ~ c Lambda^i/sqrt(i) with c nonzero. Alternatively, the
   determinant of three independent constant-recurrence solutions
   would itself be a constant-recurrence sequence, whereas the
   factorial determinant W_i is asymptotic to a nonzero constant
   times (512/27)^i i^(−3/2), by Stirling. Thus the rational
   observation row relative to the consecutive state has a leading
   nonzero rational vector v after division by some power of i.
   Dividing all three rows by that power, the limiting matrix has
   rows v, v C^b, v C^(2b), C the limiting companion matrix.
   It is invertible by Vandermonde since v evaluates nontrivially
   on each eigenvector (irreducible cubic) and the bth powers
   are distinct. All these estimates are uniform for bounded b.
2. On any interval of K=ceil((log N)^2) rows, an observation is
   predicted from a triple as in 1 by rational coefficients of
   log height O(K log N). This follows just by multiplying one-step
   matrices or their inverses, of polynomial height. No estimate
   for the varying lcm factors w_i is needed.

Assume that a positive fraction of the N²/log N scale satisfies (1)
on a subsequence. Partition into length-K blocks, discarding the
last partial one. Blocks crossing a shell endpoint for a fixed p
cost O(K) rows per prime. In some full block, ≫N/log N primes
each satisfy (1) on a positive proportion of the block. Indeed
there are O(N/log N) primes and O(N/K) blocks.

For each of those primes take the actual integers
s_i=−20 chi times the least representative in (1), so
s_i = H(T)(p a)_i mod p. They have magnitude O(N^(1/4−delta)).
In the chosen block there are three packets of three good rows
in arithmetic progression of bounded positive step, separated
from one another by ≫K. As in [small shell](20261229-small-shell.md#three-packets) this follows by applying
finite Roth on fixed large subblocks. Packet choices may vary
with p.

Fit a rational solution to the first packet of observations. For
all but o(N/log N) primes in this block it predicts the other two
packets **exactly over the rationals**. To verify this fix any four
row indices, the first three a packet, and any four possible small
integer values. A discrepancy after clearing transfer denominators
is an integer of log size O(K log N). A nonzero one is divisible
by only O(K) primes above 3N. All the discrepancies needed are
divisible by their prime because p a itself solves the recurrence
and reduces on the observed rows. One may discard primes dividing
transfer denominators too, at the same cost. Taking the union over
all O(K^4) index tuples and O(N^(1−4 delta)) choices of values
costs O(K^5 N^(1−4 delta))=o(N/log N). This is where individual
residues, which may change at every prime, replace common rational
representatives.

By 1 the endpoint states of the fitted solution have polynomially
bounded norms. Apply the two-sided contraction of small-shell in
unnormalized coordinates, with growth rates log Lambda and
−log rho. Thus the middle state and its bounded-step observations
are exponentially small in K. The three integer observations
vanish. By 1, for all primes outside the exclusions, the middle
packet then forces p a_i=0 mod p on a consecutive triple. This is
impossible by backward transfer to ceil(p/4) and the first
polynomial term, as in small-shell. In using backward transfer
exclude prime divisors of the denominator quartic at the triple
start, costing O(K) primes over the block.

For arbitrary centers c_p, a positive proportion of concentrated
rows would yield ≫N²/log N pairs (m,p) with m and m+t both
concentrated, for some fixed t≥1. Indeed apply pigeonholing in
fixed sufficiently long blocks for every prime having positive
row density. Subtraction gives (1) for (X^t−1)H, with the harmless
factor two. This proves the asserted uniformity.

## Cancellation

For all but o(N/log N) primes each interval of radius p^(1/4−delta)
contains o(N) observed residues, by the uniform assertion above.
Average the squared modulus of the exponential sum over q. Pairs
of rows with residue difference inside that radius contribute
o(N²). Other pairs have normalized geometric sum
O(p/(Q p^(1/4−delta)))=o(1), choosing 0<delta<eps. This proves
cancellation by Chebyshev and joint equidistribution by the
fixed-character criterion. The estimates on exceptional fractions
are uniform in the starting point of the multiplier interval.

## Actual z without removing any row-dependent units

The same short multiplier cancellation holds for A(m,p)=z(m,p)
itself (d=0), with Q≥N^(63/68+eps). More generally use
A(m,p)=sum h_i (w_m/w_(m+i)) z(m+i,p) for a fixed nonzero
integer polynomial H as above, over the common shell. These
ratios are p-units. Thus the array includes the raw scalar and
also the shifted vector with a common normalization at m.

We prove the arbitrary-center estimate at every radius N^a for
0<a<5/68. Choose 12/17<lambda<1−4a and K=floor(N^lambda).
This time we use five separated packets in a K-block and a
stronger observation about their choice. They may be taken to
be the **same five packets for ≫N/log N primes**. Indeed each
of the positive-density primes supplies ≫K^5 choices, taking one
progression in each of five well-separated good subblocks.
Only O(K^5) choices are possible since the steps are bounded.
Average over the choices.

Here is the local growth estimate used at packet starts separated
by ≫K, with decimal logs as in small-shell:

    log(w_j/w_i) = gamma (j−i)+o(K),   gamma=sigma−log Lambda.

Use [Thorner–Zaman, Section 1.2, page 3](https://arxiv.org/pdf/2108.10878#page=3)
with modulus 2 to count primes with log weights in intervals of
length at least x^(7/12+c) ending at x, for fixed c>0. The relative
error saves any fixed log power. This gives the increment of log D
directly, since higher prime powers cost O(sqrt(N) log N). For
Phi use theta(x)=sum_(p≤x) log p and the expression

    sum_(0≤k≤L) (theta(j/(k+1/2))−theta(j/(k+2/3))),
    L=floor(N (log N)^2/K).

It equals log Phi_j up to o(K). The intervals are disjoint and
the omitted primes or cutoff effects cost O(N/L+sqrt(N)) by the
ordinary prime number theorem. In the difference between j and i
each endpoint moves by ≫ K/(k+1), enough for the quoted estimate
because (2lambda−1)/lambda>7/12. The harmonic sum of the relative
errors still gives o(K), since all endpoint logs are comparable
to log N. The main terms are the same linear coefficient as in the
denominator sieve, from summing the differences of reciprocals.
This proves the claimed growth estimate after accounting for the
power of two in w.

Use the three-dimensional space of observations w_i H(T)u_i for
a solution u of the unnormalized recurrence. On the common shell
the observed A is the reduction of this expression for u=−a,
where a denotes the rational companion sequence. Equivalently
work on states w_i times the unnormalized consecutive state.
All matrices from a reference state to the 15 selected entries
have log heights O(K log N) by one-step transfer. On a single
packet the observation matrix and inverse relative to its local
state have polynomial height by fact 1 and fixed-step w ratios.
For three separated packets the middle observations are bounded by
10^(−c'K) times the largest absolute observation on the outer two,
for some c'>0. This follows by the same two-sided contraction
as in small-shell. In converting states one may use the common
factor 10^(gamma (i−i0)) w_(i0) at packet starts, by the local
growth estimate above. The polynomial packet factors are harmless.

Append a column of ones to the three observation columns. The
result has rank four even restricted to any three separated packets,
as otherwise a solution would have observations identically one
there, contradicting contraction. Choose four pivot rows and fit
the 15 small signed differences from the prescribed center using
a solution plus an unknown constant. Modulo each prime the fit
exists, since the true consecutive state scaled by w is p-integral
on the common shell. Discard primes dividing any transfer or pivot
denominator or pivot determinant numerator, O(K) primes. For every
nonpivot entry the cleared discrepancy only involves **four**
differences of small integers. Indeed adding the same number to all
five entries does not affect it because of the constant column.
Hence nonzero discrepancies cost O(K N^(4a)) primes as before,
which is o(N/log N). For a surviving prime the fit is exact over
the rationals.

If the fitted constant is t, on the three interior packets the
observations of the solution alone have size at most
10^(−c'K)(|t|+O(N^a)). As each differs from −t by O(N^a),
we get |t|=O(N^a). The small integers on those packets therefore
all agree. A solution constant on those three packets must vanish
by contraction and invertibility. Reducing the fit modulo p and
using the pivot determinant, the true state vanishes as well.
Here w_i/p is a p-unit on the common shell, so this forces
p a_j to vanish modulo p on three consecutive rows.
This contradicts backward transfer to the first polynomial term
as before. This proves the claimed uniform concentration bound
and hence the multiplier result by the same second moment argument.

These estimates give cancellation averaged over short intervals
of multipliers. They do not give cancellation for the specific
test at a single multiplier or exclude three recurrent pairs.
