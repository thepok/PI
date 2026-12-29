# Exact recurrence on every short cutoff window, with changing data

**Label** — proof sketch. Use R,g,w,y,m of [grid rigidity](20261228-grid-rigidity.md)
and [cutoff words](20261229-cutoff-words.md). Thus R and g, divided by the fixed w, solve the same rational
recurrence, 8 divides R, 4^n g is integral, y=R/g and
π−y_n=O(10^(-m_n)). All statements below are about alternative
solutions generated from those two columns.

## What is locally indistinguishable

Take any x in (3,4), any positive integers H,L=o(N) with L≥2, and any
modulus D≥2 with log D=o(N). On **each** [N,N+H] one may take
integers A,C,E of logarithmic height o(N), A,E positive, with

    (A,C,E) ≡ (1,0,1) mod D,
    R'=A R,     g'=C R+E g,     y'=R'/g',     ξ=Aπ/(Cπ+E).

Both columns obey the exact normalized recurrence, including all
its restrictions to the window. We retain 8|R', integrality of
4^n g', and congruence of R',4^n g' to R,4^n g modulo D. Their
exponential sizes are unchanged. Put T=10^(8(H+L+ceil(sqrt N))).
We can arrange

    |ξ−x|=O(1/T),     ||10^(m_N−L)(ξ−x)||=O(1/T),
    (ξ−y'_n)/(π−y_n)=1+O(1/T)

uniformly on the window. The signed expansion thus agrees through
every fixed inverse power, relative to the window's own center.
Moreover, the digits in places m_n−L+1 through m_n+L of y'_n
match those of x+y_n−π exactly provided

    ||10^(m_n+L)(x+y_n−π)|| ≥ N^(-K)

for any fixed K and sufficiently large N. Indeed the scaled
difference is within O(10^(6H+2L)/T) of a multiple of 10^(2L).
The same statement holds for ξ and x under the analogous margin.

Alternatively one may demand **C=0** and keep g'=E g, including the
exact denominator multiplier shape g'=F_n(E u_n) and all original
divisibility conditions inherited by multiplication. In this variant
replace |ξ−x| by |ξ−π| in the first estimate only. Thus even a
near-identity change can replicate the local projections of x. The
first variant does not claim F_n divides g' in this sense. Neither
variant keeps the exact initial data or the actual grids.
The congruences concern the unreduced columns R′ and 4^n g′ only.
They give no such assertion on the reduced fractions or on g′
modulo an even modulus. Exact valuations and common gcds may change.

### Proof of steering

Set M=m_N−L. In the first variant take integers d,c with
DT≤d≤2DT, d≡1 and c≡0 mod D, and
c/d=(x−π)/π²+O(1/T), by rounding. Set a_*=(x/π)^2.
In the second variant use d=1,c=0,a_*=1. In either case
α=10^M π/(d+cπ) is positive of logarithmic size Θ(N).

Put Q=N²D²T². Choose a prime q in [Q,2Q] dividing none
of the integers

    floor(l D α)+u,     1≤l≤T,   |u|≤3D² T.

They are nonzero and of O(N) bits. At most O(N D² T²) primes
are excluded, whereas Q/log Q is larger in order since log Q=o(N).
Take 1≤B≤D with Bq≡1 mod D and J=floor(q/(DT)). Then

    || l D α/(Bq) || > 1/J          (1≤l≤T),

since a failure would give a forbidden divisibility by q.
Thus the first J multiples, including zero, of D α/(Bq) are
O(1/T)-dense on the circle. Indeed by Dirichlet choose a rational
approximation of denominator ≤J with denominator times error ≤1/J.
Even after reduction its denominator exceeds T. Its grid is
approximated pointwise to within 1/J by those multiples.

Set C=Bq c and E=Bq d. Take A_0≡1 mod D within D of Bq d a_*.
By the density just proved choose A=A_0+jD, 0≤j<J, so that
Aα/(Bq) is within O(1/T) of 10^M x modulo one. This is the
second desired bound. Now A/(Bq d)=a_*+O(1/T), and the limiting
map z↦a_*z/(1+z lim(c/d)) takes π to x (to π in the second
variant) with derivative one. The exact difference formula gives
the stated ratio, since 10^(-m_N)=o(1/T).

## Three-pair comparisons with a cancelling character

For either k=1 or k=2 separately there is an irrational x with
exactly three recurrent decimal pairs for which the margin holds
simultaneously for all sufficiently late n and all 2≤L≤n, both
for x and x+y_n−π (with n replacing N and a fixed power). In
addition, writing A_n^* for floor(10^m_n (x+y_n−π)) mod 100,

    |sum_{n in I} exp(2π i k A_n^*/100)| = O(sqrt(|I| log N))

uniformly for subintervals I of [N,2N). Hence even on every window
of length much larger than log N and o(N) the same cancellation
occurs on a block of exact recurrence values with the stated
integrality and heights. The [cutoff score](20261229-cutoff-score.md) bound applies to these
translated readings, so the two characters cannot cancel simultaneously.

After a finite prefix use zeros except at the two cutoff places
m_n−1,m_n. For k=1 choose the two-digit integer 0 or 50 fairly.
For k=2 choose 0,8,80 with positive probabilities giving zero mean
to the character, possible since 0,16,60 on the 100-circle have
all consecutive gaps below 50. Blocks are independent, with steps
five or six. Almost surely there are infinitely many isolated markers,
arbitrarily long zero runs and no other nonzero digits.

Conditioned on all later choices, the current character is its
chosen character times a fixed unit number, as earlier blocks
contribute multiples of 100. The real and imaginary parts are
therefore bounded reverse martingale differences. The exponential
tail bound for their sums and a union bound over intervals give
the display almost surely by summability (or iterate the conditional
bound E exp(tX)≤exp(t²/2) for each part).

For the margins, at any fixed shift the next j decimal places
contain at least j/6−O(1) complete independent blocks. Any arc
of width at most 2·10^(-j) meets at most four j-digit cells. Its
probability is thus O(p^(j/6)) for a fixed p<1, the largest block
probability. This also applies after a deterministic translation.
Take j=floor(K log_10 n) with K sufficiently large and sum over
n and L. The constant K can be increased to absorb changing n to N.

## Why this cannot give a common exponentially accurate center

Suppose instead on windows with initial indices N_i increasing
to infinity and N_(i+1)=O(N_i), nonconstant rational Möbius maps
f_i of logarithmic height o(N_i) satisfy
|f_i(π)−x|≤10^(-δ N_i) for fixed δ>0. They are eventually the
same map. Cross-multiplication on two successive windows gives
an integer polynomial in π of degree ≤2, coefficients 10^o(N_i)
and value ≤10^(-δ N_i+o(N_i)). By the one-variable estimate (3)
of [Cauchy rank](20261228-cauchy-rank.md#arithmetic-estimate-at-the-actual-tails),
using its curve-period Subspace Theorem input, and transcendence,
this polynomial vanishes identically.
If the signed ratio above tends to one, the fixed map has derivative
one at π, so by transcendence it is a rational translation. In the
triangular family displayed above this forces the identity.

Even for general matrices with integer entries of this height, if
the transformed numerator is integral at a power of two in infinitely
many windows, a nonzero translation is impossible. Its numerator
has form a_i R_n+b_i g_n with b_i nonzero. But at these indices
v_2(g_n)=−2n+O(log n) by grid rigidity, contradicting log|b_i|=o(N_i).
This argument concerns the specified two-column span only. No
classification of all third-order recurrence data is asserted.
