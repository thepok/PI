# The sharp length of a run of modified Salikhov grids

**Label** — proof sketch. Use R,g,w,D,u and the normalization of
[grid rigidity](20261228-grid-rigidity.md)
and [Salikhov gcd](20261228-salikhov-gcd.md). In particular
R_n is the unreduced integer numerator after removing 4^n, 8|R_n,
g_n=D_n u_n/4^n is dyadic, and D_n=lcm(1,...,4n). Write log for
logarithm to base ten. From the [denominator sieve](20261228-denominator-sieve.md) let

    L=4 log e,   σ=lim log(g_n)/n=4.441788...,
    β=ω−σ=1.428486...,      ω=5.870274... .

Fix τ>1 and M=floor(τN). Allow any tolerances T_n on [N,M] with

    |R_n−πg_n| ≤ T_n ≤ C' N^(-18),     log T_n = −η n + o(N)

uniformly, for a fixed positive C' and fixed 0≤η≤β. Consider **all** numerator lists
r_n in 8ℤ for which some common real x in [3,4] satisfies
|r_n−x g_n|≤T_n everywhere. Set

    τ_* = (L+β−η)/log 4.

* For τ>τ_* the only list, eventually, is R itself. Every passing
  real is within 2T_M/g_M of π.
* For τ<τ_* there are at least 10^((τ_*−τ)(log 4)N−o(N))
  different passing lists. This is the exact exponential rate for every
  τ≥2 in this range. In particular at τ=2 the log count is
  (L+β−η−2 log 4)N+o(N), even for the polynomial tolerance.
  At τ=τ_* there are at most 10^o(N) lists.

Thus the original polynomial grid tolerance has a sharp ratio
5.25805... (constant factors such as 8 make no difference). At the
actual approximation scale T_n=Cg_n 10^(−ω n), with sufficiently
large fixed C by the signed asymptotic, the ratio is 2/ln 2 =
2.88539... . Below the latter ratio, the passing points can match
**any prescribed fractional prefix after the integer part 3** of length floor(δN) for every
0≤δ<L−τ log 4. In that construction the signed errors are identical
to the actual ones. The centers vary, and no new digit of π is
specified. Cutoff precision here is an envelope. We do not set T_n
equal to the pointwise absolute error, which may be much smaller. No assertion about exact uniqueness at equality is made.

## The odd common divisor of the two-column minors

For τ≥2 let Δ_ij=R_i g_j−R_j g_i over N≤i<j≤M and let B be
their odd gcd, using each odd prime's minimum valuation. Write

    W_n=det[a,b,d]_(n:n+2),   J_n=det[R,g,w d]_(n:n+2)
       =−w_n w_(n+1) w_(n+2) W_n

using the [third rational column and factorial formula](20261228-salikhov-density.md#recurrence-and-determinant).
Use G for the quartic called g there. Let B' be the odd gcd of
the J_n, N≤n≤M−2, allowing negative valuations. Then

    D_N^odd | B,        log(B/D_N^odd)=O_τ(sqrt(N) log N),
                        log(B'/D_N^odd)≤O_τ(sqrt(N) log N).       (1)

Here D_N^odd is the odd part. Divisibility follows from g. At each
odd prime p one has

    v_p(d_j) ≥ −floor(log_p(4j))     (j≥1)

from [the rational primitive](20261228-salikhov-density.md#a-rational-third-column).
For p other than five the pole separation and endpoint distances
are units (their norms have only 2,5 as prime factors), and the
only losses are the integration indices, at most 4j. At five use
the shifted column d+ιa of that note, with integral pole contributions
and the same integration bound. The a column has this bound too by
integrality of R. At each odd p use

    v_p(B') ≤ v_p(J_n) = v_p(W_n) + sum_(j=n)^(n+2) v_p(w_j),
    v_p(B)  ≤ v_p(J_n) − min_(n≤j≤n+2) v_p(w_j d_j).          (2)

The second inequality expands the determinant down its last column.

The primes p≤sqrt(4M+8) cost O_τ(sqrt(N) log N) in total. Indeed
the displayed factorial formula for W_N in the cited note has
canceling linear arguments up to bounded constants, so Legendre
gives O_τ(log N/log p) at each such odd prime. The polynomial and
w factors obey this same bound. Each bounded strip of primes at
N, 2N or 4N costs O(log N) as well. For p>4N+24 choose
n=N,...,N+4 with p not dividing G(n). Every factorial argument
is below p and (2) gives both upper bounds with valuation zero.

For sqrt(4M+8)<p≤4N, outside bounded strips, it suffices to find
n,n+1,n+2 inside [N,2N] with v_p(W_n)=−2 and v_p(w_j)=1
on all three rows. Indeed v_p(d_j)≥−1, so (2) bounds each valuation
by one. Use the following two choices.

* For p≤2N choose a multiple kp in [N+2,2N] and n=kp−2.
  Such a multiple exists for p≤N−2 and for N+2≤p≤2N.
  The factorial valuations in the numerator of W_n sum to
  9k−3, and those in the denominator to 9k−1.
  Also G(−2)=9864, a unit for large p. The three fractional
  parts of j/p are near one or zero, outside the prime selection
  interval [1/2,2/3).
* For 2N+100<p≤4N, start five choices of n at
  max(N,ceil(0.36p)). Some choice has p not dividing G(n).
  All three j/p are strictly between 1/3 and 1/2, with
  2n+4<p and 4n+8<2p. Thus only (4n+8)! and (3n+5)!
  in the denominator of W_n contribute, once each.
  Again no row selects p.

This proves (1).

## Collapsing the exact recurrence

Assume τ≥2. The tolerance O(N^(-18)) gives the exact normalized
recurrence for r/w by the integer-row argument of
[grid rigidity](20261228-grid-rigidity.md#why-approximate-hits-obey-an-exact-recurrence).
Consequently r=cR+d g+f w d' with rational coefficients, where d'
denotes the third column called d above. Put H_n=det[R,g,r] on
three consecutive rows. Then H_n=f J_n. We show f=0.

Otherwise v_p(f)≥v_p(D_N)−v_p(B') at every odd prime,
since the odd part of D_N divides H_n. To handle a possibly
negative valuation of B'/D_N^odd, note that the proof of (1)
also bounded the sum of the **positive parts** of its log-prime
contributions by O_τ(sqrt(N) log N). At two use
v_2(J_n)=−4.5n+O(log n) from the factorial formula and
v_2(w_n)=−4.5n+O(log n). Since 4^M H_(M−2) is integral,

    v_2(f) ≥ 2.5M−O(log N),    log|f| ≥ 2.5M log 2−o(N).

On the other hand, subtracting πg and xg from the two outer
columns gives

    log|H_N| ≤ (σ−β−η)N+o(N).

Stirling's formula gives log|W_N|=N log(512/27)+O(log N).
Indeed 512/27=Λρ² for the root moduli Λ and ρ of
[grid words](20261228-grid-words.md). As log|w_N|=(σ−log Λ)N+o(N)
from the coefficient asymptotic and ω=log(Λ/ρ), we obtain

    log|J_N|=(3σ−2ω)N+o(N)=(σ−2β)N+o(N),
    log|f|≤(β−η)N+o(N).

This is impossible since 5 log 2>1.505>β. Hence r=cR+d g
on the entire interval.

We have |c|+|d|≤10^((β−η)N+o(N)). Indeed

    |x−c y_n−d| ≤ T_n/g_n,     y_n=R_n/g_n.

Two of y_N,y_(N+1),y_(N+2) differ by at least a constant times
10^(−ωN). By the signed asymptotic their consecutive differences,
after scaling, have leading terms proportional to Re(Z(1−λ)) and
Re(Zλ(1−λ)) for Z of fixed nonzero modulus and nonreal λ.
They cannot vanish simultaneously, uniformly by compactness.

Now dΔ_ij=R_i r_j−R_j r_i. Its odd denominator therefore divides
B. Choose an odd i=N+O(1) with v_2(R_i)=O(log N), by the exact
odd-index estimate of Salikhov gcd. Choose j=M−o(N) with
v_2(g_j)=−2j+O(log N) by the density-one estimate for v_2(q_j)
in [binary precision](20261228-salikhov-binary.md). Such choices exist because each fixed
proportional final segment contains a good index eventually.
Since v_2(g_i)≥−2i and R_j is integral, v_2(Δ_ij)=−2M+o(N).
Thus all possible d lie on one lattice of spacing at least

    10^((τ log 4−L)N−o(N)),

by (1) and the two-adic divisibility of d. For a fixed d there
is at most one c. Indeed two would differ by an integer by
[the dyadic gcd](20261229-dyadic-gcd.md), and their centers would differ by at least
y_N−2T_N/g_N>1. This proves an upper count of
1+10^((L+β−η−τ log 4)N+o(N)) for every τ≥2. For τ>τ_* one must have
d=0, so the actual list wins.

## Many genuine alternative lists below the threshold

Put S=8·4^M/D_N. The column Sg is always in 8ℤ on [N,M].
In particular x=π+kS with r=R+kSg preserves all errors for
any integer k. For τ<2/ln 2 the stated prefix assertion follows
at once by the mesh size. This also proves the lower count for
η=β.

If η<β, fix small ε>0 and let

    K=floor(10^((β−η−ε)N)/S).

Choose ε below both β−η and L+β−η−τ log 4. Among k=1,...,K
there are ≫K with kS within 0.1 of an integer multiple mπ.
Indeed among 0,S,...,KS modulo π some interval of length 0.1
contains ≫K terms. Subtract its earliest index from the others.
Then x=(1+m)π−kS belongs to [3,4] and

    r=(1+m)R−kSg,      |r_n−xg_n|=|1+m| |R_n−πg_n|≤T_n

eventually by the ε margin at every n≥N. Different k give
different lists because R and g are independent on three rows.
Let ε decrease after taking the lower limit. This proves the
claimed lower count.

These lists use precisely the original denominators, and for
the subcritical η=β construction even the exact signed errors.
The argument does not imply a common two-digit replacement across
scales or rule out a two-digit tail of π itself.
