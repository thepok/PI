# The sharp lower limit for recurrent word counts

**Label** — `proof sketch`. Let X be the one-sided decimal shift consisting of
all limiting digit tails along starts tending to infinity. Its words of
length n are exactly the recurrent words, by taking a subsequence at the
infinitely many recurrences. Write p(n) for their number. Let F be the
image of X on the circle by decimal evaluation. Endpoints may have two
names. Use natural logarithms and put b = √10.

Suppose F − F is the whole circle. Then

* The entropy is at least log b, so p(n) ≥ b^n for every n.
* C = liminf p(n)/b^n is at least 2, sharply. In particular p(n) ∼ b^n
  is impossible.
* If C = 2, X contains every sequence alternating between two digit
  sets A,B, in both phases. Every residue mod 10 has exactly one
  expression a − d with a in A, d in B. Thus up to order the sizes
  are 2,5 or 1,10. In particular p(2j) ≥ 2·10^j − 1 and
  p(2j+1) ≥ 7·10^j − 1 for every j ≥ 0 (use j ≥ 1 for even lengths).
  Both bounds can hold simultaneously with equality. Additional
  sequences outside this alternating system are not ruled out.
* Even C ≤ 2 + 10^(-8) forces at least six recurrent digits and
  liminf p(2j+1)/b^(2j+1) > 2.20. Thus the odd lower limit always
  exceeds 2 + 10^(-8). No sharp universal odd constant is claimed.

The hypothesis is the sole input. For π these are conditional
consequences of the [two-tail test](20261227-simultaneous-tails.md#two-arithmetic-tests).
See also the [finite pair bound](20261227-fifteen-pairs.md). The example below
shows why this premise alone cannot give every decimal word.

## An ergodic lift

A pair of length-n cylinders maps under subtraction into a circle arc
of length at most 2·10^(-n). Hence 2p(n)^2 ≥ 10^n. Submultiplicativity
gives the entropy claim. Assume C finite, so the entropy is log b.

Take an ergodic invariant measure λ on X × X under simultaneous shift
projecting by subtraction to Haar. Indeed choose preimages of successive
uniform meshes and pass to a weak limit, then average the shifts and
pass to another limit. The projection stays Haar since subtraction
intertwines the shift with multiplication by 10. An extreme invariant
lift is ergodic since Haar is ergodic. Here and below Haar is ergodic
also for multiplication by 10^m, for instance by the independent digit
description. Let μ,ν be the ergodic marginals.

For the length-n prefixes U,V under λ, no joint atom has mass exceeding
2·10^(-n). Hence

    n log 10 − log 2 ≤ H(U,V) ≤ H(U) + H(V) ≤ 2 log p(n).

Both marginal entropy rates are log b. Along the subsequence realizing
C the mutual information is at most 2 log C + log 2 + o(1). Since it
is nondecreasing, the same bound without o(1) holds for every n. Thus

    λ ≪ μ × ν.

Indeed, the bound is on relative entropy compared to the product on
every finite prefix partition. For each union E of its atoms the bound
is at least λ(E) log(1/(μ × ν)(E)) − log 2 by grouping into E and its
complement. Approximation by cylinder unions for the sum of the measures
gives absolute continuity.

## Where the factor two comes from

If μ and ν are distinct, they are mutually singular by ergodicity and
we have r = 2 invariant laws μ_i of entropy log b. Otherwise μ = ν.
If μ × μ were ergodic then λ would equal μ × μ by absolute continuity
and invariance (apply the pointwise ergodic theorem). Its difference
projection has Fourier coefficients equal to squared moduli of the
coefficients of the projected μ. Thus μ would project to Haar and have
entropy log 10, a contradiction.

We recall the elementary eigenfunction argument for one-sided shifts.
For an ergodic probability and shift T, nonergodicity of its square
product gives a nonzero invariant square-integrable kernel with mean
zero, hence with zero mean in each variable by ergodicity. The associated
compact integral operator K satisfies K = U K U* for the Koopman isometry
U, since applying U on both kernel arguments implements U K U*. Thus
K K* = U K K* U* and K K* commutes with U. A nonzero eigenspace of
K K* is finite-dimensional, orthogonal to constants and invariant
under U. It contains an eigenfunction of U.

For any nonconstant such eigenfunction f of μ take |f| = 1, possible by
ergodicity. The ratio f(x)/f(y) is constant λ-almost surely. By absolute
continuity the corresponding level has positive product measure, so the
law of f has an atom. This law is invariant and ergodic under multiplication
by its eigenvalue, so it is uniform on a cycle of some finite length r ≥ 2.
Conditioning on these phases gives r mutually singular laws μ_i cyclically
permuted by shift. Their uniform mixture is μ.

In either case write τ for the permutation of the laws and H_i(n) for
their prefix entropies. Put a_i(n) = H_i(n) − H_i(n−1), and denote
uniform averages by bars. Conditioning reduces entropy, giving

    a_i(n+1) ≤ a_{τ(i)}(n).

Thus the average increments decrease to log b, the entropy rate of
the uniform mixture. Indeed, mixture entropy differs from the averaged
entropy by at most log r. In fact, for any weights w_i we have

    log p(n) ≥ ∑ w_i H_i(n) + H(w) − o(1).

The finitely many singular laws can be classified from prefixes with
error tending to zero under each law by approximating disjoint full
measure sets by cylinders. Hence conditional entropy of the index tends
to zero uniformly over the weights. Uniform and optimized weights give

    E_n = H̄(n) − n log b  nonnegative and nondecreasing,
    C ≥ r exp(sup_n E_n),      p(n) ≥ (1−o(1)) ∑ exp(H_i(n)).      (1)

This proves C ≥ 2. In particular if C < 3 and μ = ν, all nonconstant
eigenfunctions of μ must have eigenvalue −1. On either of the two phases
the square shift T² has no nonconstant eigenfunction. To see this,
an eigenfunction g on phase 0 with eigenvalue z would extend to one for T
by taking g on phase 0 and w^(-1) g ∘ T on phase 1 with w² = z.
For z = 1 choose w = 1 and use ergodicity. For z ≠ 1 neither square root
is ±1. The same argument applies on phase 1.

Consequently T² on each phase is ergodic with ergodic square product, by
the kernel argument above. Each cross product of phases is a factor of a
square product via T on one coordinate and is also ergodic. The phase
relation under λ is fixed by ergodicity. Conditional on either occupied
phase pair λ is the respective independent product by invariance under
T² and absolute continuity. Each such pair projects by subtraction to
Haar since the projections are invariant under multiplication by 100
and average to Haar. Equal phases are impossible by the squared Fourier
argument (a Haar projection on a single phase would already force
p(n) ≥ 10^n). Thus the two phases are opposite and

    μ̂_0(h) conjugate(μ̂_1(h)) = 0        (h integral, h ≠ 0),            (2)

using decimal evaluation in the Fourier transform.

## Exact equality

At C = 2 we have r = 2 and E_n = 0 for all n. Each increment inequality
is an equality. Hence the digits under each μ_i are independent with
successive laws given by its phase itinerary, since then
a_i(n) = H_{τ^(n−1)(i)}(1). In the distinct invariant case each law would
be iid with at least four symbols, contradicting the entropy of X.
In the alternating case write A,B for the supports of the two first
digits. Independence gives |A||B| ≤ 10 by the entropy of X, and entropy
of the measures gives |A||B| ≥ 10 with equality only at uniformity.
Both full alternating supports belong to X.

For h = 1,...,5 the infinite Fourier product for either phase has no
vanishing factor after the first digit. At digit j ≥ 2 all points lie
on an arc of length at most 9h/10^j < 1/2 in turns, and deviations of
the factors from 1 are summable. Thus (2) forces the mod-10 difference
of the two independent uniform digits to have all nontrivial Fourier
coefficients zero by conjugacy. All ten ordered pairs represent
different residues. In particular |A ∩ B| = 1. Counting both phases
and subtracting the single common word proves the bounds.

## Stability with explicit slack

Suppose C ≤ 2 + 10^(-8) and let a = log(C/2) ≤ 5·10^(-9).
By (1), r = 2 and E_n ≤ a. The following finite-entropy estimate
works in either of the two cases for τ. Write P_i for the first digit
law under μ_i. Along a subsequence realizing C choose the index I
uniformly and sample the length-n word W from μ_I. Its law has
relative entropy at most a + o(1) compared with uniform on all p(n)
words, by the mixture formula. Conditional on I and the first n−1
digits, let Q be the law of the last digit, and let L be the uniform
law on all allowed continuations of that prefix in X. Then

    E D(Q ‖ L) ≤ a + o(1),       E D(Q ‖ P_{τ^(n−1)(I)}) ≤ a.

For the first inequality use the chain rule against the uniform
word law and add at most H(I | first n−1 digits) = o(1) to condition
on I. The second left side equals H̄(1) − ā(n). Pinsker's inequality
and the squared triangle inequality give expected squared total
variation between L and P_{τ^(n−1)(I)} at most 2a + o(1). Thus
each P_i is within 2√a < 0.00015 of some uniform digit law on A_i
by taking a good prefix for that index and passing to a limit.

Writing k_i = |A_i|, the entropy discrepancy |H_i(1) − log k_i| is
less than 0.002 by coupling with disagreement t ≤ 0.00015 and bounding
the conditional entropy by −t log t + t + t log 9. Since
log 10 ≤ H_0(1) + H_1(1) ≤ log 10 + 2a, the integer k_0 k_1 equals 10.
The distinct invariant case is impossible since each H_i(1) would
lie in [log b, log b + 2a], too far from any log integer.

In the two phases, a_i(2j) + a_i(2j+1) ≥ 2ā(2j+1) ≥ log 10
for j ≥ 1. Thus H_i(2j+1) ≥ H_i(1) + j log 10, and (1) gives
the stated odd bound since 7 exp(−0.002)/√10 > 2.20.

In fact the two sets A_i still tile modulo 10. For either phase the
four-digit law differs in relative entropy from the product of its
own digit marginals by at most 8a. Indeed the average discrepancy is
4H̄(1) − H̄(4) ≤ 4a. Hence replacing these four digits by independent
uniform digits on their respective sets costs at most 2√a + 8√a
in total variation. At each h = 1,...,5 dropping the remaining digits
costs at most 2πh·10^(-4) in complex Fourier error. Together the error
is at most 20√a + π/1000 < 0.005. The modulus of the product of the
last three uniform Fourier factors is at least

    cos(0.45π) cos(0.045π) cos(0.0045π) > 0.15.

By (2), one first-digit factor has modulus below 1/30 for each h.
Hence the mod-10 distribution ρ of a difference of independent uniform
digits from the two sets has all nontrivial Fourier coefficients below
1/30 in modulus. If it were nonuniform, Parseval and the integral
multiplicities would give

    9/900 > ∑_{h=1}^9 |ρ̂(h)|² = 10 ∑_d (ρ(d) − 1/10)² ≥ 1/5,

a contradiction. The sets intersect in one digit and their union has
at least six digits. Each appears since the total variation errors
are smaller than 1/10.

## Sharpness

Take A = {0,1}, B = {0,2,4,6,8}. Use a single infinite sequence
alternating A,B that contains every finite alternating block in the
correct phase infinitely often, e.g. concatenate all even-length
blocks starting in A in increasing lengths. Its recurrent language
is exactly the union of the two alternating languages. Opposite
phases give digit differences in the consecutive ranges [−8,1] and
[−1,8], alternately. The possible differences thus fill an interval
of length one containing 0 in its interior, by translation of ordinary
decimal expansions. This proves sharpness.

Even the direct triadic pair condition can be retained if the two
starts are free in each dyadic band [2^k,2^(k+1)). At every sufficiently
large k prescribe two opposite-phase blocks of length ⌈2√k⌉ at starts
2^k and 2^k + 2^(k−1) + 1 (count digits skipped, with the first
digit in A), using sequences whose difference is 1/q for the prescribed
power of three q comparable with k. Then even after multiplying the
tail difference by q the error is at most 2q·10^(−⌈2√k⌉) < 10^(−√k).
Fill the growing gaps with a repeated enumeration of all allowed
blocks respecting the phases. This preserves the exact recurrent counts.
