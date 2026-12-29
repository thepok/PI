# The ratio of two actual shell observations at multiplier one

**Label — proof sketch.** Let z(m,p) be the actual normalized residue
R_m mod p, including all the units from the
[observed residues](20261229-shell-residues.md#the-observed-residues).
Write ht(A/B)=max(|A|,B) in reduced form with B positive.

Fix 0<alpha<1/4. There is c=c(alpha)>0 such that, for every
sufficiently large m with D_(m+1)=D_m, the following holds at the
primes

    4m−c log m < p < 4m.

Both z(m,p) and z(m+1,p) are nonzero. Apart from **at most one**
of these primes the quotient z(m+1,p)/z(m,p) has no rational
representative s with

    ht(s) ≤ m^alpha,               v_2(s) > −8.                  (1)

Here logs in interval lengths can be natural. For instance, outside the same exception, for
every integer 1≤b≤m^alpha with 256 not dividing b, the absolute value of the centered
residue of b times that quotient is greater than m^alpha. No choice
or averaging of a multiplier is needed for (1).

A direct consequence for the actual unscaled phases is that apart
from at most one prime the two successive points z(j,p)/p, j=m,m+1,
cannot **both** lie within m^alpha/(2p) of 1/2. Indeed the two
integers 2z(j,p)−p would both be odd and of absolute value at most
m^alpha, giving an odd-over-odd representative. More generally one
can use any odd multiples of 1/2^u and radii m^alpha/(2^u p) for
both rows, with any common u≥1, even chosen per prime.

There are intervals of ≫log N successive rows m around scale N with
a common set of ≫log log N such primes, on which the D condition
holds for all but o(log N) steps. In particular at some **one**
row a set of primes of total log weight ≫(log N)log log N avoids
the central arc. Taking all steps gives ≫(log N)^2 log log N in
row-prime weight. These are shrinking arcs at a thin set of primes.
The single-row weights remain sublinear. No fourth pair follows.

## Reducing the unknown units

Set a=4m−p, k=(a−1)/2. By the dyadic calculation of
[the largest primes](20261229-largest-primes.md#a-dyadic-calculation-at-the-top-of-the-shell)
the two polynomial factors are represented by c_k and c_(k+2)
of heights exp(O(k+1)). Their quotient has two-adic valuation
−(e(k+2)−e(k))≤−5. For c sufficiently small both have nonzero
reductions. Write d=2+floor(5(m+1)/2)−floor(5m/2) in {4,5}.

In the step from m to m+1 an entering prime of Phi divides 2m+1.
An exiting prime divides 3m+1 or 3m+2, including at the square
cutoff, as in [grid rigidity](20261228-grid-rigidity.md). For the cutoff, a prime square in
(3m,3m+3] must equal 3m+1 since squares
of primes above three are 1 modulo three. Each of the three
integers can supply at most one distinct such large prime, since
two different primes above sqrt(3m) have product >3m+2.

Let b be the entry indicator and I a subset of {1,2} specifying
the exits. Write U for the cofactor of the entering prime in 2m+1
(or 1), and V_l for the cofactor of the corresponding exiting
prime in 3m+l (or 1). Put V=V_1 V_2. These are ordinary integers,

    U odd,     U,V_l ≪ sqrt(m),     V_l divides 3m+l.

Write rho_p=z(m+1,p)/z(m,p). Since m=a/4 modulo p, exactly

    rho_p = C_p U/V mod p,
    C_p = 2^(−d) (c_(k+2)/c_k)
          times prod_(l in I) ((3a+4l)/4) times ((a+2)/2)^(−b).

In particular v_2(C_p U/V)≤−4−5−2|I|+b≤−8. The heights of C_p
are at most exp(O(c log m+1)). The crucial point is that U,V
are the *same* for every prime in the comparison. They need not
be bounded or fixed in advance.

## Two primes determine the rational lift

If two distinct primes p_i=4m−a_i had representatives s_i as in
(1), write A_i/B_i=s_i/C_(p_i) in lowest terms. Both are nonzero
and the four integers have absolute values at most H=m^gamma with
alpha<gamma<1/4, by taking c small. The same choice works for heights up to
2m^alpha in (1), so the central arc may use each row's own
index when summing over rows. For integers h_i we have

    A_i V−B_i U = h_i p_i.

Then h_1 A_2−h_2 A_1 is an integer of size

    O(H² log m/m + H²/sqrt(m)) = o(1)

by substituting from the two equations. Thus h_i/A_i is a common
rational lambda. If nonzero, |lambda|≥1/H, and

    V = lambda p_i + (B_i/A_i)U

gives V comparable to |lambda|m since H sqrt(m)=o(m/H).
The two numbers B_i/A_i are different because p_1 and p_2 differ.
Eliminating U gives

    Delta V = 4m J+K,
    Delta = B_2 A_1−B_1 A_2,
    J = lambda Delta,
    K = lambda (a_2 B_1 A_2−a_1 B_2 A_1).

Here J and K are integers, J nonzero, and both are
O(|lambda| H² log m). Since V_l divides both V and 3m+l,
it divides 3K−4lJ. At least one of these two latter integers
is nonzero, so

    V ≪ |lambda| H² log m sqrt(m) = o(|lambda|m),

a contradiction. Hence lambda=0, forcing both s_i to equal C_(p_i) U/V
as rationals. Their two-adic valuations contradict (1). In fact whenever
two low-height representatives exist without a valuation restriction,
both are exactly the indicated rationals.

## Availability of clusters

Apply [Maynard, Theorem 3.2](https://arxiv.org/pdf/1405.2593#page=3)
with X=4N and y=floor(c log N/10). It gives intervals (x,x+y]
with x in [X,2X] containing ≫log y primes. Use all these primes and
start at m=floor((x+y)/4)+1. For the next y steps the same primes
remain in the prescribed band by the choice of y. Only o(y) steps change D. Indeed each change requires a prime
power between 4m and 4m+4. A fixed primorial leaves at most its
coprime density times O(y) candidates plus bounded rounding error.
Each prime in the primorial contributes at most one power to the
whole interval for large N. Letting the primorial grow gives o(y)
uniformly. Summing the two-row exclusion over the other steps
proves the weight assertions.

There is also an aggregate version of the last assertion. For every
large N, ≫N distinct row-prime observations with row in [c'N,3N] avoid
the central arc at multiplier one, of total weight ≫N log N. Indeed
[Maynard, Theorem 3.3](https://arxiv.org/pdf/1405.2593#page=3)
with modulus one and a single successor gives ≫X/log X primes p up to 2X whose next
prime is within y (take the fixed parameter min(c/30,1/2)
at 2X). By the prime number theorem one can discard all
p below c'X for a sufficiently small fixed c'>0.
For each such starting prime take all m with
p+2y≤4m≤p+3y. The two primes are inside the band. The D changes
discard o(y) choices per start as before. Thus
≫N incidences remain. If h≥1 distinct starting primes contribute
to a row, their successors together with them give at least h+1
primes (include the successor of the largest start). At least h
of these give the raw two-row exclusion, with multiplicity at most
two upon counting single rows. This proves the claimed total.
