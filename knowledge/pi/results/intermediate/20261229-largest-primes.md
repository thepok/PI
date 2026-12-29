# Prescribing the polynomial observations at the largest primes

**Label — proof sketch.** Use V(m,p) from the
[observed residues](20261229-shell-residues.md#the-observed-residues),
represented in [0,p). There is **no multiplier average** here.
The observed value is the polynomial coefficient V itself. For the
actual numerator this amounts to reading R_m modulo p after division
by the explicit unit 20 chi 2^(2−2m−floor(5m/2)) D_m/(p Phi_m),
where chi=(−1)^((p−1)/2).

Fix r≥1 and 7/12<theta≤1. For constants c,C>0 depending on these
parameters put L=floor(c log log N). For every sufficiently large N
and **every** array of r by L decimal digits there are at least

    N^theta / (log N)^C

starts m with all L rows in [N,N+N^theta] having the following
properties. The r largest primes p_1>...>p_r below 4(m+j) are the
**same primes** for all 0≤j<L. They are within O_r,theta(L) of 4m,
so all are in every shell. The prescribed array is exactly

    floor(10 V(m+j,p_i)/p_i),     1≤i≤r, 0≤j<L.                (1)

One may even replace 10 by 32 and use symbols 0 through 31.
Alternatively, for a single row one may prescribe the leading L
decimal digits of V(m,p_i)/p_i at each of these r primes. The constants
can be taken the same. In both versions the starting row m may
be required to lie in any prescribed residue class modulo M≤L. In particular these assertions apply to fixed
simultaneous primes in a row selected by the theorem, with no freedom
to skip intervening primes.

## A dyadic calculation at the top of the shell

Write k=(4m−1−p)/2 and define the rational

    c_k=[z^k] (1+6z+25z²)^((2k+1)/2) (1−25z)^(−(6k+7)/4).

Since m=(2k+1)/4 modulo p and k<p, ordinary coefficient extraction
gives V(m,p)=c_k modulo p. Moreover

    c_k = A_k/2^e(k),      A_k odd,     e(k)=2k+v_2(k!).

Indeed the first factor has integral two-adic coefficients, using
1+6z+25z²=(1+3z)^2+16z² and the binomial series for its square
root. In the second factor the coefficient of degree h has valuation
−2h−v_2(h!), since all rising factors have odd numerator over four.
The degree-k term is uniquely minimal. All coefficients are integral
at odd primes by the binomial formula for exponents integral there.
Also |A_k|≤exp(O(k+1)) by Cauchy's estimate on |z|=.01.

Consider an initial row n and a possible prime p=4n−a for positive
odd a. At row n+u the index is k=(a−1)/2+2u. The phase in (1)
before flooring is

    V(n+u,p)/p = (−A_k p^(-1) mod 2^e(k))/2^e(k) + c_k/p    (mod 1),

where the inverse is dyadic. For k=O(log log N), the error |c_k/p|
is o(2^(−e(k))). For any fixed residue class of n modulo 2^b,
if e=e(k)≥b+2, the possible dyadic terms as n varies fill one
translated grid of 2^(e−b−2) points. Indeed p runs over one odd
class modulo 2^(b+2), and inversion and multiplication by −A_k
preserve that form of the class. Select one point by extending
the prescription on n to modulus 2^(e−2).

Thus targets can be met successively in increasing k provided
each new e is larger by at least five (initially e≥7). A row
step costs exactly two in k, and e(k+2)−e(k)≥5. A translated
32-point or finer dyadic grid hits every base-32 cell. Every point
has odd numerator, hence distance at least 2^(−e) from the cell
boundaries. For decimal digits one can aim at the cell middles.
A single target of L decimal digits can likewise be met by a jump
of 5L bits, since 32^L>10^L.

## Forcing the primes without knowing which forms win

Use [Maynard, Dense clusters of primes in subsets, Theorem 3.4](https://arxiv.org/pdf/1405.2593#page=3)
with r and a fixed 0<eps<theta−7/12. It gives a fixed K such that,
for admissible K-tuples of positive linear forms with slopes at
most (log X)^(1/eps) and nonnegative constants O(X), at least r
forms are prime at ≫Y/(log X)^K integers in [X,X+Y] whenever
X^(7/12+eps)≤Y≤X.

List the r-subsets S of {1,...,K} and give each its own trial
block of L rows, at shifts u_S=0,L,2L,... from n. Write T for the
total length of these blocks. Choose increasing prime offsets
a_1,...,a_K, starting above 10T and with successive gaps above
10T, all ≤H=O_K(T). This is possible by the prime number theorem
on fixed proportional intervals. Enlarge H to include 4T.

For each candidate prime p_i'=4n−a_i and each S containing i,
prescribe its digits on the block at u_S using the row of the
target array corresponding to the rank of i in S. The k indices
for different i are disjoint and ordered. Within one i they advance
by two or more, since the trial blocks are disjoint. The dyadic
calculation therefore imposes just one congruence on n modulo
2^O(H). For the single-row L-digit version prescribe only the
first position of each trial block, obtaining the required jumps. Within one prime
the increase in e is then at least 5L. On changing primes, k increases
by more than 3T, so e increases by more than 6T.

Exclude every other prime between 4n−a_K and 4(n+T). For all odd
primes through sqrt(H) set n=0 modulo the prime. Every odd a in
[−4T,a_K] with composite absolute value now gives composite 4n−a,
while the chosen offsets are unaffected for large N. There remain
only O(H/log H) unintended offsets (including ±1). For each, use
a distinct auxiliary prime q>2H of size O(H), imposing 4n=a mod q.
These conditions do not kill any wanted form. All the odd moduli
together have product exp(O(H)) by the prime number theorem.

Combine the prescriptions into n=Bu+b, B≤exp(O_K(L)), choosing
B≤b<2B and B larger than H. The forms 4Bu+4b−a_i are admissible.
At a prime dividing 4B none vanishes. All other primes exceed K
for large N and each form rules out only one residue. Taking c
sufficiently small makes B≤(log N)^(1/2). Apply the stated theorem
on an interval of u for which N≤n≤N+N^theta/2, of length
asymptotic to N^theta/(2B) and with left endpoint asymptotic to
N/B. The hypotheses on size and interval length follow.

For each success take S to be the r smallest indices of prime
forms. At m=n+u_S the corresponding primes are precisely the
largest r on every target row, including shifts to the right of n.
That block has the desired readings. The bounded number of possible
shifts costs only a constant in passing from n to distinct m.
This proves the claim.

## Arbitrary residue classes for the starting row

Both prescriptions hold with the same lower count even when
requiring $m\equiv r_0\bmod M$ for **any** integer $1\le M\le L$
and any class $0\le r_0<M$. The constants can be chosen uniformly.
In particular one can prescribe entire low binary suffixes of the
starting index up to $\lfloor\log_2 L\rfloor$ bits while keeping
the raw leading-digit array free.

Space the trial blocks by $M\lceil L/M\rceil$ rows, a multiple of
$M$ in $[L,2L)$. Let $T$ count the padded length of all blocks.
Use offsets $a_i=4r_0+q_i$ with $q_i$ increasing primes greater
than $10T$, separated by more than $10T$, all $O_K(T)$.
Set $H$ large enough to cover the offsets and also $4T+4r_0$.
Start the dyadic choice with $n\equiv r_0\bmod 2^{v_2(M)}$.
The first value of $e(k)$ exceeds $v_2(M)+5L+2$ for large $N$,
so there is ample room even for the single-row prescription.

For the odd part impose $n\equiv r_0$ modulo that part of $M$
and modulo each odd prime up to $\sqrt H$. In the exclusion
argument apply the small-divisor test to $|a-4r_0|$ instead of
$|a|$ for each unintended odd offset $a$. The absolute values
are bounded by $H$. Again there are only $O(H/\log H)$ remaining
unintended offsets, and auxiliary primes above $2H$ work as
before. None of the wanted forms is killed, since its value
modulo every odd prime dividing $M$ or below the cutoff is
$-q_i$ with $q_i>\max(M,\sqrt H)$. The extra factor in the
modulus is at most $M$, so the bound $\exp(O_K(L))$ is unchanged.
Every winning trial now starts at the required residue.

## Scope

For example one can force every one of these r observation strings
to differ in at least .8L−O(1) places from **every** two-digit
string, by prescribing periodic repetitions of 0123456789. Or one
can prescribe the same deviation on the leading digits of all r
fractions on one row. The result concerns the actual unscaled
polynomial coefficients at multiplier one. Their unit factors in
the numerator test are essential. A three-pair tail of π has not
been shown to force a corresponding two-digit restriction on
(1), and the controlled primes have total log weight only O(r log N) per row,
or O(r L log N) if counting the rows separately.
No conclusion about a fourth pair of π follows.

## Two largest primes, five common rows

**Label — experiment.** With Python 3.10+ and assertions enabled, run

    python -B workflows/experiments/pi_largest_primes.py

The script uses only the standard library. The following two primes
are the largest and second largest below every 4(m+j), 0≤j≤4,
and both exceed 3(m+j). Reading floor(10 (V(m+j,p) mod p)/p)
in increasing order of j gives the indicated strings.

    m   = 335208117813624505657523303010218661722123112830
    p_1 = 1340832471254498022630093212040874646888492451313   31415
    p_2 = 1340832471254498022630093212040874646888492451293   92653

The search used offsets 4m−7 and 4m−27, making the two
lists of k indices 3,5,...,11 and 13,15,...,21. Lifting toward the
ten cell midpoints successively fixed p_1 modulo 2^60. To simplify
the prime certificates it used

    p_1 = x(x+19)+1,     p_2 = (x−1)(x+20)+1.

The even root in the prescribed dyadic class is x_0=729507033831423312.
The scan used x=x_0+t·2^60 from t=1000000, using small-divisor and
Fermat filters and looking for easily factored x+19 and x+20.
The supplied witness has t=1004355. No search assumption enters
verification.

The checker factors the indicated parts of p_i−1 by verifying the
supplied products and trial-dividing each factor. Each part exceeds
sqrt(p_i), and base 5 certifies both primes by Pocklington's criterion.
All 20 intervening odd candidates other than p_1 above p_2 fail
Fermat's test at base 2. Finally the checker verifies the exact
dyadic lifts against a separate integer expansion of the original
coefficient V. These strings were deliberately specified before selecting the row.
They give no evidence about untested decimal positions of π.
