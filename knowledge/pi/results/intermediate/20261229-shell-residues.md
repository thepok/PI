# Testing the actual Salikhov numerator by its residues at primes above 3n

**Label** — conjecture. The residue identity, counting bound and
conditional implication below are proof sketches. The finite
calculations are experiments. Logs are decimal. Use D, Φ, g and R of
[grid length](20261229-grid-length.md) and the
[denominator sieve](20261228-denominator-sieve.md). There is a test for four recurrent pairs
using three consecutive denominator coefficients and **only the
polynomial part of the integrand at infinity** for the numerators.
No approximation error sign, real numerator, π digit or pole
primitive is supplied. The unknown estimate is a simultaneous
comparison of residues across primes. Separate local nonvanishing
would give no such comparison.

## The observed residues

For each m=n,n+1,n+2 and prime 3m<p<4m, put t=floor(5m/2) and

    k=(4m−1−p)/2,
    V(m,p)=[z^k] (1+6z+25z²)^(2m)/(1−25z)^(3m+1),
    z(m,p)=20 (−1)^((p−1)/2) 2^(2−2m−t) D_m/(pΦ_m) V(m,p) mod p.

Then z(m,p)=R_m mod p. Indeed R_m=−2^(2−2m−t)(D_m/Φ_m)a_m.
In the full rational companion formula in [the rational companion](20260906-salikhov-mod5-support.md),
p a_m mod p comes only from the polynomial term with integration
denominator p. It is 5 V(m,p) J_p, and Frobenius gives
J_p=−4(−1)^((p−1)/2) mod p. The degree k is below m/2.

## A weighted comparison with decimal words

Let ℓ be the first integer with 10^ℓ>max g_m over the rows used.
For every ℓ-digit string W including leading zeros, put x_W=3.W.
Allow each row any r_m in 8ℤ with |g_m x_W−r_m|≤5. Score these
choices by the sum of log p over all coordinates (m,p) where
r_m mod p differs from z(m,p). Take the minimum over choices
and words in the following family.

* Use every ordered pair a,c of distinct digits. Start with all
  strings on these digits avoiding cc and allow arbitrary changes
  in at most ℓ/200 places.

**Conjecture.** For infinitely many n the minimum exceeds .03n.

The test does not ask for candidates at the approximation scale.
It compares the residues of the explicit coefficients above with
those of integers rounded to only constant accuracy. Changing observed coordinates of total log weight at most .03n
would still leave positive distance, possibly losing the margin.

This would imply that at these lengths π's prefix needs more than
ℓ/200 changes to fit **any** of the 90 menus. Indeed for the actual
prefix W we have |g_m x_W−R_m|<2 for all large n, by the
approximation estimate and truncation. For each menu, first change
foreign digits to a, then change the second digit of any original
cc to a. Consequently on the same prefixes at least ℓ/200−1 pairs
lie outside each menu (charge foreign digits to the pair starting
there except at the last digit, and cc to its own start). This
implies a fourth recurrent pair by the usual strongly connected
graph argument and irrationality of π.

For a control, replace every observed residue by the residue
of 8 round(g_m x/8) for a fixed three-pair x with integer part 3.
Eventually its prefix is admissible, even with an arbitrary finite
initial string, and the score is zero. This applies in particular
to x=3+sum_{j≥1}10^(−j²). The control keeps the actual denominators
and uses the same rounding tolerance. It need not obey the
polynomial formula at infinity.

## What these observations leave undetermined

Even retaining the exact signed errors alongside these residue
observations leaves many possible initial digits if numerators
can vary within their residue classes. With
$M=\prod_{3n<p<4n}p$ over primes, put $S=8M4^{n+2}/D_n$.
Replace $\pi,R_m$ by $\pi+kS,R_m+kSg_m$ for any integer $k$.
Every increment of the numerator is a multiple of $8M$, since
$g_m=D_m u_m/4^m$ with $u_m$ integral. Every observed prime
above $4n$ also divides $D_m/D_n$ in its own row for large $n$.
Thus all residues and signed errors survive. By the prime number
theorem $\log S=(\log 4-3\log e)n+o(n)=-0.700823\ldots n+o(n)$.
Consequently any prescribed first $\lfloor0.70n\rfloor$ digits
after the integer part 3 can occur among these centers. This is a
freedom at each scale, with no common replacement center asserted.
The conjecture tests the full length $\ell$ across all rows.

## Why this scale and these prime ranges

The log of the ambient residue count is
3(log e)n+o(n)=1.30288... n+o(n) by the prime number theorem.
The same prime in different rows is counted separately here.
The log of the number of tested words is at most 1.011n+o(n).
Indeed ℓ=σ n+o(n), σ=4.441788..., and the rate per digit is at
most log φ+H(.005)+.005 log 9, with φ the golden ratio and H the
binary entropy in base ten. There are at most two rounded values
per row and 2^O(n/log n) possible mismatch sets. For each mismatch
set of weight ≤.03n the erroneous coordinates cost at most 10^(.03n)
choices. Thus even the enlarged family occupies at most
10^(−.26n+o(n)) of the product space. This is only a count, with
**no** independence assumption for the actual residues. The
conjecture requires avoiding that family with the specific V(m,p)
above, on the same n as the denominators. In particular a bound
for one typical prime or for a randomly shifted numerator does
not supply the estimate.

### Other tradeoffs

Use all odd primes p≤4m not dividing Φ_m, now evaluating R_m
locally by the full rational companion. If j is maximal with
p^j≤4m, retain only the integration denominators divisible by p^j
in p^j a_m mod p, and multiply by
−2^(2−2m−t) D_m/(p^j Φ_m). The log count per row is now
(4−.64527561...) log e times n+o(n), or 1.45693... n+o(n).
The removed prime powers beyond the first cost o(n).

* One such row already handles **any two digits** with ≤ℓ/200 edits.
  Its word rate is at most σ(log 2+H(.005)+.005 log 4)<1.412.
  Thus the tests with score ≤.03n occupy at most
  10^(−.014n+o(n)) of this ambient space. Escape forces every
  two-digit alphabet to miss more than .005 of that prefix.
* Three such rows handle words with any digit occurring at most
  ℓ/200 times. The rate is at most σ(log 9+H(.005))<4.302
  versus 3·1.45693... . Escape would force all ten digits to
  occur with frequency above .005 on common prefixes.

## Finite calibration

**Experiment.** The clean polynomial formula agreed with the
exact recurrence at every indicated prime for 3≤m≤40. For the
one-row all-primes test on the 90 no-cc menus, the actual residues
passed the strict .03n separation at n=8,11,12. The square-position
control failed at n=8. These small lengths have zero allowed edits.
Here is a reproducible arithmetic check, using a superset for the
actual comparisons.

Let M be the product of the all-primes set. For a menu a,a+h form
binary words B of length ℓ avoiding 11, even permitting a violation
at the middle split. Treat B as a decimal integer. Measure the
circular distance modulo 8M between R_n and

    g_n(3+a/9+h B 10^(−ℓ)).

This differs from g_n x_W by at most 1. Subtract
|h| g_n 10^(−ℓ)/9 from each distance. The minimum over all B,a,h
was in the following open intervals (lower endpoints suffice).

    n    ℓ          M                 minimum
    8   36       7713865005           (26,27)
   11   48    2893136075115           (9,10)
   12   53  703535220352965           (6131,6132)

For clarity, the displayed comparison uses the repeated a tail
beyond ℓ. Its difference from the truncation is a g_n 10^(−ℓ)/9,
so even before subtracting the nonnegative allowance, a distance
above 6 excludes every choice of r_n. One missed prime costs at
least log 3>.03n here. Use the actual recurrence for a_m,b_m.
For each h split B at floor(ℓ/2), sort the residues of the right
summands, and for each left summand and a search the neighborhood
of the required difference cyclically. Scale by 9·10^ℓ times the
denominator of g_n for integer arithmetic. For the control, use
the prefix itself and its rounded numerator, as in the proof.


## Three rows at n = 10

**Experiment.** The polynomial-only comparison above
passes at n = 10. Run the entire calibration from the repository root with

    python -B workflows/experiments/pi_shell_residues.py

Use Python 3.10+ and the local Pi Lab checkout. The optional argument
`--part three` selects just this test, its control and the polynomial
formula check. All comparisons use exact integers or rational numbers.

Here ell = 53, so no digit edits are allowed. The following counts are
of ordered (menu, word) choices surviving all rows tested so far. The
word is the same across rows. The integer lifts may differ.

| Row added | Product of primes in that row | Choices left |
| ---: | ---: | ---: |
| 12 | 3,065,857 | 5,123,346 |
| 11 | 65,231 | 78 |
| 10 | 1,147 | 0 |

A mismatch costs at least log10(31), above the required 0.30. The
square-position control has score zero on these same rows.

For each row, let M be its prime product and let Z modulo 8M be 0
modulo 8 and agree with the polynomial residues at those primes.
An exact match of that row requires and suffices that the distance of
g_m x_W to Z modulo 8M be at most 5. The script constructs Z by CRT
and checks it independently against the rational recurrence.

Write W as a repeated digit a plus h times a binary no-11 string,
where c = a+h is the second digit. For row 12 split that string
into 25 and 28 places. Sort the right summand residues with their
original words. For each left summand, search the full closed
interval of allowed right residues, including wraps. Reject a
crossing 11. Test both remaining rows directly on the survivors.
The one-row experiment uses the middle split, permits the crossing
and uses the relaxed distances in the main note. There the search
radius is the stated upper endpoint plus the allowance. Candidates
outside it cannot affect the certified minimum since an interior
candidate is found.

These finite checks do not prove escape at unbounded n.
