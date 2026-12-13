# A fixed target for three recurrent decimal digits

Status of the reduction: `proof sketch`, with a finite integer check below.
The proposed π input is a `conjecture`. No new occurrence theorem for π is claimed.

## Smaller target

Show that at least three distinct decimal digits occur infinitely often in π.
The repository already proves [two recurrent digits](../../../../TheoryLib/PiDigits/T13PiDigitsTwoRecurrentDigits.lean).
A sufficient input is **R3-9PI**: arbitrarily late decimal shifts of 9π
have fractional part in (109/1000, 180/1000). In particular, it suffices to
show that the single block `15` occurs infinitely often in 9π.

## Reduction

If at most two digits recur in π, then beyond some cutoff every digit is
in some pair {a,b} with a < b. Put h = b−a. For every sufficiently large n,
the fractional part of 10^nπ has the form a/9 + h c_n/9, where all decimal
digits of c_n belong to {0,9}. Hence the fractional part of 9·10^nπ equals
the fractional part of h c_n.

The first three digits of c_n place it in [p/1000,(p+1)/1000] for
p in {0, 9, 90, 99, 900, 909, 990, 999}. For each h=1,…,9 these
intervals, multiplied by h and reduced modulo 1, all miss the open
interval (109/1000, 180/1000). The complete finite check, in integer
arithmetic (j is a possible integer part), is:

```python
prefixes = (0, 9, 90, 99, 900, 909, 990, 999)
assert all(
    h * (p + 1) <= 1000 * j + 109 or h * p >= 1000 * j + 180
    for h in range(1, 10)
    for p in prefixes
    for j in range(10)
)
```

An arbitrarily late hit contradicts the purported two-digit tail. The
calculation checks the exclusion intervals, not a single digit of π.

## Research stop rule

Do not use the [finite-prime Ridout bounds alone](../negative/20261213-ridout-decimal-separator.md):
the same packing proof applies to a Cantor measure on any two allowed
digits, and keeps any chosen finite prefix. In particular a finite search
for hits cannot establish R3-9PI. Continue only with a π-specific input
that gives a certified late hit in the stated interval for every starting
cutoff, or with a different restriction on all two-digit tails.
