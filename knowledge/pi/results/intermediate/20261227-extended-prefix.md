# Testing unchanged predictions on a longer decimal prefix of π

**Label** — `experiment`. The earlier finite tests used 4,700,000
fractional digits. We extended this to 16,777,316 fractional digits
and used the next complete windows at the thresholds already recorded
in the linked notes. These are deterministic checks of those predictions.
They do not give independent random trials, positive limiting densities,
or proofs of recurring words. Some new windows overlap the old input.
In particular $k=22$ starts at 4,194,304. The entire $k=23$ band is new.

## Results

For the dyadic tests $N=2^k$, both levels have $H=4$ and the largest
power of three at most $2k$ is still 27. The longer input adds no
evidence about how those parameters behave when they grow.

| Test | $k=22$ | $k=23$ |
|---|---:|---:|
| [Primitive returns](20261227-primitive-return.md) with $q=243$, count | 28 | 35 |
| Same test with $q_0=27$, count | 23 | 37 |
| [Best short-period depth](20261227-period-depth.md) | 6 | 8 |
| [Repeated labels](20261227-repeated-residues.md), maximum | 14 | 17 |
| [Signed difference](20261227-signed-difference.md), ordered pair count | 17 | 55 |
| Minimum count in that prediction | 2 | 8 |
| [Nine-point grid plus one](20261227-simultaneous-tails.md), maximum depth | 5 | 6 |
| Qualifying prefix and coset pairs at that depth | 35,201 | 19 |

For the repeated labels the maximizing tuples $(t,M_t,b)$ are
$(3,37,21)$ and $(3,37,23)$. Both counts exceed the proposed minimum
of three. Seventeen of the eighteen possible unit labels occurred
in a single class at $k=23$. The aligned 11/12 digit-sum parity
control gives zero for both primitive tests, depth three and no
repeated-residue hits on both levels. The primitive counts for π
also agreed with a separate scan on 24-digit brackets, and the
repeated-label sets were counted again using 23 places.

The nine-point grid witnesses have (prefix, coset, extra) equal to
(`00011`, 1, 0) and (`036677`, 0, 4), respectively. The scan checked
seven-digit bins with 17-place integer brackets and an 18th place
available in case of ambiguity. For the signed difference, examples
of $(m,n)$ are $(8019060,6907862)$ and $(14008864,10112752)$.

The [four separated starts](20261227-signed-lifts.md) test gave
$(4325416,5732440,6955447,8051638)$ and
$(8650753,11922460,13924093,15874272)$, with the original 15-place
search and 30-place verification. The isolated-digit control returned
no certificate at either level.

The [relative gap](20261227-relative-gap.md) test succeeds for π
at all newly accessible exponents, namely $24,25,26$ at $\eta=1$
and $26,27$ at $\eta=8$. The decimal Thue–Morse bit stream fails
at each of those exponents. The cumulative π count is now 21 of
24 at $\eta=1$.

## A control separates on the next grid

For [translated grids](20261227-translated-grids.md) the next complete
level is $k=8$, $q=6561$, $N=6\,561\,000$. The thresholds on $S^-$
are $4101$ and $4182$ after rounding up. The second includes the
sample-calibrated extra term $\sqrt{qu/3}=81$ with $u=3$.

| Input | At translation zero | $S^-$ | $S^+$ |
|---|---:|---:|---:|
| π | 4275 | 4250 | 4311 |
| Avoid 9 | 3034 | 3020 | 3045 |
| Avoid 99 | 4042 | 4001 | 4066 |

The control omitting 99 passed the basic threshold on every earlier
level from 3 through 7. Here even its **maximum** over translations
falls below that threshold. π passes both on this level. These data
cannot distinguish the two proposed asymptotic bounds for π.

## A finite adversarial control for the lift thresholds

**Label** — `proof sketch`, with an exact finite integer count. The
listed control avoids 99 by forbidding 9 at one parity. Neither
threshold distinguishes *all* 99-avoiders at a fixed level. In fact
one can construct a single irrational omitting 99 everywhere whose
translation-uniform score exceeds the measured π score at every
level 3 through 8 simultaneously. This is a deliberately fitted
control, not a random benchmark and not a counterexample to the
asymptotic lift implication.

Keep the translated-grid notation. For each of these levels take
$L=\lceil\log_{10}(100N)\rceil$. For $c=1,3$ and $0\le a<q$,
use the padded $L$-digit word for the integer
$$
          \left\lfloor\frac{(4Ga+c)10^L}{4N}\right\rfloor.
$$
Keep only words not containing 99. Their exact counts are:

| $k$ | $L$ | $c=1$ | $c=3$ | Guaranteed $S^-$ |
|---:|---:|---:|---:|---:|
| 3 | 5 | 27 | 26 | 22 |
| 4 | 6 | 79 | 79 | 79 |
| 5 | 7 | 231 | 230 | 230 |
| 6 | 7 | 689 | 688 | 688 |
| 7 | 9 | 2036 | 2035 | 2035 |
| 8 | 9 | 6096 | 6091 | 6091 |

At each level let $s$ be the minimum of the two counts and
$\lfloor N/(2(L+1))\rfloor$. Place $s$ distinct retained words
for each $c$ at disjoint starts in $[N,2N)$, with one separator zero
after each. All six windows are disjoint, so these constraints
are simultaneous. Fill the unassigned positions with zeros and
append an irrational binary-digit tail beyond the final window
(e.g. ones at square indices and zeros elsewhere). No 99 occurs,
including across the word boundaries. At each assigned start,
$Nx_i$ differs from $Ga+c/4$ by less than $N10^{-L}\le1/100$,
regardless of the remaining digits. For any translation $\theta$,
one of $1/4,3/4$ has circular distance at least $1/4$ from $\theta$.
For that choice of $c$ all $s$ corresponding values have the
same residue modulo $G$ after flooring $Nx_i-\theta$ and
reducing modulo $N$, with distinct labels modulo $q$. Thus
$S^-\ge s$. This verifies the table without a long digit sweep.

The integer count can be reproduced directly:

```python
for k in range(3,9):
    q,G = 3**k,10**((k+2)//3)
    N = q*G
    L = len(str(100*N-1))
    counts = [sum("99" not in str((4*G*a+c)*10**L//(4*N)).zfill(L)
                  for a in range(q)) for c in (1,3)]
    print(k,L,*counts,min(*counts,N//(2*(L+1))))
```

This does not contradict the recorded deterministic comparison or
the proof that one fixed word-avoider cannot keep a constant
fraction of the lifts on unbounded levels. It isolates the role
of the finite control construction and the indispensable
unbounded-level quantifier.

## Reproduction

Use Python 3.10+, NumPy and gmpy2. Run from the repository root,
choosing a fresh output path in place of `DIGITS`. The
[generator](../../../../workflows/experiments/pi_extended_digits.py)
computes directed MPFR bounds for π and converts each dyadic rational
to a scaled floor by exact integer arithmetic. Both floors agreed and
the entire original tracked prefix matched. This check relies on the
arithmetic libraries (tested with gmpy2 2.3.2 and MPFR 4.2.2).
The SHA-256 of the fractional digits followed by one LF is
`88883b93aa8f21487bdb3877c4359a5f848fb8ed31385808e4bf41b3f4ca3510`.
The larger file can be regenerated and is not tracked.

```
python workflows/experiments/pi_extended_digits.py DIGITS
python workflows/experiments/pi_extended_returns.py DIGITS
python workflows/experiments/pi_nine_grid.py DIGITS
python workflows/experiments/pi_signed_difference.py DIGITS
python workflows/experiments/pi_signed_lifts.py DIGITS
python workflows/experiments/pi_relative_gap.py DIGITS
python workflows/experiments/pi_translated_grids.py --extended --digits DIGITS
```

The [return checks](../../../../workflows/experiments/pi_extended_returns.py)
reuse the original integer routines on the two added levels. The
other commands select the extended windows by file length or the
explicit flag. To repeat the earlier grids, omit the extended flag
and use `--full` with the tracked input.
