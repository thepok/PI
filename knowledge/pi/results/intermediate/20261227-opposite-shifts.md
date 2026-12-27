# Two opposite translates and the original digit counts

**Label** — `proof sketch`, conditional on the finite integer certificate.
This tests the original expansion using only the two ordinary digit
histograms of $x+1/27$ and $x-1/27$ on the same interval. The
multiplicative order three is used in the carry proof. The two
histograms need no subdivision into phases or joint digit counts.

On any interval of $N$ consecutive fractional positions, let $M$
be the largest of the twenty digit counts in the two translates.
Let $E_k$ be the number of digits of $x$ outside its $k$ most
frequent digits on the interval. Then
$$
              3E_2\ge N-7M-2,\qquad
              3E_3\ge N-9M-2.                              \tag{1}
$$
For example if neither translated histogram puts more than $11\%$
on any digit, at least $(N/100-2)/3$ of the original digits lie
outside **any** three-letter menu.

**Label** — `conjecture`. For $x=\pi$ the quantity $N-9M$ on
the initial $N$ starts is unbounded above. This would give at least
four recurrent digits. The weaker test with $N-7M$ would give three.
It is enough to beat the threshold on arbitrarily long intervals,
with unbounded positive surplus, or even to exceed the additive
constant 2 on intervals starting arbitrarily late. Flatness of either
translate by itself is not used as a statement about joint statistics.
No such bound for infinitely many intervals is proved.

## Carry certificate

Use the ordinary decimal expansion, terminating if possible. In
addition modulo one the two translation streams are
$0.\overline{037}$ and $0.\overline{962}$. For a phase $i=0,1,2$,
let $d=0,3,7$ respectively. Write $a$ for the current input digit,
and let $g=2g_++g_-$ encode the two carries coming from the right.
The output digits $u,v$ and the carries going left are determined by
$$
  10c_++u=a+d+g_+,\qquad
  10c_-+v=a+9-d+g_-,\qquad h=2c_++c_- .
$$
Use all four possibilities for $g$, even when the real tails
preclude some. The transition goes from $(i,h)$ to $(i+1,g)$,
with phases reduced modulo three.

For each of the 45 two-letter and 120 three-letter input menus
$A$, the [weight table](../../../../workflows/experiments/data/pi_opposite_weights.txt) contains, in order, its digits,
a positive integer $D$, two nonnegative integer vectors $W,Z$ of
length ten, and 12 potentials $P_{i,h}$ in row order. Every vector
entry is a single decimal digit. For $k=|A|$ the bounds are
$$
 \sum W+\sum Z\le(2k+3)D,\qquad 0\le P\le2D.
$$
For every transition with $a\in A$,
$$
             W_u+Z_v+P_{i,h}-P_{i+1,g}\ge D.             \tag{2}
$$
The weights can be found by integer linear optimization. Their
verification in [the Python check](../../../../workflows/experiments/pi_opposite_shifts.py) uses only integers, checking all
5,400 allowed edges and the two bounds for every menu. No optimization
package or solver output is trusted in the check.

Off the menu the left side of (2) is at least $-2D$.
Summing on the actual path and telescoping gives
$$
       D(N-3E_k)\le(\sum W+\sum Z)M+2D
$$
for a most frequent menu. This is (1).

## Sharp thresholds

The coefficients 7 and 9 cannot be decreased, even with an arbitrary
fixed additive slack. For input periods

| alphabet | period | translated maximum in one period |
|---|---|---:|
| 0,9 | 009999909090990090099 | 3 of 21 |
| 0,1,2 | 022222222211111111000100000 | 3 of 27 |

the check uses exact rational division. Both periods have lengths
divisible by three, so the ratios persist on full periods.
For irrational controls change one digit within the alphabet at each
sufficiently late square position to a different digit. The input
cannot then be periodic on a tail, since its disagreement set with
the periodic input is infinite of density zero. The periodic
translated tails have positive minimum distance to a decimal digit
boundary, as checked by their nonzero repeating fractional residues.
Consequently only starts within a fixed backward distance of an edit
can have changed translated digits. The same limiting ratios follow.

Conversely even four recurrent digits do not imply the tests.
Place markers cycling through 1,2,3 at successive powers of two in
an otherwise zero stream. Off a density-zero set of starts the
translated digits coincide with those of $\pm1/27$, by the same
boundary argument. Thus $M/N$ tends to $1/3$ on prefixes.

## Finite calibration

**Label** — `experiment`. From the root run
`python workflows/experiments/pi_opposite_shifts.py`. The script certifies 8192 digits of each
translate by integer intervals from Machin's identity. It does not
inspect π's individual digits in computing the two lower bounds.

| Start | Length | Maximum for plus | Maximum for minus | $E_2$ at least | $E_3$ at least |
|---:|---:|---:|---:|---:|---:|
| 0 | 128 | 17 | 17 | 3 | 0 |
| 0 | 512 | 60 | 60 | 30 | 0 |
| 0 | 2048 | 234 | 235 | 134 | 0 |
| 0 | 4096 | 453 | 457 | 299 | 0 |
| 4096 | 4096 | 452 | 428 | 310 | 9 |
| 0 | 8192 | 905 | 862 | 619 | 15 |

These bounds also follow by rounding (1) up to an integer, since
$\lceil(a-2)/3\rceil=\lfloor a/3\rfloor$ for integral $a$.
The four-digit test fails on the first 4096 starts but succeeds
on the next 4096. The maximum over all sliding intervals of length
1024 is 134, so the three-digit test succeeds on each such interval
in the checked range. The corresponding maximum at length 512 is 75,
which rules out a claim of success on every such interval.
