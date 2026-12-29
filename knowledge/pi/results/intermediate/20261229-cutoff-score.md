# A quadratic statistic on the two cutoff digits

**Label** — proof sketch with exact finite checks. Use the actual
two digits $A_n$ and the signed error $H(n)$ from the [cutoff note](20261229-cutoff-rotations.md).
On any finite interval $I$ put
$$
     S_j=|I|^{-1}\sum_{n\in I}\exp(2\pi i j A_n/100),\qquad
     P=2|S_1|^2+|S_2|^2 .
$$
If $\pi$ has only three recurrent pairs, then on **every sufficiently
long interval**
$$
                    P>0.566>9/16.                              \tag{1}
$$
This is one real quadratic polynomial of the empirical histogram.
Both moduli below $0.434$ on the same intervals of unbounded
length suffice for a fourth pair. The six actual calibration samples all have
$P<0.014$, using just the millionth bounds from the cutoff note.
For the square-marker comparison all six have $P>2.6$.

The lower bound allows adversarial dependence between the digit
choices and phase. A single nonconstant character cannot give any
such positive bound from the alphabet and signed phase alone, as
shown at the end. Nothing here proves that $P$ stays small on the
actual rationals.

## The projection bound

Use the same torus equidistribution as in the cutoff note. We tighten
its amplitude bound to $7<K<10.6$ below. We may reflect the digits
so that the loop is $a$ and the isolated digit $a+h$ with $h>0$.
Under reflection use $99-A_n$ and $-H(n)$. This preserves $P$
and allows the two endpoints of a shifted floor cell.
Subtract $11a$ from the readings on the circle, again preserving $P$.
At late indices the resulting observation is congruent to $T+j$,
where
$$
 T\in\{0,h,10h\},\qquad
 H(n)\in [a/9-j-1,\ a/9+w_T/99-j]+o(1),\qquad
 (w_0,w_h,w_{10h})=(10h,h,10h).
$$
Indeed the remaining fractional part is between $a/9$ and
$a/9+10h/99$, and after an isolated digit the first additional
place must be a loop digit, improving $10h$ to $h$.
Here and below endpoints of phase intervals have zero limiting
frequency. The sign of $H$ is fair and independent of its absolute
value under the limiting area law.

Write $G(y)=(\cos t,\sin t,\cos2t,\sin2t)$ for $t=2\pi y/100$.
For any row $x$ put
$H_x=x_1^2+x_2^2+2x_3^2+2x_4^2$. The mean score $x\cdot G(T+j)$
is at most $\sqrt{P H_x/2}$ by Cauchy. We give one integer row per
gap $h$, used for every possible $a$. The worst certified lower
bounds on $P$ for the nine gaps, rounded down, are
$$
 1.819,\ 0.931,\ 0.669,\ 0.597,\ 0.635,\ 0.566,\ 0.567,\ 0.690,\ 1.018 .
$$

For each sign separately allow any magnitude of the signal up to
$z$. A candidate enters as soon as its signed interval overlaps
$(0,z]$. Its entry level is $t/99$ with $t$ a nonnegative integer.
Allow it at every higher level too. The minimum score is then a
decreasing step function. At the true magnitude it bounds the
score from below in the mean, since the finite set of boundaries
can be discarded within vanishing neighborhoods. For a lower
bound replace the magnitude by
$$
                  10.6\cdot10^{-u}\cos(\pi v/2),
              \qquad 0\le u,v\le1
$$
with independent uniform variables, by folding the cosine into
one quadrant. For each downward jump at $t/99$ the function
$\mathrm{tail}(t)$ in the script overcounts the number of grid squares
meeting the corresponding upper tail. It uses upper bounds at
lower-left corners, with an upward rounded geometric progression
for $10^{-u}$. Thus the variable $S$ divided by $2R^2D$ bounds the
limiting inferior mean score from below. The strict rational checks
give (1).

For the upper cosine in the grid use the degree-16 Taylor upper
bound and $\pi$ rounded down. For score directions the degree-36
Taylor polynomial on $[0,\pi]$ and the scripted approximation to
$\pi$ give less than two units of error after scaling and truncation.
Only the final printed decimals use floating point.

Run `python workflows/experiments/pi_cutoff_score.py` with assertions enabled.
## Amplitude check

Here are the changes to the cutoff amplitude proof, keeping its
notation for the normalized recurrence. Replace $10^{11}$ in $S$
by $10^{12}$ and use $n=2048$. The amplitude check gives relative
squared errors at most $(0.24,0.24,0.04)/j^2$ for the three scaled
companion entries at every $j\ge1000$. Taking square roots bounds
the relative errors by $(0.121,0.121,0.021)/j^2$. The same row-sum
calculation with
$L(t)=0.121(19+1281t)+0.021\cdot21852t^2$
gives $\|E_j\|_\infty\le5/j^2$ using $|\alpha-\bar\alpha|>0.006$.
The forward and backward product errors are at most
$\exp(5.1/2047)-1<0.0025$.

With $U=\sqrt n b_n/\Lambda^n$ the two ratios between 21846 and
21847 give the dominant normalized coordinate of the $b$ solution
between $0.9996$ and $1.001$, and the other normalized coordinates
below $0.001$ in modulus, by the inverse row formula in the cutoff
proof. Here the normalization divides $W_n$ by $10^{12}\sqrt n b_n$.
Thus $B/U>0.996$. For the $I$ solution its entries in
$v_n/(\rho^n U)$ are in $(-1.01585,-1.01584)$,
$(0.00195,0.00196)$, $(0.00099,0.00100)$ respectively. The root
bracket gives $\Re\alpha<0.029302$ and
$0.0030335<\Im\alpha<0.003034$. The inverse row at $\alpha$ therefore
has output modulus below $5.26$, using
$$
 \frac{\Lambda\sqrt{(0.00196+0.029302\cdot1.01585)^2+
                           (0.003034\cdot1.01585)^2}+0.002}
      {0.006067(\Lambda-0.03)}<5.26 .
$$
Consequently $K=2|A|/B<2\cdot5.26/(0.997\cdot0.996)<10.6$.


## Why each single character can cancel

Fix $1\le q\le99$. There is an irrational three-pair replacement
$x$ and rational approximants
$$
   y'_n=y_n+\lfloor 10^{L_n}x\rfloor10^{-L_n}
                 -\lfloor10^{L_n}\pi\rfloor10^{-L_n},
       \qquad L_n=m_n+3n ,
$$
for which the corresponding $q$-character tends to zero in mean
on $[N,2N)$. These replacements preserve the whole signed error
at the cutoff up to $10^{-3n}$. No simultaneous grid constraint or
recurrence is claimed. Use digits $0,h$ after any fixed prefix,
placing isolated markers only in the blocks
$[m_n-1,m_n+1]$ for sufficiently large $n$. We can also prescribe
an arbitrary extra bit at $m_n+3$ whenever $m_{n+1}-m_n=6$.
These sites are isolated from all of the blocks. Use $0,h$ for their two choices. Their infinite sequence can
be chosen outside all countably many restrictions of eventually
periodic words, ensuring irrationality.

For every $q$ except $20,40,60,80$ there exists $1\le h\le9$ such
that the points indexed by $0,qh,10qh$ on the 100-circle surround
the origin, allowing a diameter. To check this, sort
$0,qh\bmod100,10qh\bmod100,100$ and require the largest consecutive
gap to be at most 50. Choose independently at each block among
the three options of no marker or a single marker in either of
the two cutoff positions with probabilities giving complex mean zero.
Conditioning on all later choices, the current observation is the
chosen integer $0,h,10h$ plus a common shift mod 100. Earlier
blocks have disappeared modulo 100. Hence these characters are
orthogonal, giving almost sure vanishing of the initial means by
Chebyshev on the squares and interpolation. The dyadic means follow.

It remains to handle $q=20,40$, since conjugation covers the
others. Take $h=8,9$ respectively. Without using the extra position
$m_n+1$, choosing no marker or a marker at $m_n$ gives, whatever
the later choices, two unit vectors with angle $144$ degrees.
Let $c=\cos(72^\circ)$. In any direction their smaller projection
is at most $c$. If $0.015<\{H(n)\}<0.79$, we can instead put a
marker at $m_n+1$ alone. The unknown later tail contributes
at most $0.01$ and the asymptotic error tends to zero. Hence this
third option increases the first option's reading by exactly one.
Writing $\zeta=\exp(2\pi i/5)$, the three choices are then a
rotation of $1,\zeta^3,\zeta$ or $1,\zeta^3,\zeta^2$. Their hull
contains the centered disk of radius $c$, so the minimum projection
is at most $-c$.

These good indices have uniform density strictly above one half
on long intervals. Indeed condition on amplitude $t=K10^{-u}>0.7$.
For the two signs the good fractional intervals overlap on
$(0.21,0.79)$ and miss only within distance $0.015$ of integers.
On $[0,t]$ the overlap has length at least $0.47t$, by considering
the last incomplete unit interval. The missed set has length at
most $0.03(t+1.015)<0.074t$. Under the density
$2/(\pi\sqrt{t^2-z^2})$ of the absolute value, the overlap thus
has mass at least $0.94/\pi$ and the missed set has mass at most
$2\arccos(0.926)/\pi$, strictly smaller. Use torus equidistribution.

Choose the blocks backwards from any finite horizon with arbitrary
fixed future, each time minimizing the projection along the
accumulated sum. Its norm changes by at most $1$ in absolute value
and, for norm $R>0$, increases by at most the chosen projection
plus $1/(2R)$ by concavity. Thus the partial sums stay uniformly
bounded. Indeed on every sufficiently long fixed-length group the
projection sum is bounded above by a negative constant times the
length, so the norm decreases if it stays above a sufficiently high
threshold throughout. Otherwise it ends at most that threshold plus
the group length. Pass to a diagonal limit as the horizon grows.
Each reading depends on only finitely many choices by the specified
rounding, and interval sums are differences of two bounded partial
sums. This even gives bounded sums on every interval in these cases.
