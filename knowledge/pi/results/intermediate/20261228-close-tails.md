# Two close original tails and a sharp expansion bound

**Label** — `proof sketch`. Suppose at most two decimal digits recur
in an irrational $x$. Write $X_i=\{10^i x\}$ and $\Delta=X_i-X_j$.
For all sufficiently late starts $i,j$, simultaneously for all
integers $L\ge1$,
$$
  |\Delta|\le2/375
     \quad\Longrightarrow\quad
  \|(10^L+53)\Delta\|_{\mathbb R/\mathbb Z}\ \ge\ 27|\Delta|.
                                                                \tag{1}
$$
Neither the expansion factor nor the radius can be increased.
In particular a single strict violation arbitrarily late forces three
recurrent digits, hence at least four recurrent pairs. The graph of
recurrent pairs is strongly connected, and with three vertices and
three edges it would be a cycle, giving eventual periodicity.

## Proof

Write $h$ for the gap of the two digits. Then $\Delta=hY$ with
$Y$ having signed digits in $\{-1,0,1\}$. Let $U$ be the remaining
signed tail after $L$ places. For $Y\ne0$, its first nonzero digit
at position $s$ counted from one gives
$$
          8/9\le 10^s|Y|\le10/9 .
$$
Let $a$ be a nearest integer to $hU+53\Delta$. We show that
$|hU-a|/|\Delta|$ is either at most 25 or at least 80.
This implies (1) by the reverse triangle inequality.

* For $a=0$, a nonzero ratio lies between $0.8$ and $1.25$ times
  an integer power of ten, so is at most $12.5$ or at least $80$.
* For $h=9$ and $|a|=1$, the signed digits of $U-a/9$ are all of
  one sign, with magnitudes $0,1,2$. Unless zero its rescaled
  magnitude at the first nonzero place lies in $[1,20/9]$.
  The corresponding ratio is between $0.9$ and $2.5$ times a
  power of ten, as required.
* For $|a|\ge2$ the numerator is at least one, so suppose
  $|a|=1$ and $h\le8$. Then $|hU-a|\ge1-h/9$. This suffices
  for $h\le5$ since $80(2/375)<4/9$. For $6\le h\le8$, a first
  difference at $s\le3$ would imply $|\Delta|\ge8h/9000\ge2/375$.
  Equality with the rational endpoint is impossible for distinct
  starts of an irrational. Hence $s\ge4$ and
  $|\Delta|\le 8/9000<1/720$, which suffices.

For sharpness take independent signed targets for $Y,U$ and let
$L$ tend to infinity. Any prescribed finite prefixes may be placed
in a single signed word at offsets zero and $L$. Its positive and
negative supports encode two ordinary rows on digits $0,h$ after
multiplication by $h$. A single irrational containing all finite
words on these two digits arbitrarily late realizes arbitrarily
accurate approximations to both rows at the required starts.

* With $h=1$, $Y=1/900$ and $U=-8/90$ we have $U/Y=-80$,
  yielding equality in the limit. The signed expansions use a
  run of ones after two zeros, and a negative one followed by
  positive ones, respectively.
* With $h=6$, $Y=8/9000$ and $U=1/9$, the limiting magnitude of
  $\Delta$ is $2/375$ while the projected distance is $19/375$,
  below $54/375$. The first tail begins with two zeros, then
  a one and an infinite run of negative ones. The second uses
  all ones. Thus every larger radius fails.

## Collisions for π

For $N=2^k$, let $Q=3^A\to\infty$ with $Q=o(N)$. We can choose
$L\asymp Q$ with $10^L\equiv Q-53\pmod{3Q}$. Indeed the residue is
one modulo nine for $A\ge2$ and ten generates this subgroup, of
order $Q/3$ by lifting the exponent. Then $P=10^L+53$ has
$v_3(P)=A$. The [mixed modulus argument](20261228-mixed-modulus.md)
applies unchanged since $\log(P/Q)=O(Q)=o(N)$. In its notation one
gets $w\sim\log Q/\log D$ original starts in $[N,8N)$ using the
published irrationality measure, with $D=\lfloor\log\log Q\rfloor$.
Group them according to both the bin of $\{P X_i\}$ among
$G=\lfloor w/\log w\rfloor$ bins and the bin of $X_i$ among 188
bins. This still yields at least $w-188G\sim w$ independent rows
with the same small-combination exclusion. Indeed the paths in each
joint bin have maximum degree two and the spacing argument preceding
the grouping is unchanged.

Since $1/188<2/375$, one such joint bin of original diameter
$\ge1/(27G)$ at arbitrarily large levels would suffice to force
three recurrent digits. Under a two-digit restriction every such
bin has smaller diameter. This missing lower bound is not supplied
by independence of the rows. Alternatively, among any nine late
starts of a two-digit tail with images in a common arc of width
$\delta$, two share three initial digits and hence have original
distance at most $\delta/27$ by (1).

## A two-start experiment

**Label** — `experiment`. Set $i=N$, take $A=3+\lfloor(k-13)/2\rfloor$
and choose the least positive $L$ in the congruence above. For
$k=13,\ldots,21$ the first offsets $0<j-i<N$ violating (1) on the
tracked fractional digits of $\pi$ are
$$
      2047,\ 177,\ 2475,\ 52,\ 819,\ 300,\ 314,\ 84,\ 34.
$$
At $k=11,12$ we get $L=1$ and there cannot be a violation for any
input, since $63(2/375)<1/2$. For $k=21$, $L=453$ and
$|\Delta|\approx0.00105532$, while the projected distance is
about $0.00782290$, below $27|\Delta|\approx0.02849363$.
The [script](../../../../workflows/experiments/pi_close_tails.py)
uses 24-place enclosures for the differences at offsets zero and $L$.
Its last two columns have scale $10^{24}$ and absolute errors below
1 and 54 in those units.

**Label** — `conjecture`, calibrated after this run. For $\pi$ with
these parameters, the first offset is at most $k^3$ for all $k\ge13$.
Every irrational decimal on digits 0 and 1 fails at all these levels.
Even the existence of *any* successful offset in the panel at
arbitrarily large levels remains open.

## Calibration for a uniform input

For uniform random $x$, the first offset is almost surely
$O(\log k)$ for all sufficiently large $k$. Indeed $L\to\infty$ by
$3^A\mid P$. At each start use only the two four-digit blocks
at offsets zero and $L$. Condition on the two blocks at $i=N$.
Among the next $R$ starts one can greedily choose $\gg R$ whose
pairs of blocks are mutually disjoint and avoid the anchor blocks.
Each chosen start excludes only a bounded number more, by avoiding
differences within three of $0,L,-L$.

At each candidate, prescribe its unshifted four-digit lower endpoint
to differ from that of the anchor by $0.003$ in whichever direction
stays in range. Prescribe its shifted endpoint to make the lower
endpoint computation of $53\Delta+X_{i+L}-X_{j+L}$ integral.
This is possible since all endpoints use the same mesh. It leaves
$0.0029<|\Delta|<0.0031$ and projected distance below $0.0054$.
Each prescription has probability $10^{-8}$ independently given the
two anchor blocks. The probability of no success is at most
$\exp(-cR)$ for an absolute $c>0$ and large $R$. Take $R$ a sufficiently
large multiple of $\log k$ and sum over levels. This argument gives
no numerical threshold at the tested levels.
