# One ternary residue forces both signed escapes

**Label** — `proof sketch`. Write $x_i=\{10^ix\}$ for irrational $x$,
$g_i=x_{i+1}-x_i$ as a real number and
$$
 D(u)=\min_{1\le h\le9}\operatorname{dist}
   (u,(-\infty,9/110]\cup[.09h,h/11]).
$$
Here is a single open target for a **difference** of tails:
$$
               \|(10^n-10^m)x-29/81\|<4\cdot10^{-13}.        \tag{1}
$$
In the union of the ten starts at $n$ and the ten at $m$,
**each** sign has one start passing **all nine** tests
$D(\pm g_i)>1/800$. At least **four different digits** occur
in the two ten-digit blocks together. This is stronger than
[four recurrent pairs](20261227-adjacent-width.md) if both starts
tend to infinity. The digit bound is sharp even for repeated
successes. Insert increasingly long powers of the blocks 510550212
and 152525521, separated by increasingly long zero runs. The two
periodic tails differ by $29/81$, and only 0,1,2,5 occur.

## A short finite certificate

Let $Tz=\{10z\}$ and let $A$ be the closed union of intervals
in $[0,1]$ formed, for $0\le d\le9$, by intersecting
$[d/10,(d+1)/10]$ with $D(9z-d)\le1/800$. This allows both
endpoints on each digit branch. A positive failure puts the
corresponding tail in $A$. Take $P_0=[0,1]$. At step $0\le j<10$
intersect $P_j$ with $A$ and with the closed circle neighborhood
of $A-29\cdot10^j/81$ of radius $4\cdot10^{j-13}$. Apply $T$
to this intersection to form $P_{j+1}$, retaining closed pieces.
If both blocks failed the positive test throughout, $P_j$ would
contain $x_{m+j}$ at each step. For negative failures reflect both
tails and exchange them, which preserves the target.

For reproducibility use grid denominator $w=9\cdot800\cdot11\cdot81$.
All initial endpoints and translations are exact. Round the radii
**up** to multiples of $1/w$. The numbers of merged intervals are
$$
            7,\ 12,\ 11,\ 13,\ 17,\ 13,\ 8,\ 8,\ 6,\ 0.
$$
For the digit assertion translate the putative three-digit menu
to start at zero. For each of the 36 menus $B$ put
$R_0=\{29,-52\}$ and iterate
$$
 R_{j+1}=\{10r-81(a-b): r\in R_j,\ a,b\in B\}\cap(-81,81).
$$
Indeed $81(x_{n+j}-x_{m+j})$ differs from its putative integer
state by less than $81\cdot4\cdot10^{j-13}<1$ through $j=10$.
The state cannot equal $\pm81$ since its residue modulo 81 is a
unit. Only $\{0,3,8\}$ and $\{0,5,8\}$ survive nine steps and
none survives ten. Both checks are exact integer loops in
`workflows/experiments/pi_signed_difference.py`.

## From a single return or a single pair of labels

Use the [repeated residues](20261227-repeated-residues.md) notation
$N=2^k$, $H=\lfloor\sqrt k\rfloor$, $q$ the largest power of three
through $2k$, $H/2<t\le H$, $D_t=3^{2+v_3(t)}$ and
$M_t=(10^t-1)/D_t$. Put $J=\lceil k^{2/5}\rceil$.
One return
$$
         |M_t q10^n x-p|<10^{-J},\qquad 3\nmid p,
                  \qquad N\le n<2N+k                         \tag{2}
$$
suffices at every sufficiently large level. In the two windows of
$J$ starts at $n,n+t$, each sign has $\gg J$ simultaneous escapes
at $1/800$ and the fourth most frequent digit occurs $\gg J$ times.
The same holds for two labels in one class at radius **one** if
their difference divided by $M_tq$ has reduced denominator tending
to infinity. Use their two starts as the window origins.

Indeed in (2) the difference of the two tails is within
$10^{-J}D_t/q$ modulo one of $p/Q$, $Q=q/D_t\gg\sqrt k$.
For the second test the corresponding error is at most $2/(M_tq)$.
In both cases we have a reduced unit fraction $c/Q$ with
$Q\to\infty$ a power of three at most $2k$ and error $O(10^{-J})$.
For $0\le j<J/2$ the error after shifting by $j$ is negligible.

Here are the changes to the elementary completion argument in
the repeated-residues note. Choose $z$ a power of three
$\asymp k^{1/3}$, $L=\lfloor J/8\rfloor$, $A=\lfloor J/(4z)\rfloor$
and $j=u+v+rz$ with independent uniform $u,v<L$, $r<A$, starting
at zero. For a fixed nonzero Fourier frequency let $Q'$ be the
reduced denominator after multiplication, so $Q'\to\infty$.
If $Q'\le k^{2/3}$, completion in $u,v$ gives
$\sqrt{Q'}/L\ll k^{-1/15}$. Otherwise square and apply Cauchy
in $u,v$. For $r,r'$ the reduced correlation denominator
is at most $Q'/z\ll k^{2/3}$. Its being at most nine requires
$Q'\mid81z(r-r')$, costing a proportion at most
$1/A+81z/Q'\ll k^{-1/15}$. Completion handles the others.
Thus the sampled difference tends to uniform measure on the circle
by the Fourier criterion. Each offset has mass at most $1/L$.
Using the middle half of (1) gives $\gg J$ distinct good offsets.
Each individual start in either window is charged at most 20 times.
For digits apply the count to the complement of any three-digit menu.

## Entropy and controls

Infinitely many successes imply that the limiting decimal tails
have full circle difference set. The same proof fills every fixed
open interval. In particular for the number $p_l$ of recurrent
length-$l$ words,
$$
                      p_l(p_l-1)+1\ge 10^l.
$$
Indeed the decimal difference alphabet on $l$-digit blocks has
size at most the left side. For $r$ consecutive blocks this gives
at most twice its $r$-th power many length-$rl$ difference cells
including the final borrow. All sufficiently late input blocks of
length $l$ recur. Every cell interior must be reached, so let
$r\to\infty$. The recurrent word entropy in decimal units is at
least $1/2$. For the sharp asymptotic factor and the finite pair
enumeration see [the rigidity result](20261227-difference-rigidity.md)
and [the pair bound](20261227-fifteen-pairs.md).

Both four digits and entropy $1/2$ are separately sharp for (2).
For all large $k$ choose $t$ equal to $H$ or $H-1$ with $3\nmid t$.
Put blocks of length $2J<t$ at $N,N+t$ and fill unused positions
with zeros. Choose the later block minus the earlier to approximate
$9/q$ modulo one within $2\cdot10^{-2J}$. This gives (2) since
$M_t q=(10^t-1)q/9$ and $q/9$ is divisible by three.

* With alphabet $0,1,3,5$ all integer differences from $-5$ to 5
  are available. These suffice by rounding to the nearest decimal
  digit at each step and keeping the residual in $[-1/2,1/2]$.
* For sharp entropy allow free digits at alternate positions in
  one block and at the complementary positions in the other, with
  zeros elsewhere. The signed difference digits are alternately
  $0,\ldots,9$ and $-9,\ldots,0$. Adding a fixed 9 on the negative
  positions gives the ordinary decimal alphabet, hence all residues
  on the mesh of length $2J$. The gaps between blocks grow, so
  $p_l\le2\cdot10^{\lceil l/2\rceil}$.

Both decimals are irrational by the long zero gaps and infinitely
many nonzero digits. Thus a single such label need not give V1.

## The π test

**Label** — `experiment`. Count ordered pairs $(m,n)$ in
$[2^k,2^{k+1})^2$ satisfying (1) for $x=\pi$. Running
`python workflows/experiments/pi_signed_difference.py workflows/experiments/data/pi_digits_4700000.txt`
with NumPy from the repository root gives one pair at $k=20$,
$(1444279,1061858)$, and two at $k=21$, $(3154316,4140488)$
and $(2348908,3587510)$. Sixteen digits per tail give identical
certain and possible counts.

**Label** — `conjecture`. Calibrated to the sample, the count is at least $10^{-13}4^k$
for every $k\ge20$. This would give positive lower densities for
both simultaneous signed escapes and at least four distinct digits
with positive upper density, by the same charging argument. Even
the existence of one pair at infinitely many levels is open here.
Every decimal on $0,1,2,3$ fails (1) since all its tails lie in
$[0,1/3]$, even one containing every word on that alphabet. Such
an input already passes both signed tests by arbitrarily long
blocks $0\,1^r$ and $1\,0^r$, whose widths approach $\pm.1$.
The difference test is sufficient and strictly stronger.
