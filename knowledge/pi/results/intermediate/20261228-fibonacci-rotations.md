# A nonlinear coding of two circle rotations excluded for π

**Label** — `proof sketch`, using the same [curve-period Subspace
Theorem](20261228-prescribed-rotation.md#the-arithmetic-step)
as the prescribed-slope argument. Here the unequal scales let
us exclude a family with a stronger nonrepetition property.
The argument uses four shifts of the original digits. The comparison
words below can have exactly three recurrent decimal pairs, quadratic
factor complexity and no repeated length-$L$ blocks starting in the
first $CL$ places for any fixed $C$ and large $L$. It excludes a
family of such words, leaving the general fourth-pair question open.

Let $\alpha=(\sqrt5-1)/2$. For the Fibonacci numbers $F_0=0,F_1=1$
use the scales
$$
        N=F_{4j},\qquad R=F_j,\qquad B=N/R.
$$
Assume that for infinitely many such scales there are integers $v$
and reals $\theta$ satisfying
$$
       \beta=\frac vB+\frac{\theta}{BN},\qquad
       (v,B)=1,\qquad 2\le\theta\le3.                          \tag{1}
$$
This forces rational independence of $1,\alpha,\beta$. Multiply a
putative integral relation by $N$ and compare the nonzero term
$\theta/B$ from the second rotation with the $O(1/N)$ error from
the first one. Even the stronger
nonrepetition requirement below leaves uncountably many choices.

Let $f,g$ be arbitrary fixed finite-valued step functions on the
circle with finitely many endpoints. At $n=0,1,\ldots$ output a
fixed length-$d$ digit block
$$
     \Phi\big(f(n\alpha+u),g(n\beta+w)\big),
$$
with any table $\Phi$ and any phases $u,w$. This cannot be a tail
of the base-$b$ digits of $\pi$ for any fixed $b\ge2$, even with
finitely many exceptions. In fact for each fixed $C>0$ the minimum
number of errors when matching $4dN$ consecutive digits starting
anywhere before $CN$ tends to infinity along (1). The phases, the
table and the alignment may vary with the scale.

For a single-digit decimal example, take the product of the
indicators of $[0,1/4)$ and $[0,1/2)$ on the two circles. Adjacent
ones are impossible since $\|\alpha\|>1/4$. For $1,\alpha,\beta$
linearly independent over $\mathbb Q$, Kronecker equidistribution
gives density $1/8$ of ones, hence exactly the recurrent pairs
$00,01,10$. Recurrent length-$l$ complexity is $\Theta(l^2)$.
The upper bound follows from the $O(l)$ partition endpoints on
each axis. For the lower bound restrict the two initial phases to
a square $(0,\rho)^2$ with $0<\rho<1/16$. A positive fraction of
the $l$ coordinates cut the square vertically, since one endpoint
of the translated first interval lies inside the first phase range
while the translated second interval covers the second phase range.
This condition contains an open box in the translation variables.
Likewise a positive fraction cut horizontally. All cuts in each
direction are distinct by irrationality. The corresponding bits
distinguish every resulting rectangle, each visited infinitely often.

For a second decimal example use the two half-circle bits $s,t$
given by membership in $[0,1/2)$. In each length-16 block, numbered
from zero, put ones at $0,2$, put $s,t,st$ at $5,8,11$ respectively,
and put zeros elsewhere. The only recurrent pairs are $00,01,10$.
The table is nonlinear even as a numerical block value, by the
nonzero mixed difference at position 11. For $1,\alpha,\beta$
linearly independent over $\mathbb Q$ the two phase coordinates
are jointly dense. The phase square for length $l$ bit-pair words
is cut by $2l$ distinct endpoints per axis. The $2l$ intervals on
each axis have different bit words. Indeed the endpoints come in
antipodal pairs, so on the shorter arc between distinct cells some
bit flips and none flips twice. All cells recur by density, giving
$4l^2$ recurrent words before the length-16 coding. Injectivity
and the bounded number of possible offsets give $\Theta(l^2)$
after coding. The last section ensures one can also avoid early
repeats. Neither a linear factor bound nor a proportional repetition
of an early block explains the exclusion.

## Why the four shifts work

We use
$$
        N\asymp R^4,\qquad
        N\alpha=F_{4j-1}+O(1/N),\qquad
        B\alpha\equiv 1/R+O(1/(NR))\pmod1.                      \tag{2}
$$
Indeed $F_n\alpha-F_{n-1}=(-1)^{n-1}\alpha^n$. The Fibonacci
matrix $\bigl(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\bigr)$
to power $j$ is scalar $F_{j-1}$ modulo $F_j$. Its determinant
implies $F_{j-1}^4\equiv1\bmod F_j$. Thus $F_j\mid F_{4j}$ and
$F_{4j-1}\equiv1\bmod F_j$, as needed. Also $\|r\alpha\|\gg1/r$
for all positive integers $r$, by the quadratic norm.

Write $a_n=f(n\alpha+u)$ and $c_n=g(n\beta+w)$. On any interval
of $O(N)$ consecutive indices, uniformly in its start, the following
hold outside $O(1)$ indices.
$$
     a_{n+N}=a_n,\quad a_{n+B+N}=a_{n+B},\qquad
     c_{n+B}=c_n,\quad c_{n+B+N}=c_{n+N}.                        \tag{3}
$$
The first two use the $O(1/N)$ displacement and the spacing
$\gg1/N$ for $\alpha$. For the last two the displacement is
$\theta/N$. Any arc of length $O(1/B)$ in the second coordinate
can be visited in only $O(1)$ residue classes of indices modulo $B$.
Indeed after absorbing the starting index into the phase, the values
differ by $O(1/B)$ from the rational grid given by $v/B$.
Inside each class there are $O(R)$ successive indices with step
$\theta/N$ on the circle, so any arc of length $O(1/N)$ receives
only $O(1)$ visits.

Off the errors in (3), a coordinate of the four blocks carries
the mixed difference of its table at
$(a_n,a_{n+B})$ and $(c_n,c_{n+N})$. This vanishes unless both
pairs differ. The second difference requires proximity $O(1/B)$
to an endpoint because $N\beta\equiv\theta/B\bmod1$, hence
restricts $n$ to $O(1)$ residue classes modulo $B$. In each such
class the first coordinate takes $O(R)$ steps of
$1/R+O(1/(NR))$ by (2). The first difference requires proximity
$O(1/R)$ to an endpoint, again leaving only $O(1)$ visits. Thus
for the output digits $y_i$,
$$
      y_i-y_{i+dN}-y_{i+dB}+y_{i+d(N+B)}=0                     \tag{4}
$$
apart from $O(1)$ exceptions on any interval of $dN$ starts.

Suppose the asserted mismatch bound fails along a subsequence.
All four inputs of (4) fit within $4dN$ places for the first
$dN$ starts. Boundedly many further errors leave a run of length
$L\gg N$ where (4) holds for the actual digits of $\pi$, at a
start $i=O(N)$. Summing these digits with weights $b^{-t-1}$
for $0\le t<L$ gives
$$
     \big\|b^i(b^{dN}-1)(b^{dB}-1)\pi\big\|\le4 b^{-L}.
$$
The multiplier is nonzero and expands into four signed powers of $b$
with exponents $O(L)$. The gaps $dB,d(N-B),dB$ tend to infinity.
Apply the [five-variable argument](20261228-prescribed-rotation.md#the-arithmetic-step)
with shifts $dB,dN$. This is the only arithmetic step concerning $\pi$.

## Slopes with no early repeats

Here are details showing that the four-shift test need not reduce
to equality of two blocks. We construct slopes satisfying (1) with
$1,\alpha,\beta$ rationally independent, such that in the decimal
length-16 example, for every fixed $C$ all sufficiently long length-$l$
words starting in $[0,Cl]$ are pairwise distinct, uniformly in the
phases. In fact we rule out equal windows of length $l$ at any two
positions a distance at most $Cl$ apart.

Let
$$
     \mathcal H=\{h\ge3:h\|h\alpha\|\le\log h\}.
$$
There are $O(\log X)$ such integers in $[X,2X)$, by the spacing
of the $\alpha$ rotation. We choose an increasing sequence of scales
$N$ in (1). For a sufficiently large fixed $r_0$ require
$$
 \begin{split}
 \|r\beta\|&\ge r^{-8} &&(r\ge r_0),\\
 \|h\beta\|&\ge h^{-1/10} &&(h\in\mathcal H,\ h\ge r_0),
 \end{split}                                                     \tag{5}
$$
except that the second line is waived at $h=mN$, $1\le m\le\log N$,
for each selected scale. The waivers will be treated separately.

To see sufficiency, any $l$ successive orbit points for $\alpha$
have largest gap $O(1/l)$, and for $\beta$ the bound is $O(l^{-1/8})$.
Indeed Dirichlet approximation, reduced to lowest terms, gives
$a/q$ with $q\le l$ and $\|q\xi\|\le1/l$, $|q\xi-a|\le1/l$.
The lower bounds for the two slopes give $q\gg l$ or $q\gg l^{1/8}$
respectively. The first $q$ points are within $1/l$ of a translated
grid. Equal length-$l$ bit words at shift $h$ require
$\|h\xi\|$ no larger than the largest gap, since the disagreement
set contains an interval of that length. For $h\le Cl$, bounded $h$
is impossible as $l\to\infty$ and all large remaining $h$ lie in
$\mathcal H$. The bound for $\beta$ contradicts (5) except at a
waiver. There $\|h\beta\|=m\theta/B\ge2/B$ for large scales, whereas
the first $B$ points have largest gap at most $1/B+6/N$ by (1).
Since $l\ge N/C>B$ eventually, these shifts fail too.
In the decimal code the pattern $101$ occurs exactly at block
boundaries. Equality of long coded words therefore requires a
multiple-of-16 shift and agreement on the intervening full blocks,
so the bit-pair conclusion applies.

### Existence with all constraints

Initially (5) without waivers holds on a closed set of positive
Lebesgue measure, by summability of the two discarded tails.
Suppose a closed interval $J$ has positive measure remaining under
the current constraints, after finitely many selected scales. For
a new large $N$ put equal masses on the intervals
$$
     [v/B+2/(BN),v/B+3/(BN)] \qquad(1\le v<B,\ (v,B)=1),
$$
uniform inside each. Denote the resulting probability by $\mu_N$.
On a union of $s$ intervals its discrepancy from Lebesgue measure
is $O(s\,\tau(B)/\varphi(B))=s B^{-1+o(1)}$ in upper bound,
by inclusion-exclusion and the elementary divisor bound
($\tau$ counts divisors and $\varphi$ is Euler's totient).
Consequently all exclusions in (5) through $N^{1/4}$, as well as
$J$, have total discrepancy $O(N^{1/2}B^{-1+o(1)})=o(1)$
even for their Boolean combination, by counting endpoints.

We check that the remaining exclusions cost $o(1)$ under $\mu_N$
after adding the new waivers. For any $r$ and $0<z<1/2$, conditioning
on $v$ gives
$$
          \mu_N(\|r\beta\|<z)\ll z(1+BN/r).                     \tag{6}
$$
This follows by counting the periods crossed as $\theta$ runs from
2 to 3. Summing with $z=r^{-8}$ over $r>N^{1/4}$ gives $o(1)$.
For $h\in\mathcal H$ above $N^{33/20}$, sum (6) dyadically with
$z=h^{-1/10}$. The first dyadic cost is
$O(\log N\cdot N^{-33/200}(1+N^{1/10}))=o(1)$ and the rest decay
geometrically.

For $N^{1/4}<h\le N^{33/20}$ put $d=B/\gcd(h,B)$. If
$d\ge N^{1/40}$, the full grid $hv/B$ over all $v\bmod B$ gives
$$
  \mu_N(\|h\beta\|<h^{-1/10})
       \ll \frac B{\varphi(B)}
       \left(h^{-1/10}+\frac{h}{BN}+\frac1d\right)
       \le N^{-1/40+o(1)}.
$$
Only $O(\log^2 N)$ members of $\mathcal H$ are in this range.

Finally suppose $d<N^{1/40}$ and $h\in\mathcal H$ in that range.
Write $dh=k B$, so $(k,d)=1$ and $h\ge B/d$. By (2),
$$
  \|k/R\|
     \ll \frac{d\log h}{h}+\frac{k}{NR}
     \ll N^{-7/10}\log N+N^{-13/40}=o(1/R).
$$
Thus $R\mid k$ and $dh=mN$ with $(m,d)=1$. If $d>1$, then
$d\mid N$ and $(F_{4j-1},N)=1$, so
$$
      \|h\alpha\|\ge 1/d-O(h/N^2)>\log h/h,
$$
a contradiction. Hence $h=mN$. Since $\|N\alpha\|\asymp1/N$
and $m\ll N^{13/20}$, we have
$h\|h\alpha\|\gg m^2$. Therefore $m\le\log N$ for large $N$,
exactly the newly waived case.

This proves positive mass remains in $J$ for every sufficiently
large new scale. The measures $\mu_N$ are absolutely continuous.
We can therefore select a closed subinterval of one of their
support intervals inside $J$ still having positive remaining
Lebesgue measure. Iterating with disjoint binary choices yields
uncountably many slopes. At each step omit the next point of
$\mathbb Q+\mathbb Q\alpha$. The nested intervals shrink to a point
satisfying (1), and the closed inequalities for all nonwaived
indices persist in the limit.
