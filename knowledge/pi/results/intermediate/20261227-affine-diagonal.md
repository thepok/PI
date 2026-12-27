# Linear count and a limit on the rational diagonals

**Label** — `proof sketch`, assuming only irrationality exponent two,
available for $\pi$ from the one-term estimate in the
[five-adic sieve](20261227-five-adic-sieve.md).

In this variant of the [prime dilation test](20261227-prime-mask.md) take the full decimal modulus,
the single alphabet $\{0,1\}$, **all** integer dilations up to $T$,
and all multipliers up to $T$. The upper bound has the same linear
order as the family forced by a two-letter tail. The part from
primitive triples has strictly smaller order. The entire linear term
comes from exact rational affine images in the decimal Cantor set.
The proof uses the incidence of several primitive lifts in the same
short decimal interval.

## Test and conclusion

For $T\ge2$ let $n=\lceil5\log_{10}T\rceil$, $M=10^n$,
$$
 K=\left\{\sum_{j\ge1}e_j10^{-j}:e_j\in\{0,1\}\right\},\qquad
 A_n=\left\{\sum_{j=0}^{n-1}e_j10^j:e_j\in\{0,1\}\right\}.
$$
Count triples $(u,v,Q)$ with $1\le u,v\le T$, $Q\in A_n$ and
$$
          \lfloor Mu x\rfloor\equiv vQ+c\pmod M,
                            \qquad 0\le c<v .                      \tag{1}
$$
Call the count $N_x(T)$. The carry is an arbitrary integer in the
indicated range. Equivalently count $(u,v,w)$, with $w$ integral,
for which
$$
               y=(u x-w)/v\in [Q/M,(Q+1)/M)
               \quad\text{for some }Q\in A_n .                     \tag{2}
$$
Indeed $v<M$ so the lift and carry in (1) are unique given $u,v,Q$,
and $Q$ is unique given $u,v,w$. In particular $y$ is within $T^{-5}$
of $K$.

If $x$ has irrationality exponent two, then
$$
 \boxed{\displaystyle
 \lim_{T\to\infty}\frac{N_x(T)}{T}=
 \sum_{\substack{u,v\ge1,\ w\in\mathbb Z,\ \gcd(u,v,w)=1\\
                    (ux-w)/v\in K}}
                \frac{1}{\max(u,v)} <\infty .}                     \tag{3}
$$
The number of primitive triples counted at $T$ is $O_x(T^{0.995})$.
In particular $N_\pi(T)=O(T)$ under the cited input.
The linear order is sharp even under that hypothesis. For instance
take $x=3+z$ with $z\in K$ of irrationality exponent two, so all
$(u,v,w)=(j,j,3j)$ count. Such $z$ can be obtained by subtracting
the integer part and the baseline $1/9$ from the
[11/12 block control](20261227-shifted-blocks.md#a-three-pair-control-for-the-full-repeated-coefficient-estimate),
which preserves the irrationality exponent.

## Primitive incidence estimate

Put $d=\log_{10}2$. For any $H\ge2$ consider primitive triples
$1\le u,v\le H$ with $\operatorname{dist}(y,K)\le H^{-5}$.
We prove the bound
$$
 O_{x,\epsilon}(H^{\alpha+\epsilon}),\qquad
 \alpha=3d+\frac{d(1-d)}{2+d}=0.99453205\ldots .                 \tag{4}
$$
The elementary estimate using only pair separation has exponent
$4d>1$. The gain in (4) makes the series in (3) summable.

Primitive triples with the same $y$ are identical by irrationality.
For different triples with $uv'-u'v\ne0$ the difference of the
$y$ values is at least
$$
 \frac{\|(uv'-u'v)x\|}{vv'}\gg_{x,\eta} H^{-4-2\eta}
$$
for every $\eta>0$. When the determinant vanishes the separation is
at least $H^{-2}$. Here and below use
$\|j x\|\gg_{x,\eta}|j|^{-1-\eta}$ for $j\ne0$.

Use the following local covering fact. A set of points of mutual
spacing at least $s$ lying within $s/10$ of $K$ in an interval of
length $L$ has size $O(1+(L/s)^d)$. For $s<L\le1$, start at the
decimal level whose interval length is in $[L,10L)$, then subdivide
to lengths between $s/100$ and $s/10$. There are boundedly many
initial intervals and two children per level. The other size
ranges follow immediately. In particular $K$ meets $O(\rho^{-d})$
grid cells of length $\rho$ for $0<\rho<1$.

Work within a dyadic class $D\le v<2D$, $D\le H$. Partition the
$y$ axis into cells of length $\rho=1/(10H^3)$. There are
$O(H^{3d})$ occupied cells, including the $H^{-5}$ thickening.
Cells with at most $J=H^{d(1-d)/(2+d)}$ points therefore contribute
$O(JH^{3d})$.

**A rich cell lies in a plane.** For three triples in one cell with
left endpoint $z$, replace the third column of their integer matrix
by $u x-vz-w$ up to sign. This has modulus at most $H\rho$ in each row,
so the determinant has modulus at most $6H^3\rho<1$. Thus it is zero.
Two distinct primitive triples in the cell are linearly independent,
and $uv'-u'v\ne0$ by the separation in the zero determinant case.
All triples in a rich cell lie on one plane
$$
                   a w=\ell u+b v,\qquad
        a>0,\qquad \gcd(a,\ell,b)=1 .
$$
Each two-row cross product is an integer multiple of the primitive
normal, so $a\mid uv'-u'v$. Write $e=ax-\ell$. On this plane
$$
              y=-b/a+(u/v)e/a .
$$
The spacing of distinct points is at least $s=|e|/(4D^2)$
and the entire range has length at most $2H|e|/(Da)$.

For clarity, $a\le 4HD$ by the cross product, so
$s\gg_{x,\eta} H^{-4-2\eta}$ and the $H^{-5}$ thickening is
smaller than $s/10$ for large $H$ and small fixed $\eta$.
Apply the local covering estimate in both the cell and the
entire range. Its occupancy above $J$ requires
$$
           a\ll HD J^{-1/d},\qquad
           |e|\ll \rho D^2 J^{-1/d}.                              \tag{5}
$$
In particular $\ell$ is uniquely determined by $a$.

**How many planes can occur.** If $U,V$ are the respective right
sides of (5), the number of positive $a\le U$ with $\|a x\|\le V$
is $O_{x,\eta}(VU^{1+\eta})$. Include zero when spacing the
multiples on the circle to remove the additive constant. This gives
$$
             O_{x,\eta}(H^{1+2\eta}J^{-2/d})
$$
choices of $(a,\ell)$ since $D\le H$.
For any of these, $-b/a$ is within
$H^{-5}+H|e|/(Da)\ll 1/a$ of $K$. There are $O(a^d)$ such $b$
by covering $K$ at scale $1/a$. Finally **over all cells combined**
one plane contributes $O((HD/a)^d)$ points by the spacing and
range estimate above. The additive constant is absorbed since
$a\le4HD$. The bound for all rich cells in the dyadic class is
therefore
$$
            O_{x,\eta}(H^{1+2d+2\eta}J^{-2/d}) .
$$
Together with the light cells and the $O(\log H)$ choices of $D$,
this proves (4), taking $\eta$ sufficiently small.

## Passing to the limit

In particular, at every $T$ the contribution from primitive
heights above any $Y\ge2$ is $O_x(T Y^{-0.005})$, by the same
dyadic estimate used below. Thus a positive linear fraction
cannot be carried by a family of approximations escaping to
infinite height.

Each primitive triple of height $L=\max(u,v)$ contributes exactly
$\lfloor T/L\rfloor$ copies when (2) holds and $L\le T$, and zero
otherwise. The normalized contribution is at most $1/L$. For a
dyadic band $H/2<L\le H$, where $H$ might exceed $T$, use (4)
with thickening $32H^{-5}$, which has the identical proof. The
contributing primitive triples over **all** $T$ lie in this one
fixed enlarged set, since $T\ge L$. The sum of the majorant on
this band is $O_x(H^{-0.005})$, summable over dyadic bands.
For each fixed primitive triple the indicator tends to the
indicator of $y\in K$, since the allowed decimal cylinders shrink
to $K$ and every point of $K$ belongs to its half-open cylinders.
Dominated convergence proves (3). No rate at which a fixed false
triple eventually drops out is asserted.

## A finite-falsification conjecture

**Label** — `conjecture`. For every integer $j\ge1$,
$$
                           N_\pi(2^j)=0 .                           \tag{6}
$$
This is a simultaneous lower bound on proximity to a Cantor set
for rational affine images, including all nonprimitive lifts.
For uniform $x$ on a unit interval, the probability for a given
$(u,v,Q)$ in (1) is $v/M$. Thus the expectation is
$O(T^{3-5(1-d)})$, summable on these scales. Eventual vanishing
holds almost everywhere. The all-scale claim for $\pi$ is stronger.

Even $\liminf_j N_\pi(2^j)/2^j=0$ would force at least three
recurrent decimal digits for **every** $s\pi+t$ with
$s,t\in\mathbb Q$, $s\ne0$, hence at least four recurrent pairs.
For if any such number had just two recurrent digits, reflect if
necessary to make the coefficient positive. Reflection complements
digits because the number is irrational. Discard a finite prefix
to get $z$ with digits $a,b$ only, $a<b$. Then
$(z-a/9)/(b-a)\in K$ is $(u\pi-w)/v$ for some positive integers
$u,v$ and integer $w$. All positive multiples of that triple count.
Conversely any point on the right of (3) gives a failing rational
affine image. Thus the vanishing of the limiting coefficient is
exactly that universal statement. The finite-scale conjecture (6)
asks for more. Its missing input is exclusion of near-resonance on
the actual diagonal. The primitive upper bound alone permits a fixed
exact ray and does not prove a new recurrent digit for $\pi$.

## Experiment

**Label** — `experiment`. Run [pi_affine_diagonal.py](../../../../workflows/experiments/pi_affine_diagonal.py)
with argument 15. It checks (6) by alternating Machin enclosures.
First use only $j'=\lceil2\log_{10} T\rceil$ digits. Sort the
residues $\lfloor10^{j'}u\pi\rfloor\bmod10^{j'}$. For each $v$ and
each of the $2^{j'}$ short binary words search its cyclic interval
of length $v$. Each candidate determines $w$ in (2). Test the full
word by integer division at length $n$. The one-term separation
bound for $\pi$ gives $O_{\epsilon}(T^\epsilon)$ candidates per
short interval since the normalized length is at most $1/T$.
The total is $O_{\epsilon}(T^{1+2d+\epsilon})$ arithmetic operations
on logarithmic-size integers once the floors are supplied.

| $T$ | final digits | short candidates | full hits |
|---:|---:|---:|---:|
| 2 | 2 | 3 | 0 |
| 4 | 4 | 1 | 0 |
| 8 | 5 | 8 | 0 |
| 16 | 7 | 14 | 0 |
| 32 | 8 | 20 | 0 |
| 64 | 10 | 170 | 0 |
| 128 | 11 | 314 | 0 |
| 256 | 13 | 2480 | 0 |
| 512 | 14 | 3947 | 0 |
| 1024 | 16 | 6598 | 0 |
| 2048 | 17 | 52205 | 0 |
| 4096 | 19 | 85010 | 0 |
| 8192 | 20 | 698034 | 0 |
| 16384 | 22 | 1109836 | 0 |
| 32768 | 23 | 1787610 | 0 |

Direct enumeration independently checks $T\le64$ in the table.
For $x=3+\sum_{j\ge1}10^{-2^j}$ the script verifies at least $T$
hits at each of those small scales. The conjecture fails on every
irrational whose rational affine orbit contains a two-letter tail.
The recorded scales for $\pi$ do not settle the conjecture.
