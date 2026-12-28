# Many aligned block values in one finite window

**Label** — `proof sketch`, conditional on the arithmetic input of the
[common multiplier note](20261227-common-multiplier.md). Let $T,H$ be
large integers, $N=T^2$, $X=N/H$ sufficiently large. Write
$$
 B_0=G(X)=\frac{(\log X)^{3/2}}{\log\log X},\qquad
 D=\min\{B_0,H/\log T\}.
$$
Use zero-based fractional digits of $\pi$ in any integer base $b\ge2$.
For $\gg H/\log H$ primes $p\in[H/2,H]$ the following holds for
**every** phase $u\bmod p$.

* Among length-$p$ blocks wholly in $[T,T^2)$ starting at positions
  congruent to $u$, at least $\gg D$ different values occur.
* Outside **any** menu of at most $cD$ values there are $\gg B_0$
  such blocks, for a sufficiently small absolute $c>0$.

All constants are absolute. At $u=0$ these are digits in base $b^p$.
For $H\le T^{2-\epsilon}$ one has $B_0\asymp_\epsilon G(T)$.
In particular $H=(\log T)^A$, $1<A<5/2$, gives order at least
$(\log T)^{A-1}$ for the number of different values.

With only the [finite irrationality exponent of π](20261227-ternary-order.md#how-much-arithmetic-input-is-needed)
one can replace $B_0$ by $\log X$ in the two main bounds.
The resulting exponent for the preceding example is $\min(A-1,1)$.
When $D$ tends to zero the only covered menu is empty. For the sharp cutoff
for three values see [power windows](20261228-power-windows.md).

## The finite-word assertion

Suppose a word has $B$ disjoint intervals in $[T,T^2)$, each containing
a position $z$ with $[z-4H,z+4H)$ inside the interval. Require a
subinterval $[z+2H,v)$ of length at least $H$ with no period
$1\le a\le r=\lfloor H/100\rfloor$, with $v+2H$ still in the interval.
The two conclusions hold with $B$ in place of $B_0$ and $D=\min(B,H/\log T)$.

For each prime choose **any** one phase. We select in each interval
one block of that phase and attach one of a bounded number of tags.
Call the pair (block, tag) its label. For any two different intervals
the primes at which their labels agree will satisfy
$$
              \sum_{p:\ \text{labels agree}}\log p\ll\log T.     \tag{1}
$$
This suffices. Sum over interval pairs, and use
$\sum_{H/2\le p\le H}\log p\asymp H$ by the
[prime number theorem](https://mathworld.wolfram.com/ChebyshevFunctions.html).
For a positive fraction by log weight, hence $\gg H/\log H$ primes,
the label multiplicities $n_\lambda$ satisfy
$$
      \sum_\lambda n_\lambda^2\ll B+B^2(\log T)/H.
$$
By Cauchy–Schwarz any $k$ block values capture at most
$O(\sqrt{k(B+B^2(\log T)/H)})$ of the selections, since each has
boundedly many tags. For small $c$, a menu of size
$\le c\min(B,H/\log T)$ captures at most half. This also proves
the distinct-value bound. Choosing for each prime the phase
maximizing the collision count proves the simultaneous statement.

## A point for each interval

The following elementary observation will be used repeatedly.
Two periodic patterns with periods $a,b$ agreeing on $a+b$ consecutive
places agree everywhere. Indeed the pattern of period $a$ agrees
with its $b$-shift on $a$ consecutive places, hence everywhere,
so both have period $b$. Thus a finite piece of length at least
twice the least period of a periodic pattern retains that least period.

Call a piece rich if it has no period through $r$. In each interval
choose a point $t$ in one of two ways.

1. If all length-$4r$ pieces inside $[z-H,z+H)$ are rich, take $t=z$.
   Both $[t-6r,t-2r)$ and $[t+2r,t+6r)$ are rich.
2. Otherwise take a length-$4r$ piece there of least period $a\le r$.
   Continue its periodic pattern to the right until the first
   disagreeing digit $t$, which exists before $v$. Thus the left
   piece $[t-4r,t)$ has least period $a$, and the digit at $t$
   breaks that pattern.

In case 2, the right piece $[t+2r,t+6r)$ might have least period
$b'\le r$. Then extend its periodic pattern backwards as far as
possible to a start $s\le t+2r$. One has
$$
                         s>t-a-b'.                              \tag{2}
$$
Indeed, a longer overlap with the left piece would make the two
patterns agree everywhere, contrary to the break at $t$. In
particular $s-1$ is a disagreement with the right pattern.

All choices so far are independent of the prime and phase. All
blocks used below lie within distance $2H$ of $t$, hence in their
own interval.

## Selecting the label and checking (1)

Write $[l,l+p)$ for the chosen-phase block containing $t$ and
$x=t-l$. Use this block unless explicitly stated. The tag always
records the branch below, including which side is used. A bin of
an offset $y$ means $\lfloor 2y/r\rfloor$, with only $O(1)$ possibilities.

* If $x\ge8r$, use the left side. If $x<8r$, use the right side.
  Where the indicated piece is rich, tag also by the bin of $x$.
  If two intervals $i,j$ have the same label, then on the rich
  piece relative to $t_i$, the digits agree with those at the same
  offsets relative to $t_j$ shifted by $\Delta=x_i-x_j$.
  This piece lies inside the selected block by the cutoff $8r$
  and $p\ge H/2$. Across all primes giving that match, $\Delta$
  is unique. Indeed $|\Delta|<r/2$, and two distinct choices
  would give the rich piece a period $|\Delta_1-\Delta_2|\le r$
  by comparing the overlap. Thus $p\mid t_i-t_j-\Delta$.

* For the left side of case 2, tag by the bin of $x$.
  Equal labels imply $x_i=x_j$. Otherwise the periodic pieces
  ending at those offsets in the common block overlap in at least
  $3r$ places, forcing identical continuation, but the earlier
  break belongs to the later periodic piece. Thus $p\mid t_i-t_j$.

* On the right side with period $b'$, if $s>l$, tag by the bin
  of $y=s-l$. Here $0<y<10r$ and the block contains the break at
  $s-1$ and at least $4r$ following periodic digits. The reversed
  version of the preceding argument gives $y_i=y_j$, hence
  $p\mid s_i-s_j$.

* It remains that $s\le l$. By (2), $0\le x<a+b'$.
  If $a\ge b'$, use the **preceding** phase block $[l-p,l)$.
  Its last $2r$ digits belong to the left pattern, since $x<2r$.
  If $b'>a$, keep $[l,l+p)$, whose first $2r$ digits belong to the
  right pattern. The selected piece of length $2r$ has least
  period $h=\max(a,b')$. Thus matching labels force the same $h$.
  Moreover $x_i-x_j$ is fixed modulo $h$. Indeed the two infinite
  patterns, written relative to their respective points $t_i,t_j$,
  agree after this relative shift on $2r$ digits, hence everywhere.
  Two possible shifts therefore differ by a period of the pattern.
  Since both offsets are in $[0,2h)$, there are at most four possible
  differences $\Delta$, and $p\mid t_i-t_j-\Delta$ for one of them.

For each fixed pair of intervals the primes in question therefore
divide one of a bounded number of fixed nonzero integers of size
$O(T^2)$. The separation of the buffered points ensures nonvanishing.
This proves (1).

## Most lengths on power scales

The same selection works at every integer length $m\in[H/2,H]$.
Whenever two intervals have matching labels at **some** phase,
$m$ divides one of the same bounded list of integers for that pair.
Each integer has $T^{o(1)}$ divisors. Indeed for any $\eta>0$ the
factor $e+1$ for a prime power $p^e$ is at most $p^{\eta e}$ when
$p\ge 2^{1/\eta}$, and costs only a bounded extra factor for each
smaller prime. Thus at all but $B^2T^{o(1)}$ lengths, all $B$
labels are distinct in every phase. This gives $\gg B$ different
block values and $\gg B$ blocks outside any $cB$ values.
Taking just $B\asymp B_0$ intervals, when $H\ge T^\epsilon$ the
number of exceptional lengths is $T^{o(1)}$.

## Arithmetic supply and limitation

In the [unmarked bands](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
at $N=T^2$, $X=N/H$, use the $\gg G(X)$ disjoint intervals of $24U$
starts in $[N/\sqrt X,N)\subseteq[T,T^2)$. They have
$U\ge20K$, $K\ge8H$. Their middle $8U$ digits have no period
through $K$ by the unmarked condition at the first of those digits.
Thus one can take $z$ exactly $2H$ places before that middle piece and $v$
at its end.

For the finite-exponent version pack intervals $[P,256P)$ starting
at $P=\max(T,H)$ and increasing by factors of 256. There are
$\gg\log X$ for large $X$ since $T^2/\max(T,H)\ge\sqrt X$.
Take $z=6P$, $v=200P$. A period $a\le r$ on $[z+2H,v)$ would
give an approximation to $\pi$ of denominator at most $b^{z+2H+a}$
with error at most $b^{-v}$, contradicting exponent 7.104.

Finally the [distinct-differences control](20261227-distinct-differences.md)
in decimal has only $O(G(T))$ markers in $[T,T^2)$. At every size
and phase all but at most that many aligned blocks are zero,
so both conclusions at the $G(T)$ scale are sharp in order under
its band estimates. This argument supplies no prescribed block value.
