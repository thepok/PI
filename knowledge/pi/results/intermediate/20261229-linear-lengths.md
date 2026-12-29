# Linear word lengths on short intervals of starts

**Label** — `proof sketch`. This strengthens the length range of
[rotation spacing](20261227-rotation-spacing.md). The stronger uniform
bound below trades a small increase of the multiplier range for a factor
of $h$ in the number of exceptional bands. There is no such increase
along any prescribed proportional length schedule.

Fix an integer base $b\ge2$ and let $x=\pi$. Write $P=2^j$ with $j\ge0$,
let $h$ be a large integer and set $R=\lceil P/h\rceil$. Use fractional
starts indexed from zero. The parameters $i,L,a$ are integers. Test any interval $[i,i+R)$ contained in
$[P,2P)$, any $1\le L\le 2P$ and any integer $1\le a\le b^{R/16}$.
For an integer $d\ge0$ put
$$
       Q=b^L,\qquad H=b(b^{L+d}-1).
$$
Success means there is a start $n$ in that interval such that **every**
length-$L$ word occurs at $n$ among $ma x$, $1\le m\le H$. At the
same $n$, any common real translate of the streams and any $H+1$
consecutive integer values of $m$ also realize all the words. The start
can depend on $i,L,a$. In fact we prove that the largest circular gap
of $\{m a b^n x\bmod1:0\le m\le H\}$ is strictly below $1/Q$.
This hits all open word cylinders and remains true under translation.
For the original unshifted list the point $m=0$ hits none of those
open cylinders, so it may be deleted.

* With $d=0$ this holds for all the tests simultaneously outside
  $O(h^3\log^2 h)$ bands.
* Fix any $\lambda\in[0,2]$. With $d=0$ this holds for all the tests
  satisfying $|L-\lambda i|\le R$ simultaneously outside
  $O(h^2\log^2 h)$ bands, uniformly in $\lambda$. For example take
  $L=i$. The exceptional set can depend on $\lambda$.
* With $d=0$ write $B_P(i)$ for the number of lengths $1\le L\le2P$
  at which the gap conclusion fails for at least one allowed $a$ on
  $[i,i+R)$. Then
  $$
         \sum_P\max_i B_P(i)/P\ll h^2\log^2 h .
  $$
  Thus outside $O(\eta^{-1}h^2\log^2 h)$ bands, **each** such interval
  loses at most $\eta P$ lengths.
* For any fixed $1/3<\alpha<1$ and $0<\epsilon\le1$, use
  $$
      d=0\quad(L\le R),\qquad
      d=\lceil\epsilon L^\alpha R^{1-\alpha}\rceil\quad(L>R).
  $$
  The full simultaneous conclusion then holds outside
  $O_{\epsilon,\alpha}(h^2\log^2 h)$ bands. In fact for $L>R$
  **every start** of the interval works if $a\le b^{\epsilon R/2}$
  as well, in particular if $a=1$ or $\epsilon\ge1/8$.
  If $L\asymp P$ this costs
  $O_{\epsilon,\alpha}(P/h^{1-\alpha}+1)$ extra base-$b$ digits of
  multiplier. One can even take, for $L>R$,
  $$
       d=\left\lceil\epsilon L^{1/3}R^{2/3}
                   \sqrt{1+\log_2(L/R)}\right\rceil .
  $$

The proof applies also to the nonzero reals $x$ with
$\exp(\gamma x)\in\mathbb Q(\mathrm i)$ for a nonzero Gaussian integer
$\gamma$. The constants may depend on $x,\gamma$. Such $x$ are
irrational by Hermite–Lindemann. For $\pi$ take $\gamma=2\mathrm i$.

## Two inputs

Use the [varying-cofactor estimate](20261228-mask-bases.md#exceptional-scales-with-independent-cofactors)
derived there from [Anderson, *Digit changes, binary returns and
discrepancy of radix orbits*, v1, Lemma 3 on pp. 3–5 and the proof
of Theorem 4 on pp. 5–8](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=3).
This is the local modification of the argument. Anderson's stated
Theorem 4 takes a common multiplier. For fixed $\delta\in[0,1]$ and
large integer $k$ call a band marked if for some integers $v\ge1,e\ge0$
$$
      q=v b^e,\qquad P\le\log_b q\le 5P,\qquad
      v\le q^\delta,\qquad \|q x\|\le q^{-\delta-1/k}.        \tag{1}
$$
Here $\|\cdot\|$ denotes distance to the nearest integer. Only
$O(k^2\log^2 k)$ bands are marked, uniformly in $\delta$. To allow
$5P$ instead of $4P$ apply the estimate at $P$ and $2P$. Written
denominators are allowed, including $b\mid v$.

For the rotation input use [Anderson, *How large a multiplier forces
a recurrent digit block?*, v1.0, §§3–4, Lemmas 1 and 2, especially
(1), pp. 3–4](https://www.alphaxiv.org/abs/2612.multipliers-recurrent-digit-blocks.pdf#page=3).
For irrational $y$ a gap at least $1/Q$ is strictly larger since
all the gaps are irrational. With $d=0$ a bad $y$ has a reduced centre
$p/s$ in a local real lift, with
$$
             s<Q,\qquad s|y-p/s|<1/(bQ).
$$
Consecutive bad points under multiplication by $b$ have signed
errors related by $u'=bu$. We also need the single-point observation
for $d>0$. Apply the same estimate with $Q'=b^{L+d}$, since a gap
above $1/Q$ is above $1/Q'$. The small Farey endpoint has denominator
**below $Q$**. Indeed if both endpoint denominators are at least $Q$,
the gap is at most $1/Q$ by Lemma 1. Explicitly the two advances are
at most the reciprocals of the opposite denominators and their sum
is affine in $y$, bounded by $1/Q$ at both ends. The other denominator
is at least $Q'$ since the sum is at least $H+1\ge2Q'-1$.
Thus $s<Q$ and $s|y-p/s|<1/(bQ')$ simultaneously.

## The two endpoints with the original multiplier range

Ignore $P<h$, costing $O(\log h)$ bands. If $d=0$ and all $R$ starts
are bad for some $L,a$, put $i'=i+R-1$. Let $s,t<Q$ be the centre
denominators at the first and last starts, respectively, and $u$ the
first error. Then
$$
  \|s a b^i x\|\le s|u| < (s/t)b^{-L-R},
  \qquad
  \|t a b^{i'}x\|\le t b^{R-1}|u|< b^{-L-1}.                \tag{2}
$$
Keeping both denominators is important. For instance the product of
the two norms multiplied by $st$ is below $b^{-R-1}$, regardless
of $L$. For the more precise count split as follows.

| Condition | $e$ | $v$ | $U$ | $V$ |
|---|---|---|---|---|
| $s/t\le b^{R/2}$ | $i$ | $as$ | $L+R/16$ | $L+R/2$ |
| $s/t>b^{R/2}$ | $i'$ | $at$ | $L-R/2+R/16$ | $L$ |

In the second line $t<b^{L-R/2}$ ensures $U>0$. In both lines
$\log_b v\le U$, $\|v b^e x\|<b^{-V}$ and $V-U\ge7R/16$.
Write $W=\log_b(v b^e)\in[P,5P]$. Take $k=64h$ and round
$U/(e+U)$ **up** to the grid $\delta\in\{0,1/k,\ldots,1\}$.
Since $z/(e+z)$ increases in $z$,
$$
   \log_b v\le\delta W,\qquad
   (\delta+1/k)W\le U+10P/k<V .
$$
Thus (1) holds. Moreover
$$
            \left|\delta-\frac L{i+L}\right|\le 4/h .       \tag{3}
$$
Indeed each partial derivative of $z/(e+z)$ has magnitude at most
$1/P$ here, the two argument changes sum to at most $3R/2$, and
$R\le2P/h$.

Summing (1) over the grid proves the first assertion. If
$|L-\lambda i|\le R$, (3) restricts $\delta$ to within $6/h$ of
$\lambda/(1+\lambda)$, only $O(1)$ grid values. This proves the
second. For the third, at any fixed $i$ one grid value accounts
for at most $1+128P/h$ lengths by (3), since the derivative in $L$
of $L/(i+L)$ is at least $1/(16P)$. The number of marked grid
values is independent of $i$. Sum their band counts and divide by
$h$ to finish.

## Summing over length scales with a small increase of multiplier

For $L\le R$ use $\lambda=0$. Otherwise split
$2^jR<L\le2^{j+1}R$ with $j\ge0$ and $2^j<2h$. Put
$D_j=\epsilon 2^{j\alpha}R$. At any bad single start $n$ the
second input gives an $s<b^L$ with
$$
        \|a s b^n x\|< b^{-L-d-1},\qquad d\ge D_j .
$$
First handle $\log_b a>D_j/2$, possible only for the finitely many
$j$ with $\epsilon 2^{j\alpha}<1/8$. Then
$L=O_{\epsilon,\alpha}(R)$, so (3) for $d=0$ restricts $\delta$
to $O_{\epsilon,\alpha}(1)$ grid values near zero, enough for the
interval assertion by monotonicity in $H$.

Otherwise let $U=L+\log_b a\le L+D_j/2$.
Take $k_j=\lceil64h/(\epsilon2^{j\alpha})\rceil$. Its minimum
tends to infinity with $h$. Rounding $U/(n+U)$ up on the grid
of spacing $1/k_j$ gives (1) exactly as before, since
$10P/k_j\le10D_j/64<D_j/2$. This uses the same $k_j$ on all bands
at this $j$. Only
$$
      O(1+k_j2^j/h)=O_\epsilon(2^{j(1-\alpha)})
$$
grid values are possible because $U=O(2^jR)$ and $n\ge P$.
Consequently the cost over these length scales is
$$
       \ll_\epsilon h^2\log^2 h\sum_{j\ge0}2^{j(1-3\alpha)}
       \ll_{\epsilon,\alpha}h^2\log^2 h .
$$
For the logarithmic variant replace $2^{j\alpha}$ throughout by
$F_j=2^{j/3}\sqrt{1+j}$. Again $F_j\ll2^j$ and
$\max_{2^j<2h}F_j=o(h)$, so the grid size bound is now
$O_\epsilon(2^j/F_j)$ and the sum becomes
$\sum_{j\ge0}2^j/F_j^3=\sum_{j\ge0}(1+j)^{-3/2}<\infty$.

## Fixing the multipliers on a common interval

For fixed positive integers $L,a$ there exist a **fixed** assignment
$w\mapsto m_w\in[1,b(b^L-1)]$ over all length-$L$ words, a fixed
nondegenerate interval $[u,v]\subset(1,2)$, and infinitely many
dyadic $P\to\infty$ such that starts realizing all words under that one assignment
simultaneously have maximum gap $o(P)$ in $[uP,vP]$, including gaps
to its endpoints. This requires no multiplier enlargement.

Indeed choose $h\to\infty$ and a growing sequence of bands outside
the exceptional sets for $\lambda=0$, with $R\ge L$ and $a\le b^{R/16}$.
For each assignment take the finite closed set of its simultaneous
starts in the band, divided by $P$. Pass to a subsequence on which
each set is always empty or always nonempty and converges in the
Hausdorff metric on $[1,2]$. Compactness follows, for instance, by
diagonal extraction of the lists of occupied dyadic subintervals.
The limits cover $[1,2]$ since the union of the sets has gaps
$O(R/P)=o(1)$ including at the ends. One of finitely many closed
sets covering an interval contains a subinterval. Take $[u,v]$
strictly inside that subinterval. Hausdorff convergence proves the
claim. This gives a common interval for fixed multipliers, without
selecting any prescribed multiplier or keeping $L$ unbounded.

## Limit of the arithmetic input

The [one-marker-per-tile control](20261228-cofactor-controls.md)
already satisfies (1) in base ten with the $O(k^2\log^2 k)$ bound
even for the **union** over $\delta$. Hence it satisfies all the
decimal conclusions above, even the first with $h^2$ in place of
$h^3$. For that number, multiplying by any fixed positive integer
$m$ eventually leaves separated copies of the digits of $m$ with
gaps tending to infinity. In particular $9^L$ cannot recur for
$m<10^L-1$, and no fixed $m$ sees every length. Thus (1) and this
rotation argument alone cannot pick $m=1$ or rule out three
recurrent pairs for $\pi$. The $h^2$ bound with $d=0$ for arbitrary,
independently varying $i,L$ is not established here.
