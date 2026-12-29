# Short windows with a square-root edit budget

**Label** — `proof sketch`. Take a single bilinear product of the
two irrational quadratic-growth digit models in
[multilinear products](20261229-multilinear-products.md), allowing
equal inputs. Fix $0<\delta<1$, $0<\epsilon<5/24$. Put
$U=\log N$, $T=\log U$, $V=(s+1)^{2+\delta}$. Use either range

* **Unconditionally** take $N^{19/24+\epsilon}\le W\le N$ and $R=U$.
* Under the Hecke hypothesis of
  [sector windows](20261229-sector-windows.md) take $W\le N$ and
  $R=\log(W/(\sqrt N\log N))$ above a sufficiently large
  fixed threshold.

For suitable fixed $c,\kappa,K>0$, all large $N$ and
$1\le s\le cR^{1/(2+\delta)}$ put
$$
          D_s=\frac{\exp(\kappa\sqrt{\log R}-KV)}{\log N}.
$$
Every length-$s$ word has at least $W D_s$ starts entirely
within $[N,N+W)$, allowing **$\sqrt{W D_s}$ substitutions**
in each input through $2N$, with arbitrary later digits.
More generally, for **any** fixed $0<\xi<1/2$ one may take
edit counts satisfying
$$
      e_x+e_y\le\sqrt W\, U^{-\xi}e^{-KV/2},
      \qquad e_x e_y\le W D_s .
$$
The symmetric budget satisfies these inequalities eventually
since $\log R\le T$. In particular for $W\ge N^{19/24+\epsilon}$ and any
$\alpha<1/2$ one gets length $U^\alpha$ with count $WN^{-o(1)}$
by taking $\delta$ small. The factor $\exp(\kappa'\sqrt T)$
over $W/\log N$ persists up to $c' T^{1/(4+2\delta)}$
digits. The statement for $\pi^2$ still requires the model for
$\pi$.

## Absorbing the extra orientations in the modular product

Use the translated cells and parameters $D,B_0,S(a_0),z_*,\rho$
of multilinear products. Take $p=\lfloor\lambda\sqrt{\log R}\rfloor$
for small fixed $\lambda$. Take $R$ large enough that $p\ge1$. We need the multiplier $2^p$ from
$p$ extra prime factors while keeping the cost controlled by $s$.
Put $h=C_0(s+1)$ for a large fixed integer $C_0$ and write
$b=2^v b'$ with $b'$ odd. Use reading displacement $w=h$ if
$b'>1$, and $w=h+\lfloor p/v\rfloor$ otherwise. Write
$$
                2^p/b^w=a/Q
$$
in lowest terms. Then $\log Q\asymp_b h$, even when $p\gg h$.

The modular interval lemma of multilinear products applies with
modulus $Q$ and the product multiplied by the unit $a$.
Indeed take $x=h^{1+\delta}$ and
$r=\lfloor\log Q/(2\log x)\rfloor$ there. Its nonconcentration
proof only uses $\log Q\asymp h$ and that all prime divisors of
$Q$ divide $b$. The unit does not change any reduced frequency
denominator. Hence choose a product $M$ with $\{aM/Q\}$ in the
required interval of length $\rho/|2fS(a_0)|$ there, for the
same fixed extra factor $f$. Increasing $C_0$ ensures that this
length exceeds $Q^{-\sigma}$ and $b^{-w}\le\rho/100$ uniformly.
Then $2^{p+1}S(a_0) fM/b^w$ is within $\rho$ of $z_*$
modulo $1/B_0$. Including $f$ the factors $m_i$ have count
$O(h)$ and sum $O(h^{2+\delta}/\log h)$.

Choose distinct first primes near $h^{30}$ with angles below
$h^{-4}$ as in [the edit sieve](20261229-edit-sieve.md).
Their rotations cost $o(1)$ as $h$ grows, and
$H_1=a_0\prod P_i^{m_i-1}$ has $\log H_1\le C V$.
Choose $p$ additional split primes with the fixed congruences
and angles at most $\delta_0/p$ in
$(\exp((\log R)^4),\exp(\sqrt R)]$. As in
[quadratic frequency](20261229-quadratic-frequency.md),
their eligible reciprocal sum is $\gg (\log R)/p$, so
the squarefree products $P$ satisfy $\mathcal W=\sum_P1/P\ge4^p$
for small $\lambda$. Indeed choose in order without repetition
and divide by $p!$. The pools are disjoint, and every orientation
retains its quadrant including the final prime at fixed small
angle. Put $H=H_1 P$. By decreasing $c$ after fixing $K$ we
have $\log H\le R/2$ and $\log H\le\epsilon U/4$ in the
unconditional range, since $p\sqrt R=o(R)$.

Use $X=D(N+W/3)/H$, $Y=DW/(3H)$ as in sector windows.
Unconditionally $Y\ge X^{19/24+\epsilon/2}$ at large $N$,
so [Coleman's ray-class sector estimate as stated on page 1](https://arxiv.org/pdf/2008.09677#page=1)
gives $\gg Y/\log N$ final primes in $(X,X+Y)$.
Use the principal ray class of the fixed modulus from the edit
sieve, with a fixed sufficiently small angle. In the conditional
case use (3) of sector windows. In both cases $Y\gg\sqrt N\log N$
and $\sqrt W/H\gg N^{1/4}$. The isolation and carry estimates
of sector windows with radius $2w+\lceil10\log_b U\rceil+10
=o(\sqrt U)$ leave
$$
                   \gg W\mathcal W/(H_1 U)                      \tag{1}
$$
distinct centers in the interior, with future absolute model
tail at most one. They are separated by more than $w$.

## Localizing the unconditional edit sieve

For an edit at $t$ times an unedited quadratic row and a fixed
displacement $-w<i\le10\log_b N$, the equation from the edit
sieve is $Dm^2+J=dHq$ for final prime $q$, with
$J=dD(t-i)+O(1)$ from finitely many fixed floor corrections.
In particular $|J|=O(N)$. The eligible positive $m$ lie in
an interval of length $O(\sqrt W)$ since $m^2/d$ lies in a
translate of an interval of length $O(W)$. As in the edit
sieve there are $O(C_3^s\sqrt{H_1}2^p)$ possible classes
modulo $H$. In each progression enlarge the parameter interval
to length $Y_0\asymp\sqrt W/H$. This permits the identical
Selberg upper sieve with level $N^{1/100}$ and sieving primes
above $\exp(U^{\xi/2})$, since its error $O(N^{6/100})$ is
negligible. For good $t$ the resulting bound per class is
$O(Y_0 U^{-1+\xi/2})$.

Here is the required localization of the exceptional set.
For $|t-N|\le 4WU^{10}$ there are at most
$O(\sqrt W U^{-5})$ exceptional $t$ per displacement.
Indeed use the conductor argument in the last section of
the edit sieve with cutoff $U^{100}$. Siegel–Walfisz still applies below this
cutoff since $U^{100}\le (\log r)^{200/\xi}$ on the sieving
primes. Its large sieve gives
at most $(D')^{1/8}$ exceptional primitive characters per
dyadic conductor band $[D',2D')$ above this cutoff.
The slightly smaller exponent follows from the same
$O(U4^k k! U^{2k})$ bound there, whose logarithm is at most
$4\log U+o(\log D')$ uniformly since $k\le 1+2\log(2D')/U^{\xi/2}$.
For each such character
the squarefree part of $-DJ$ is fixed of size $\gg D'$.
As $J$ varies over an interval of length $O(WU^{10})$, this
costs $O(1+\sqrt{WU^{10}/D'})$ positions by the square-root
difference bound. Summing gives
$O(N^{1/8}+\sqrt W U^{5-100(3/8)})$, sufficient in both ranges.
The small conductors, principal cases and $J=0$ are as there.

For $|t-N|>4WU^{10}$ the interval of $m$ is empty or has
length $O(\sqrt W U^{-5})$ since $m\gg\sqrt W U^5$.
Thus here even the trivial bound in each progression is
$O(Y_0 U^{-5})$, using $Y_0\gg N^{1/4}$.

With $E=e_x+e_y$, the ratio of the edit-times-row loss
to (1), counting $w$ earlier shifts and geometrically weighting
future shifts, is therefore
$$
 \ll (w+1) C_3^s 2^p\sqrt{H_1}
     \left(U^{\xi/2}\frac E{\sqrt W}
       + U\sqrt{\frac E{\sqrt W}U^{-5}}\right)=o(1).
$$
The second term uses the geometric mean of the exceptional
count and the edit budget. The estimate follows since
$\sqrt{\log R}\le\sqrt T$, $\log H_1\le CV$ and $K$ is
sufficiently large. The linear and edit-times-edit terms have
local absolute sum $O(\sqrt W+E+e_x e_y)$ and cost at most a
constant times this by separation and geometric summation.
This is below any prescribed small fraction of (1) for
$\kappa<\lambda\log(4)/2$, large $K$ and a sufficiently large
threshold on $R$. More distant tails are negligible by the
polynomial coefficient bounds. Reading the translated cells
as in sector windows loses at most a fixed factor $B_0$,
which the same choices absorb.
