# Several primitive numerators in one small class

**Label** — `proof sketch`. Put $N=2^k$, let $Q=3^A$, and take integers
$A=o(N)$, $B\to\infty$ with $B\le A/2$. Let $J\ge2$ be integral with
$J^3=o(B)$. Write $g=\lfloor B/10\rfloor$.

For all sufficiently large $k$ there are an interval of $g$ consecutive starts inside $[N,8N)$,
a single power $q$ of three, a single $m$ and a single residue $b\bmod m$
such that
$$
 Q3^{-B}\le q\ll JQ,\qquad 1\le m\ll J,\quad (m,30)=1,
$$
and there are
$$
                         \gg\sqrt{B/J^3}                         \tag{1}
$$
distinct $p\bmod mq$ satisfying
$$
  p\equiv b\bmod m,\qquad (p,mq)=1,\qquad
                   |mq10^n\pi-p|<1/J                            \tag{2}
$$
at starts $n$ in that interval. The constants are absolute. Here
$\operatorname{ord}_m(10)\le m$, with order one if $m=1$.

The $[N,8N)$ conclusion uses only
[Zeilberger and Zudilin's irrationality measure](https://arxiv.org/abs/1912.06345).
Under the one-term estimate of
[Multiplier sampling](20261227-multiplier-sampling.md) the interval
can be taken in $[N,2N)$, even in any fixed positive proportion of it.

For example, set $B=\lfloor\log k/\log\log k\rfloor$,
$J=\lfloor B^{1/5}\rfloor$ and let $Q$ be the largest power of three
at most $2k/(100J)$. Then $k^{1-o(1)}\le q\le 2k$ and
$m\ll B^{1/5}$. There are $\gg B^{1/5}$ distinct unit labels in a
single class at radius $O(B^{-1/5})$. The proof actually permits
$q\le100JQ$. In the longer time range at least one of the three
dyadic levels contains one-third of these witnesses.

## Excluding two obstructions in the same interval

Write $x_i=10^i\pi$ and $D=Q/3^B$. There is an interval of $g$
consecutive starts in the required time range such that
$$
 \|x_i-x_j\|>1/Q\quad(i\ne j),\qquad
             |x_i-r/(Dh)|>1/Q
 \quad(r\in\mathbb Z,\ 1\le h\le10^g).                        \tag{3}
$$
Indeed, a violating pair $i<j$ gives an approximation at $i$ within
$1/Q$ with denominator $10^{j-i}-1$, which also has the prescribed
form. If every interval fails, moving one approximation per interval
to its rightmost start $l$ gives $|x_l-y_l|\le10^g/Q$ with
$y_l=r_l/(Dh_l)$ and $h_l\le10^g$. At consecutive ends
$$
      |10y_l-y_{l+1}|\le11\cdot10^g/Q<1/(D10^{2g}),
$$
since $11\cdot10^{3g}<3^B$ for large $B$. Hence $y_{l+1}=10y_l$
exactly. The first signed error is therefore exponentially small.
In $[N,8N)$, multiplying it by $Dh_{N+g-1}$ gives
$\|s\pi\|\le10^{-7N+o(N)}$ for
$s=10^{N+g-1}Dh_{N+g-1}=10^{N+o(N)}$. This contradicts
$\|s\pi\|>s^{-6.104}$ for sufficiently large $s$. In a subinterval
of $[N,2N)$ of length $\eta N$, the upper bound is
$10^{-\eta N+o(N)}$ with multiplier $Dh_l=10^{o(N)}$ before
$10^l$, contradicting the one-term estimate at sufficiently small
fixed exponent.

## Counting the labels

Work first in the first half of the interval (3), leaving room for
shifts. Set $M=100J$. Call a start regular if
$\min_{1\le h\le M}\|hQx_i\|\ge1/(11M)$.
At every regular start the first-row construction in
[Ternary order](20261227-ternary-order.md#a-unimodular-pair-at-one-start)
gives (2) with $q=Q,\ m\ll J$, with $b$ still free.
Indeed consecutive convergents across $M$ have denominators at most
$11M$ and errors less than $1/M$. Add $u$ times the second row to
the first with $1\le u\le30$ making the denominator coprime to
30 and the numerator prime to three. The determinant one condition
makes the row primitive and excludes at most one residue modulo two
and five and at most two modulo three. Its error is below $31/M$.

At any other start choose coprime $p,h$ with $1\le h\le M$ and
$$
                   |hQx_i-p|<1/(11M).
$$
By (3), $v=v_3(p)<B$. On consecutive nonregular starts these
reduced approximants to $Qx_i$ multiply by ten, by the determinant
bound $(10h'+h)/(11M)\le1$ with strict inequality for the error.
Thus after at most $\lceil\log_2 M\rceil$ starts in any such run
$h$ is coprime to ten. Discard its initial starts until this holds.
For retained nonregular starts put
$$
   c=v_3(h),\qquad m=h/3^c,\qquad q=Q3^{c-v},\qquad p'=p/3^v.
$$
This gives primitive (2) with numerator $p'$ and error below
$1/(11M3^v)$. At both types of retained start the distance from
$x_i$ to its rational image is strictly below $1/(2Q)$, using
the original approximation before any division. Consequently, for
fixed $m,q$ all these starts have distinct labels modulo $mq$ by (3).

If there are $\gg g/\log M$ regular starts, pigeonhole their
$O(M^2)$ pairs $(m,b)$. This suffices for (1) since
$g/(M^2\log M)\gg\sqrt{g/M^3}$. Otherwise the regular starts
and the discarded starts together number at most
$(1+\lceil\log_2 M\rceil)$ times the sum of one and the number of regular
starts, so $\gg g$ nonregular starts remain. More explicitly
use the first case when the number of regular starts is at least
$g/(10(1+\lceil\log_2 M\rceil))$.

Put $V=\lceil\sqrt{g/M}\rceil$. If all retained nonregular starts
have $v<V$, there are at most $V+1+\log_3 M=O(V)$ possible
exponents of $q$. Pigeonholing $(q,m,b)$ yields
$\gg g/(VM^2)\gg\sqrt{g/M^3}$ labels. Finally if any has
$v\ge V$, use that one approximation at the starts
$i+jT$ for $0\le jT\le V/4$, $T=\operatorname{ord}_m(10)$.
Use numerators $10^{jT}p'$, all equal modulo $m$ and still
primitive. The error stays below $1/J$ since $10^{V/4}<3^V$.
These starts remain in (3) and their numerators are distinct
modulo $q$, since the order there is $q/9>g$. This gives
$\gg V/M\gg\sqrt{g/M^3}$ labels and finishes the proof.

## What this leaves open

The classes in [Repeated residues](20261227-repeated-residues.md)
use the much larger moduli $M_t$ so that even a unit rounding error
allows about $\sqrt k$ simultaneous shifts. Here (2) alone gives a
shadow of length about $\log_{10}(mqJ)=O(\log k)$ in the example,
too short for the cited ternary cancellation argument. Enlarging $m$
to a multiple $M_t$ multiplies the error by $M_t/m$. There is no
claim of a hit in the unmultiplied orbit.
