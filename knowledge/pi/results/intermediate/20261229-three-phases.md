# Eight digits at three phases by counting occupied intervals

**Label** — proof sketch with an exact finite check. Assume only three
decimal pairs recur in $\pi$, the loop is 3 or 6, the signed difference
$h$ of the isolated digit from the loop satisfies $|h|\in\{1,2,4,5\}$,
and the tail marker set $A$ has distinct positive differences. Put
$J(X)=|A\cap[1,X]|$. For **each** three-element digit set $E$, the
number of digits in $E$ through position $X$ of $\pi^2$ is
at least $(1/6-o(1))J(X)$. In particular at least eight digits recur in the square.
The hypotheses on $\pi$ remain open.

Along a subsequence put $M=J(X)$, let $f$ count the digits in $E$
through position $X$, and suppose $f/M\to\delta<1/6$.
Use [the marker expansion](20261229-sidon-square.md#looking-from-a-marker)
and [the three phases](20261229-marker-alphabets.md#fewer-phases).
At marker $n$ the reference digits for the following fixed positions
come from $2h\pi+\theta$ with $\theta\in\{1,4,7\}/9$, each phase
used once every three markers. An earlier off-diagonal representation
of $n+k$ contributes $2h^2$ at offset $k$. At most one fixed offset
in any bounded range can instead receive a diagonal contribution $h^2$
at each sufficiently late marker. Disjoint fixed blocks read at these markers are
disjoint even across markers eventually. At most $f$ blocks meet $E$,
apart from bounded initial and end losses. In applying the limiting
argument to one block it suffices to restrict the output in that block
only. A violation infinitely often would give a subsequential limit
with the same violation, by extracting both the digits and the counts.

For each offset $k$ give each marker one slot. An earlier off-diagonal
representation at that offset spends the two summands' slots. No slot
is used twice since for summand $b$ the difference $n-a=b-k>0$
determines $n,a$. The two strict tests of the [seven-digit note](20261229-marker-alphabets.md#finite-forcing)
(two disjoint empty blocks in one phase, or seven disjoint blocks with
an offset forced in two phases) still apply. In the first case, after
allowing one diagonal block per marker, $f\ge M/3-O(1)$. In the second,
select one such offset per block. The number of off-diagonal events
on those offsets must satisfy
$$
      7(2M/3)-M-f-O(1)\le \#\text{events}\le 7M/2.
$$
This forces $\delta\ge1/6$. Of the 960 signed choices of $h,E$, these tests
exclude 917. Sixteen remain for $|h|=5$ and 27 for $|h|=4$.

## Digits between successive markers

Here we use **all** unordered pair sums, including those involving
the marker itself. Write $\pi=u+h\sum_{a\in A}10^{-a}$ with
$u=v/(3\cdot10^L)$, $3\nmid v$. Let $n'$ follow $n$ in $A$.
At positions $t$ in
$$
                      n+L+2\le t\le n'-L-10
$$
the term $10^tu^2$ and the linear terms through marker $n$ have
fractional part $p/9$, where $p\in\{1,4,7\}$ cycles with the marker
index. This uses $10\equiv1\pmod 9$ and includes the linear term
of the current marker. Later linear terms cost less than $10^{-6}$.
Let $w_t$ equal 2 for an off-diagonal sum, 1 for a diagonal,
and 0 otherwise. In digit units the incoming carry
$$
 c_t=\left\lfloor p/9+h^2\sum_{i>t}w_i10^{t-i}
                         +2hu\sum_{a\ge n',\ a\in A}10^{t-a}\right\rfloor
$$
lies in $[0,\lfloor(p+2h^2)/9\rfloor]$, since every sum has at most
one unordered representation. The square digit is
$(p+h^2w_t+c_t)\bmod10$ and
$c_{t-1}=\lfloor(p+h^2w_t+c_t)/10\rfloor$ at interior steps.
The digit formula uses the units digit of the rational part, obtained
by multiplying the previous position's fractional part by ten.
Crucially $w_{n+a}=2$ at any fixed $a\in A$ with $a<n$.

For $|h|=5$ the checker inspects the eleven positions centered on
such an anchor, allowing $w=0,2$ elsewhere. In each remaining case
some phase is impossible, or some common noncentral offset forces
$w=2$ at two phases. Use seven large fixed anchors in $A$ with
disjoint neighborhoods containing no other markers of $A$ and
lying beyond $L+3$. The impossible-phase case is excluded since
at most one neighborhood has a diagonal and the other
six must each meet $E$ at every late marker in that phase. Otherwise all forced
off-center sums have both summands below $n$, hence the same
strict-majority slot count applies.

## The equality test for four

For every remaining case with $|h|=4$ the checker supplies
$m=1100$ disjoint four-place blocks of the three reference strings.
In each block two common offsets have the following property.
Among the paths avoiding $E$ with no diagonal, the minimum numbers
of off-diagonal events on these two offsets, added over the three
phases, are at least three. Assign minimum two to an empty path set.
Indeed if $D$ is the four-digit reference integer and $Z$ is written
with four digits 0 or 1 for occupied offsets, the output is
$$
                   D+32Z+c\pmod{10^4},\qquad 0\le c\le4 .
$$
This is the limiting digit rule, hence necessary eventually by
[the fixed-offset compactness argument](20261229-marker-alphabets.md#fewer-phases).
In particular no right-hand carry has been fixed. The test only
uses actual initial digits of $\pi$ and is independent of the marker
set.

On any consecutive interval of $j$ markers among the first $M$,
write $f_*$ for the number of these disjoint blocks meeting $E$
within the prefix. At least
$$
                  (m-2)j-2f_*-O(1)
$$
events use these $2m$ offsets. The one possible diagonal block costs
at most two events per marker, as does each block meeting $E$.
The phase counts differ by at most one. A bounded number of end
losses is harmless since all offsets are fixed.

At any cutoff $a\le X$ at most $4J(a)+4f_1+O(1)$ slots remain unused,
where $f_1$ refers to markers through $a$. For $a<n\le\min(2a,X)$,
except for a bounded final strip, every event at $n$ uses at least one
slot with summand at most $a$, by the bound on the selected offsets.
With $f_2$ for these subsequent markers we have $f_1+f_2\le f$.
Combining the two estimates gives uniformly
$$
        J(\min(2a,X))-J(a)\le \frac{4J(a)+4f}{m-2}+O(1).     \tag{1}
$$

## The cost of a long occupied interval

In every remaining case the checker finds a phase $p$ in which one
of the neighboring patterns $(w_t,w_{t+1})=(0,2)$ or $(2,0)$ is
impossible away from $E$. It tries every allowed $c_{t+1}$ in
the rule above. Thus on each diagonal-free interval avoiding $E$
an anchor forces occupation throughout the interval to its left
or throughout it to its right, with fixed direction.

Let $G=\lfloor M/9\rfloor$. Retain markers $n$ in this phase with
$n>2G$, $n+G\le X$ and next gap exceeding $G+L+20$. There are at
least $(2/9-o(1))M$ such markers. Indeed the short gaps are distinct,
$J(2G)=O(\sqrt G)$ by distinct differences, and at most one long
gap crosses the final boundary. Their intervals $(n,n+G]$ are disjoint.

All but $o(M^2)$ places in these intervals are occupied. To see it
split each into $B$ bins of approximately equal length, $B$ any fixed
large integer. Discard the first and last bins and those containing
a diagonal or a digit in $E$. There are at most $M$ diagonals and
$O(M)$ forbidden digits altogether. At each retained bin there is
an anchor $n+a$ within $G/B^2+O(1)$ of the required end, by applying
[the proportional-interval property](20261229-reciprocal-markers.md#on-which-scales-must-the-reciprocal-contribute)
to the offsets $a\in A$. This costs $O(M^2/B)+o(M^2)$ possible
vacancies. Let $B$ increase after $X$.

Thus there are at least $(2/81-o(1))M^2$ sums $a+b$ in these intervals,
$a>b$. Terms with $a=n$ contribute at most $MJ(G)=o(M^2)$.
Otherwise $a<n<2a$, since no later marker lies in the interval.
For fixed $a$ and each eligible $n$ let $r_{a,n}$ count its
summands $b$. They lie in disjoint intervals $(n-a,n-a+G]$ as
$n$ varies. Their positive differences within intervals are all
distinct, hence
$$
                     \sum_n\binom{r_{a,n}}2\le G.
$$
By (1) the total number of eligible cells $(a,n)$ is at most
$((2+4\delta)/(m-2)+o(1))M^2$, on summing $J(a)$ over $a\in A$ through $X$.
For $r=M^{-2}\sum_{a,n} r_{a,n}$ Cauchy therefore gives
$$
          r^2\le((2+4\delta)/(m-2)+o(1))(r+2/9).
$$
Since $r\ge 2/81-o(1)$ and $x^2/(x+2/9)$ increases for $x>0$,
we obtain $(2+4\delta)/(m-2)\ge1/405$. This is impossible for
$m=1100$ and $\delta<1/6$, proving the claim.

## Reproduction

Run `python workflows/experiments/pi_three_phases.py` from the repository root with assertions enabled.
For the last 27 cases it uses 650000 fractional digits, obtaining
at least 1141 disjoint certificates in every case. To certify these
digits it uses Machin's identity with integer binary splitting.
For $\arctan(1/q)$ the consecutive terms have ratio
$-(2j+1)/((2j+3)q^2)$. The split stores the unsigned product of
the ratios and the sum divided by the first term, using a common
denominator. All operations use integral Decimal arithmetic with
the inexact trap until the explicit floor divisions. The alternating
tail in each series costs less than one unit at the working scale,
so the two truncations and floors together cost less than 40 units
for $\pi$. Both endpoints must yield identical scaled phase floors.
