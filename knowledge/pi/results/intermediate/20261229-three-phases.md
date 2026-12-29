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
$m=37$ disjoint six-place blocks of the three reference strings.
In each block two common offsets have the following property.
Among the paths avoiding $E$ with no diagonal, the minimum numbers
of off-diagonal events on these two offsets, added over the three
phases, are at least three. Assign minimum two to an empty path set.
Indeed if $D$ is the six-digit reference integer and $Z$ is written
with six digits 0 or 1 for occupied offsets, the output is
$$
                   D+32Z+c\pmod{10^6},\qquad 0\le c\le4 .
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

Let $G=\lfloor M/6\rfloor$, and choose markers $n$ of this phase
with $n>2G$ and $n+G\le X$. There are $M/3-o(M)$ such markers,
since an interval of length $2G$ has $O(\sqrt G)$ markers by
distinct differences. For each of them consider $(n,n+G_n]$ with
$G_n=\max(0,\min(G,n'-n-L-20))$. These intervals are disjoint.
Since the gaps are distinct the sum of the deficits $G-G_n$
is at most $\binom G2+O_L(G)$.
All but $o(M^2)$ places in these intervals are occupied. To see it
split each into $B$ bins of approximately equal length, $B$ any fixed
large integer. Discard the first and last bins and those containing
a diagonal or a digit in $E$. There are at most $M$ diagonals and
$O(M)$ forbidden digits altogether. At each retained bin there is
an anchor $n+a$ within $G_n/B^2+O(1)$ of the required end, by applying
[the proportional-interval property](20261229-reciprocal-markers.md#on-which-scales-must-the-reciprocal-contribute)
to the offsets $a\in A$. This costs $O(M^2/B)+o(M^2)$ possible
vacancies. Let $B$ increase after $X$.

Thus the number of sums $a+b$ in these intervals with $a>b$ is
at least
$$
          \left(\frac1{24}-o(1)\right)M^2 .
$$
Indeed their total length is at least $MG/3-G^2/2-o(M^2)$,
and there are at most $M$ diagonal sums. For fixed $B$,
intervals of bounded length have negligible total length, and on
long enough intervals the anchor assertion used above is uniform.
Terms with $a=n$ contribute at most $MJ(G)=o(M^2)$.
Otherwise $a<n<2a$, since no later marker lies in the interval.
For fixed $a$ and each eligible $n$ in the indicated phase,
let $r_{a,n}$ count its summands $b$. By (1) and the cyclic phase
order the number of eligible cells $(a,n)$ is at most
$$
    \sum_{a\in A,\ a\le X}
        \left(\frac{4J(a)+4f}{3(m-2)}+O(1)\right)
      =\left(\frac{2+4\delta}{3(m-2)}+o(1)\right)M^2.
$$

Apply distinct differences twice. A pair $b<b'$ in a cell
determines a positive difference $d=b'-b<G$. Each $d$ identifies
$b,b'$ uniquely in the entire marker set. The cell's positive
difference $n-a$ belongs to $[b'-G,b-1]$, with just $G-d$ choices,
and each choice identifies $n,a$ uniquely. Therefore
$$
            \sum_{a,n}\binom{r_{a,n}}2\le\binom G2.
$$
Each cell contributes at most one plus its number of pairs.
Dividing by $M^2$ and taking limits gives
$$
     \frac1{24}\le \frac{2+4\delta}{3(m-2)}+\frac1{72}.
$$
This is impossible for $m=37$ and $\delta<1/6$.

## Reproduction

Run `python workflows/experiments/pi_three_phases.py` from the
repository root with assertions enabled. It uses the same certified
8400 digits as the seven-digit argument. For the last 27 cases it
scans all six-place windows left to right. At each carry, two masks
of 15 bits record which offset pairs always have at least one event
and which always have two. Along each path, an event sets the first
bit for every pair meeting that position, and a vacancy clears the
second. Intersect both masks over paths at a common carry. Empty path
sets pass both tests. Across phases use either three lower bounds of
one or a two and a one. Skip the whole window after each certificate.
The minimum disjoint count is 37 at $h=4$ and $E=\{0,1,6\}$.
