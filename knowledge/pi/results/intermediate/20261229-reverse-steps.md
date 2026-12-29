# Counting steps in the reverse direction

**Label** — proof sketch. Suppose only three adjacent pairs occur
in the digits of $\pi$ in $[N^\theta,N)$, for a fixed base and
$0<\theta<1$. Use the local relabeling of
[ordered pairs](20261229-ordered-pairs.md). With the
[short-window estimate](20261228-mask-bases.md#a-short-digit-window),
each of $ABC,ACB$ occurs in arithmetic progression with
$$
              \gg (\log N)^{3/2}/(\log\log N)^2
$$
distinct steps at least $N^\theta$, for all sufficiently large $N$.
The starts and six digits used are in the stated window.
There is no spacing requirement between steps. The
[forward count](20261229-forward-steps.md) is larger and includes
such spacing. Here the progression must leave room on the left.
We find a short dense set on a single good scale and reflect copies
down to smaller scales using one fresh marker per reflection.

## One good band with few exceptional steps

Fix either order. Work in the original coordinates and read
towards smaller indices. Write $H=\lfloor\log_2 N\rfloor$,
$h=\lfloor c\sqrt H/\log H\rfloor$ with $c>0$ small,
$T=\lceil 20\log_2 H\rceil$, $D=\lceil N^\theta\rceil$.
Let $F$ consist of all successful steps at least $D$ for that
order. Suppose along a sequence $|F|=o(Hh/T)$, in particular
$|F|\le H^2$. By reversal the extrapolation rule of
[forward steps](20261229-forward-steps.md) takes the form
$$
 x>y,\quad x-y\ge D+2,\quad x-y+\sigma\notin F
       \quad\Longrightarrow\quad
 2y-x+e\text{ is a marker for some } e\in\{-\sigma,-2\sigma\},       \tag{1}
$$
where $x,y$ are markers, $\sigma=1$ for $ABC$ and $-1$ for $ACB$.
All applications have ample margins. The local dense-region argument
there applies since $|F|=o(D)$. Well inside the window with
right endpoint $w\gg N^\beta$ there is no interval of $KD$ digits with a marker
in every eleven consecutive digits, for sufficiently large fixed $K$.

Fix $\theta<\beta<\lambda<\mu<\nu<1$. There are $\gg H$ dyadic
bands $[P,2P)$ inside $[N^\mu,N^\nu)$ on which every
$\lceil3P/h\rceil$ consecutive digits contain a marker, by the
short-window estimate as in ordered pairs. Set $V=P/(100T)$.
For any sufficiently small **fixed** $\tau>0$ one of these bands
satisfies
$$
              |F\cap[\tau V,10 V]|=o(h/T).                       \tag{2}
$$
Indeed each step is counted only $O_\tau(1)$ times over the
bands. Fix such a band, choosing $\tau$ as specified next.

## A supply of markers within a short interval

Start with a marker near $1.7P$. Grow a set $Y$ towards smaller
indices, with midpoint $u$ of its extreme elements. Take a small
set $X$ in $[u+V,u+2V]$ as in
[ordered pairs](20261229-ordered-pairs.md#producing-a-region-of-bounded-marker-gaps).
It has diameter between 41 and 202, and maximum gap at most ten.
Use all the cross pairs $x\in X,y\in Y$ in (1) to replace $Y$
by the outputs, one per distinct nominal position. Until the
diameter first reaches $W=H^{12}$, each such operation at least
doubles the diameter and adds 40, with maximum gap at most eleven.
The diameter at stopping is at most $2W+203$. Fewer than $T$
operations suffice. The midpoint moves by at most $3V$ each time.

The finite small-set construction uses only a fixed subdivision
depth, with initial choices from intervals of fixed positive
fractional sizes in the placement interval. All internal tests
have distances bounded below by a fixed positive fraction of $V$
and at most $2V$. Choose $\tau$ below half that lower fraction.
Each initial choice has $\gg h/T$ options separated by much more
than $W$. Choose independently and uniformly. Each internal test
has step given by one of boundedly many integer affine forms with
a nonzero coefficient, as in the forward proof. Each final candidate
location also has coefficient sum one. For each step counted in (2),
a conflict with **any** member of $Y$ excludes an interval of
length at most $W$ for that final location. Conditioning on the
other initial choices, each such interval or individual forbidden
step removes at most one option in a variable with nonzero
coefficient. A union bound using (2) gives the construction.

## Moving this supply to a prescribed smaller scale

Let $S$ be the resulting markers and $s$ their midpoint.
For any center $v$ between $N^\beta$ and $4N^\lambda$, and
any fixed $0<\eta<1/10$, we can place a set near $v$ as follows.

* Its center parameter $p$ satisfies $|p-v|\le\eta v$.
* Apart from at most $O(H^3)$ deletions, it is the image of
  $S$ under $x\mapsto p\pm(x-s)$ with individual errors $O(H)$.
  The sign is common.

Move the current center $q$ down by a factor between $0.6$ and
$0.7$ until it first lies in $[2v,4v]$. For each move take a
single fresh marker $y$ with $2y-q$ in the desired range.
Such a marker exists by two-shift separation on proportional
intervals, since a marker-free interval is constant. For the
last move ask that $2y-q\in[v-\eta v,v+\eta v]$. At each move
use all current points as $x$ in (1), losing at most $|F|$
distinct points, and set $q'=2y-q$. The map is injective on
survivors because their spacing is at least two by isolation,
whereas the two errors at one step differ by one.
The number of moves is $O(H)$ and the spacing from the chosen
$y$ is always a positive fraction of the current scale.
In particular every point of $[p-W/3,p+W/3]$ is within $H^4$
of a marker for large $H$. Outside $O(H^3)$ intervals of radius
12 around the ideal images of the deleted points, the distance
bound improves to $O(H)$ by the original gap bound.

## Amplification with a coarse gap bound

Start with such a copy near $2N^\lambda$. Maintain an interval
of radius $R$, initially $W/4$, about $u$ in which each point
is within $H^4$ of a marker. Fix a small constant $\epsilon>0$
and a much smaller $\eta>0$. Obtain another copy centered at
$p$ with $(1+\epsilon)u\le p\le(1+2\epsilon)u$ using the previous
construction. We can replace the interval by one centered at
$2u-p$ with radius $2R$, until the radius reaches
$$
                         L=D H^{10}.
$$
Indeed, for any target $t$ in the new interval let $y_0=(p+t)/2$,
which lies in the old interval. Within $W/10$ on one side of $y_0$
inside the old interval we can choose $\gg W/H^4$ markers $y$
with mutual spacing at least $5H^4$, by the distance bound.
The nominal locations $2y-t$ are inside $[p-W/3,p+W/3]$.
Only $O(H^3)$ of these can be affected by the deleted points.
For each other one choose a marker $x=2y-t+O(H)$ from the copy.
Then $x-y+\sigma=y-t+O(H)$ are distinct, so at most $|F|$
choices fail. Equation (1) gives a marker within $O(H)$ of $t$.
All separations used in (1) are at least $\epsilon u/2$.
There are at most $H+2$ moves. Taking $\epsilon$ so small that
$(1-2\epsilon)^{H+2}N^\lambda>2N^\beta$ for large $N$
ensures room, since $L=o(N^\beta)$.

## From coarse to bounded gaps

Inside the resulting interval of radius at least $L$ start a new
singleton near its center. Repeat the small-set growth from the
first construction until reaching diameter $KD$. This time use
placement distances between $V'=L/(100H)$ and $2V'$.
Every fixed fractional subinterval of a placement interval has
$\gg H^9$ marker choices with mutual distance above $2KD$,
since the available distance bound $H^4$ is $o(D)$.
The same affine-form argument works with the whole list $F$,
of size at most $H^2$. All internal distances exceed $D+2$,
and at most $H+2$ moves are needed. The resulting dense interval
contradicts the obstruction. For clarity, take its right endpoint $w$ in original coordinates.
Use the Roth and extension argument of forward steps in the
reversed coordinates with $E=\varnothing$, stopping when the
extended length first reaches $w/3$. All tests stay above $w/2$
and inside the original window, since $w\gg N^\beta$ and
$w=O(N^\lambda)$. Each extension has at most one $A$ start.
The last extension alone has length $\gg w$, giving a proportional
alternating interval. This contradicts two-shift separation and
finishes the proof.
