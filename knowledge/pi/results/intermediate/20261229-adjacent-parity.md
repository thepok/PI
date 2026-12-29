# A linear window for collisions with one adjacent pair

**Label** — proof sketch. Use fractional digits of $\pi$ in any fixed
base $b\ge2$ and number them from zero. Compare two positions by
writing a common symbol for equality, otherwise the unordered pair
of digits. A collision on $L$ consecutive rows means the comparisons
for two different unordered pairs of offsets agree on every row,
as in [fixed characteristic](20261228-fixed-characteristic.md).
Assume two of the four offsets are consecutive, even if they belong
to different pairs. Translate offsets and the row origin together
so these two offsets are $0,1$, and write the other two as $u<v$.

Consider only offsets of diameter at most $L$ with the first
observed digit at most $CL$ for fixed $C$. A collision on a
large sample cannot use a repeated offset. Indeed,
knowing either input and the comparison determines the other,
giving two equal length-$L$ words at distinct starts, contrary to
[two-shift separation](20261227-shifted-blocks.md#separation).
Suppose the four offsets are distinct. Denote their diameter by $m$
and their full digit interval by $B$, of length $L+m$. For any
fixed $C,\epsilon>0$, with $B$ starting between zero and $CL$
and $m\le L$, for all sufficiently large $L$ the following hold.

* Write $h=v-u$. If $L-m+h\ge\epsilon L$, a collision forces
  **two distinct digits with adjacent doubles in $B$**, hence at
  least four adjacent pairs there for large $L$. This includes
  $m\le(1-\epsilon)L$ and the whole symmetric case $u+v=1$. In particular on an eventual three-pair
  tail the actual binary words of disagreements for a fixed adjacent
  pair of offsets and any other pair cannot coincide at that scale.
* Put $P=u+v-1$. If $P\ne0$ and $m\le L/24$, a collision forces
  **two distinct digits whose doubles both occur in every interval
  of $24m$ digits inside $B$**.
* For $P\ne0$, a fixed digit without an adjacent double on even
  one interval of $24m$ digits must have an indicator periodic on
  **all** of $B$ with period dividing one of
  $\gcd(|P|,u)$ and $\gcd(|P|,u-1)$.

The earlier argument in fixed characteristic uses $m(m+1)/2$
rows to propagate a quadratic constraint for all six distances.
We focus here on adjacent doubles. Here the no-double
constraint is used directly, with rows linear in $m$. No such
collision is known to occur for $\pi$ at unbounded lengths.

## An integer identity inside a binary parity equation

Let $x_i$ be a word in zeros and ones with no adjacent ones. Suppose
for every $0\le n<L$, for distinct integer offsets $0,1,u,v$ with
$u<v$ (the last two may be negative), we have
$$
          x_n+x_{n+1}=|x_{n+u}-x_{n+v}|.                     \tag{1}
$$
This is equivalent to even parity on the four offsets. Put $h=v-u$.
Call a row $n$ stationary if $x_{n+u}=x_{n+v}=1$. Then
$x_n=x_{n+1}=0$ at any such row. In the interval
$$
 J=[\max(1,u-1),\,\min(L-h-2,L+u-2)]
$$
**no stationary row comes after a one in that interval**. Thus a prefix of zeros
followed by rows free of stationary pairs covers $J$.

Indeed set $W(s)=\sum_{j=0}^{h-1}x_{s+j}$ and consider
$W(n+u)$ for $0\le n\le L$. The consecutive difference is controlled
by $x_{n+u}-x_{n+v}$. At any interior one $t$ of the input
($1\le t\le L-1$), exactly two rows $t-1,t$ have nonzero
differences from this one, and their signs must be opposite since
no adjacent ones occur in either copy. These dimers are disjoint.
Thus $W(n+u)=c$ at **all zeros** $x_n=0$ in $[0,L]$, for a fixed
integer $c$, since consecutive zeros are at distance one or two.
Each one $t$ in the interior uses one marker
$$
                  p(t)\in\{t+u-1,t+u\}
$$
in the first copy and one marker in the other, at the opposite
row. The map $p$ is strictly increasing, and its images never
come from stationary rows.

If $t\in J$ is a one and a later stationary row $n$ exists in $J$,
choose the last such one before $n$. Put $p=p(t)$ and $a=n+u$.
Between $p$ and $a$ there are only stationary markers of the first
copy, if any. Indeed a nonstationary marker there would come from a
later one at a row or one place after, before $n$. Let $A$ be the
first marker after $p$, thus $A\le a$, $x_{A+h}=1$ and $W(A)=c$.
Certainly $A\ge p+2$. If $p=t+u-1$, then $p+h+1=t+v$ is a marker
in the other copy, so $A\ne p+2$ by isolation.

At least one of $W(t+1),W(t+2)$ equals $c$, since $t+1-u,t+2-u$
are in $[0,L]$ and cannot both carry ones. Therefore $[t,t+h+1]$
contains at least $c+1$ ones. They are all interior and their
strictly increasing images lie in
$$
            [p,t+h+1+u]\subseteq[p,A+h-1].
$$
But $[A,A+h-1]$ contains only $c$ markers, including $A$ which is
unavailable, and $p$ is the only one before $A$. This leaves at most
$c$ images, a contradiction.

## A period propagates even across the rows with doubles

Suppose a binary sequence satisfies the parity equation
$$
      x_n+x_{n+1}+x_{n+u}+x_{n+v}=0\pmod 2
$$
on a consecutive row interval, without isolation. Let $m$ be the
diameter of the four offsets. Extend the sequence by that recurrence
to a bilateral word, uniquely from any $m$ consecutive digits there.
Put $P=u+v-1$. If $P\ne0$, even **one** interval of $24m$ consecutive
digits in the matched word without $11$ forces period $|P|$ on
the entire extension. Here the matched word comprises the row
interval enlarged by its minimum and maximum offset on the two ends.

Indeed, inside the $24m$ interval use all $23m$ rows for which
the four positions are in the interval, reindexing at zero.
The preceding proof leaves $|J|\ge22m-3$. If the extension is not
zero, every $m$ consecutive positions contain a one by the recurrence.
Thus all but the first $m$ rows of $J$ have no stationary row.
On this remaining interval $I$, of length at least $19m$, we have
the **integer** equation
$$
                     x_n+x_{n+1}=x_{n+u}+x_{n+v}.                \tag{2}
$$

For a marker $t$ in the interior of $I$, the two maps from the
dimer argument are
$$
     U(t)=t+u-e_t,\qquad V(t)=t+v-1+e_t,\qquad e_t\in\{0,1\}.
$$
Each lists markers in their natural order, with no omission
between successive images, by (2). Let $M(i)$ be any signed
cumulative count with $M(i+1)-M(i)=x_i$. The quantities
$$
          M(n+u)-M(n),\qquad M(n+v)-M(n)
$$
have constant respective values $r,s$ at all zero sites in $I$.
For consecutive zeros at distance one this follows by (2).
For distance two each copy sees exactly one marker in the two rows.
At a marker $t$ the preceding zero $t-1$ now shows
$$
              M(U(t))-M(t)=r,\qquad M(V(t))-M(t)=s .
$$
Thus the two maps shift marker indices by fixed amounts. In
particular $U(V(t))=V(U(t))$ away from the boundary. Substituting
gives $2e_t=e_{U(t)}+e_{V(t)}$, so both terms equal $e_t$ and
the common image is $t+P$.

Conversely every marker $z$ well inside $I$ is the image by $U$
of a marker at $z-u$ or $z-u+1$, by (2) in the row $z-u$.
The same is true of $V$ with $v$ in place of $u$. Inverting first
$U$ then $V$ gives the converse implication. More precisely, for
any $t$ at distance at least $6m$ from both ends of $I$,
$x_t=x_{t+P}$. For the reverse direction $t+P$ is within $2m$ of
$t$ and the two inverse steps move at most $m$ each, leaving room
for the commutation argument. We have at least $m$ consecutive
equalities, so the parity recurrence propagates the period
throughout the extension.

The period can be reduced. Equation (2) also holds throughout
the extension, since $|P|\le2m$ and the equality is known on
a longer interval. Put $F(n)=x_n-x_{n+u}$. Substituting
$v\equiv1-u\bmod |P|$ shows $F(n)=F(n+1-u)$. If $F$ vanishes
identically, $x$ has period $\gcd(|P|,u)$. Otherwise $F$ is
$1$ or $-1$ on some whole class modulo $|1-u|$, forcing $x$
constant on the class by binarity. Now $x_{n+u}=x_n-F(n)$
propagates constancy to the other classes since $\gcd(u,1-u)=1$.
This gives period $\gcd(|P|,u-1)$.

## The actual digits

Under a collision every digit indicator satisfies the parity
equation. This follows by adding the two digit unit vectors
over $\mathbb F_2$ in each comparison. The condition is invariant
under every repartition of the four offsets.

The set $J$ contains at least $L-m-2$ rows, by considering
$u>1$, $v<0$ or $u<0<1<v$. Suppose at most one digit has a
double in $B$. Each other indicator $x$ has isolated ones there.
We show that on the same proportional subinterval all these
indicators satisfy (2). The possible last indicator then does
as well, since the sum of all indicators is one.

* If $h\le\epsilon L/4$, we have $L-m\ge3\epsilon L/4$.
  Drop the first row of $J$, calling the rest $J'$. Each such
  indicator has no stationary row after the first $h+1$ rows of $J'$. Indeed if there was a one in those rows,
  the first lemma applies. Otherwise let $t$ be the first row
  of $J'$. We have $W(t)=W(t+1)=0$, and $t-u,t+1-u$ are
  consecutive indices in $[0,L]$. One of these two input bits
  is zero, so $c=0$. But a stationary row $n$ would require
  $W(n+u)=c\ge1$. Thus (2) holds throughout a common remaining
  interval of length $\gg_\epsilon L$.
* If $h>\epsilon L/4$, put $i=\max(0,u)$ and sum over
  $[i,i+h)$. This interval fits in $[0,L)$, and
  $i,i+h,i-u,i+1-u$ all lie in $[0,L]$ since $m\le L$.
  Write $W(j+u)=c+\eta_j$ on $[0,L]$ with $|\eta_j|\le x_j$,
  using the formula at zeros and the unit change at an adjacent
  one. The number $S$ of stationary rows in $[i,i+h)$ satisfies
  $$
    2S=W(i+u)+W(i+v)-W(i)-W(i+1)
       =\eta_i+\eta_{i+h}-\eta_{i-u}-\eta_{i+1-u}\le3.
  $$
  This follows by summing (1), and the last two errors cannot
  both be nonzero. Thus each such indicator costs at most one
  row. In fact summing over the isolated indicators gives
  at most two stationary rows in total, since at each of the
  four indices the absolute errors sum to at most one.
  Discard those rows to retain a common consecutive stretch
  of length $\gg_\epsilon L$.

Taking the digit-weighted sum gives (2) on raw digits. This is
impossible by [four-shift separation](20261227-shifted-blocks.md#separation).
Indeed summing with successive weights $b^{-1},b^{-2},\ldots$
gives error at most $4b^{-\ell}$ to the nearest integer for the
product of $\pi$ and
$$
                  b^s+b^{s+1}-b^{s+u}-b^{s+v}
$$
where $s$ is the actual row start and $\ell\gg L$ the stretch
length. The multiplier is nonzero by uniqueness of base-$b$
expansions with digits zero and one, and all four exponents
are nonnegative and $O(\ell)$.

Two distinct doubles force at least four pairs here. With only
three, the only other edge could be used at most once, forcing
a proportional constant run, again impossible.

Finally when $P\ne0$, every indicator missing its double on some
$24m$ interval inside $B$ has period $|P|$ on all of $B$.
If all but at most one indicator have this period, the last has
it as well. For $m\le L/24$, this gives a repeated raw word of
length at least $L-m$ inside $B$, impossible by two-shift separation.
This proves the stated uniform conclusion.

## A long interval with errors

Fix $0<\theta<1$ and put $H=\lfloor\log_2 N\rfloor$. On rows
$[N^\theta,N)$ take four distinct nonnegative offsets of maximum
$\le N^\theta$, including two consecutive ones. Let $E$ count
the rows where the two comparisons disagree. Let $D_2$ be the
second largest among the counts of $aa$ for the $b$ digits $a$,
requiring both digits to stay in the window. Uniformly,
$$
             E+D_2=\omega(\log N).
$$
Under the [short-window estimate](20261228-mask-bases.md#a-short-digit-window)
this improves to
$$
             E+D_2\gg_{\theta,b} H^{3/2}/\log H .                      \tag{3}
$$
In particular on a three-pair tail these lower bounds hold for
the disagreement count alone. They allow comparison offsets beyond
the square-root scale of the earlier characteristic-two test.

Use complete dyadic bands $[Q,2Q)$ inside $[N^{(1+\theta)/2},N)$.
For the first version take $k$ an arbitrarily large fixed integer
and pack $\gg k$ disjoint intervals of $L=\lceil 32Q/k\rceil$ rows
per band with $N^\theta+1$ additional digits at the right of each.
Each interval and its additional digits together must contain
a failed comparison or two distinct doubled digits, by the first
assertion. All digits used in different tests are disjoint.
At least one digit per successful test differs from the globally
most frequent doubled digit. Thus the number of tests is bounded
by $E+(b-1)D_2$. Let $k$ be arbitrarily large.

For (3) take $k=\lfloor c_\theta\sqrt H/\log H\rfloor$ with small
$c_\theta>0$ so that at least half the bands satisfy the estimate.
Here $m\le N^\theta=o(Q/k)$. In the absence of a failed comparison
and two distinct doubles, the small-$h$ proof above gives (2) on
at least $L/2$ consecutive rows simultaneously for all digit
indicators. Indeed $J$ loses at most $m+2$ rows and we only need
to remove its first $h+2$ rows. Take $n=\lceil3Q/k\rceil$ and
factor $b^i$ out of the signed multiplier, where $i$ is the least
actual digit start of the four at the start of this stretch.
Then $i/k\le n\le i$, and the remaining nonzero integer has modulus
at most $4b^m\le b^{n/2}$. The error $4b^{-L/2}$ contradicts the
estimate. This gives (3) by the same count.

## Scope and finite checks

Symmetry does matter for the period assertion. For $u=-200,v=201$
take the parity sum of the indicators of zero modulo 200 and
100 modulo 201. This satisfies the four-term parity equation at
every row by the factorization into differences at 200 and 201.
On $[0,24m)$ the two progressions stay more than one place apart
and the word has neither period 200 nor period 201. For instance
100 is occupied but 300 is not, and zero is occupied but 201 is not.

Run `python workflows/experiments/pi_adjacent_parity.py` with
assertions enabled. The **experiment** exhausts all 513 offset
pairs with diameter through 20, including negative offsets.
The parity equation determines the next digit uniquely, and
its inverse determines the previous one. Thus it suffices to
start at each legal seed and stop at the first adjacent ones or
the first return. This tests 8,102,216 finite word instances
and 52,099 periodic seeds with offsets. The script also tests
a slightly enlarged inner interval and displays boundary examples.
The infinite bounds above are independent of this enumeration.

The [sparse three-pair control](20261227-sparse-subspace.md)
inherits the shift-separation argument in the first assertion.
Thus it too avoids these collisions at large scales. To apply
this test to force a fourth recurrent pair one would need a reason
for actual collisions, absent here.
