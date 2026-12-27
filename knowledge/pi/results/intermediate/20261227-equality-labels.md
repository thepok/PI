# Repeated digits at the minimum density of equality lags

**Label** — `proof sketch`. Let $d$ be a non-eventually-periodic sequence
on $b\ge2$ digits, for example the fractional digits of an irrational
number in base $b$. Write $s=b-1$. For each digit $a$ let
$$
 F_a=\{r\ge1:d_n=d_{n+r}=a\text{ for infinitely many }n\},\qquad
 F=\bigcup_a F_a,\quad f(R)=|F\cap[1,R]|.
$$
The label count at lag $r$ means the number of $a$ with $r\in F_a$.

## Counting labels as well as lags

For every positive integer $R$,
$$
 f(R)\ge\lfloor R/s\rfloor,\qquad
 \sum_a |F_a\cap[1,R]|\ge R-b+2.
 \tag{1}
$$
In fact, putting $e=s f(R)+s-1-R$, at least $f(R)-e$ of the lags
through $R$ have at least $s$ distinct labels.

Choose a recurrent length-$R$ word with two different recurrent
right extensions $p,q$. Such a word exists since otherwise, beyond
the finitely many transient length-$(R+1)$ words, the next digit
would be a deterministic function of the last $R$ digits. This gives
an eventually periodic sequence on a finite state space.

Write $A_a\subset[1,R]$ for the locations of $a$ in this word,
counted backwards from the extension. Every positive difference in
$A_a$ belongs to $F_a$. In particular $|F_a\cap[1,R]|\ge |A_a|-1$
by subtracting the first location. Moreover $A_p\subset F_p$ and
$A_q\subset F_q$. Thus the following $s$ sets, each contained in
$F\cap[1,R]$, have total size at least $R-s+1$ counting multiplicity:
$$
 (F_p\cup F_q)\cap[1,R],\qquad
 F_a\cap[1,R]\quad(a\ne p,q).
$$
Their combined deficit from $s f(R)$ is at most $e$. This proves
(1), and all but $e$ good lags belong to every one of these sets.

## What minimum density forces

If
$$
 \liminf_{R\to\infty} f(R)/R=1/s,
 \tag{2}
$$
then **every positive multiple of $s$ has at least $s$ labels**.
All $b$ digits recur. For $b=2$ these statements follow directly
from (1) and nonperiodicity. Assume $s\ge2$ below.

First we show that $s\mathbb N_{>0}\subset F$. Take $R\to\infty$
along a subsequence realizing (2). In the preceding proof choose
any $a\ne p,q$. Put $A=A_a$ and $n=|A|$. The other $s-2$ ordinary
sets of locations have size at most $f(R)+1$ each and the two
extension sets together have size at most $f(R)$. Hence
$$
 n=R/s+o(R),\qquad n-1\le m:=|(A-A)\cap\mathbb N_{>0}|
 \le f(R)=n+o(n).
$$
Subtract the minimum and divide by the gcd $d$ of the differences.
The normalized set $A'$ has minimum zero and maximum $L$.
Pass to a further subsequence where $d$ is constant, possible since
$d(n-1)\le R-1$. In particular $1\le d\le s$.

Let $B$ be the image of $A'$ modulo $L$. It has $n-1$ elements and
generates the cyclic group. The $2m+1$ signed differences lose at
least $n$ elements on reduction modulo $L$. Indeed $-L,0,L$
coincide, and for each interior element $x$ the differences $x,x-L$
coincide. Thus
$$
 |B-B|\le 2m+1-n=n+o(n).
$$
If $B-B$ were a proper subset, the
[elementary sumset bound](20261227-strict-comparisons.md#sumset-growth)
with $Z=B$ and step set $-B$ would give $|B-B|\ge3|B|/2$.
Consequently $L\le n+o(n)$ and $A'$ omits only $o(n)$ integers in
$[0,L]$. For every fixed positive $j$, the sets $A'$ and $A'+j$
intersect eventually by counting inside $[0,L+j]$. Thus $jd\in F$.
All multiples of $d$ belong to $F$, and (2) forces $d=s$.

All $b$ digits must recur. Otherwise (1) with the smaller recurrent
alphabet on a tail gives a strictly larger lower density. It remains
to establish the stated label count at **each** multiple of $s$.

## A criterion using three positions in each residue

Fix a positive lag $r$. Suppose there are $s$ offsets $a_1,\ldots,a_s$
such that the triples
$$
 \{a_j,a_j+r,a_j+2r\}\qquad(1\le j\le s)
$$
are disjoint, and every distance between two different triples
lies outside $F$. Then $r$ has at least $s$ labels.

Indeed translate the pattern by any sufficiently late start.
The triples use disjoint sets of digits, so all but at most one
triple are constant. If fewer than $s$ labels recur at $r$, then
exactly $s-1$ constant triples use those labels. The remaining
triple has only two digits available, and neither can repeat at
lag $r$ at late starts. It must alternate. Thus the first and last
digits agree in every triple, giving eventual period $2r$.

For $r$ a multiple of $s$ and $R\ge2r$ write
$E=f(R)-\lfloor R/s\rfloor$, now the number of nonmultiples in
$F\cap[1,R]$. Choose the offsets in $[0,R-2r]$, one per residue
modulo $s$. This is possible whenever
$$
 \left\lfloor\frac{R-2r+1}{s}\right\rfloor>10(s-1)E.
 \tag{3}
$$
Indeed all distances between different triples are nonmultiples.
For each previously chosen $a$ and each forbidden nonmultiple $u$
there are at most ten excluded choices $a+kr\pm u$ with $|k|\le2$.
Along the subsequence in (2), $E=o(R)$, so (3) holds for every
fixed multiple $r$ eventually. This completes the proof of (2)'s
consequences.

## When the integer lower bound is attained

If $f(R)=\lfloor R/s\rfloor$ at arbitrarily large $R$, then $F$
is **exactly** the positive multiples of $s$, since any additional
lag would persist at all larger cutoffs. Conversely this description
of $F$ implies equality at every cutoff.

Equivalently, in every recurrent finite word all occurrences of
each digit are confined to one residue class modulo $s$. For the
reverse implication, any recurrent equality at lag $r$ occurs in
some recurrent word of length $r+1$ by the finite alphabet. This
gives $F\subseteq s\mathbb N_{>0}$, and (1) supplies the reverse
inclusion. Hence in every recurrent word of length at least $s$,
all but at most one residue class have constant digits and the
remaining class uses at most two digits. This conclusion concerns
each recurrent word separately. It does not fix a single assignment
of digits to residue classes along the entire tail.

The minimum is attainable in all bases. Cycle through $s$ different
digits and replace one fixed phase by the spare digit on cycles
numbered $j^2$ for $j=1,2,\ldots$. The spare digit has unbounded
successive gaps tending to infinity. Thus the sequence is not
eventually periodic and each multiple of $s$ has exactly $s$
labels, while no other lag has an equality. For $s\ge2$ precisely
$s+2=b+1$ adjacent pairs recur, the original cycle edges and the
two edges using the spare digit. In decimal this is eleven pairs.
More generally (2) already forces at least $b+1$ recurrent adjacent
pairs, since all $b$ digits recur and one outgoing edge at every
digit would give eventual periodicity.

## Finite version at the packed scale

**Label** — `proof sketch`, under the
[common-multiplier input](20261227-common-multiplier.md).
Put $X=N/(R+1)$ and $I=[\lceil\sqrt{N(R+1)}\rceil,N)$.
For sufficiently large $X$, take $B\gg G(X)$ disjoint packed
intervals of starts with affine span through width $R+1$ and
windows contained in $I$, discarding the at most one interval
meeting $[N-R,N)$ as in the [equality-lag argument](20261227-equality-lags.md#proof). Here
$G(X)=(\log X)^{3/2}/\log\log X$.
Declare an equality label frequent at lag $r\le R$ if there are at
least
$$
 \tau=\frac{B}{2(9\binom{s}{2}+2sb)}
$$
such pairs with both endpoints in $I$. Let $F^*$ denote lags with
at least $\tau$ equalities in total, pooling the digits.

The argument using $s$ triples applies
to offsets in $[0,R]$ if every cross-triple distance lies outside
$F^*$. More precisely $r$ must have at least $s$ frequent labels.
Otherwise discard starts producing equality on a cross-triple pair,
or producing an infrequent equality label on either adjacent step
of any triple. Each fixed offset pair translates distinct starts to
distinct witnesses. There are at most $9\binom{s}{2}$ cross-triple
pairs and $2sb$ step and digit choices. Fewer than $B$ starts
are discarded. One packed interval therefore has none discarded,
and every window in it has equal digits at offsets $a_1,a_1+2r$,
contradicting affine span. In particular (3) again suffices for a
multiple $r$ with $2r\le R$, using for $E$ the number of
nonmultiples of $s$ in $F^*$.

## The full label count at the packed scale

For any real threshold $t>0$, let $L(t)$ count the pairs $(a,r)$
of a digit and a lag through $R$ with at least $t$ witnesses in $I$.
For each fixed $b$ there is $c_b>0$ such that in the packing with
$X=N/(R+1)$ sufficiently large,
$$
 L(c_b B)\ge R-b+2 .
 \tag{4}
$$
Thus the full labelled count in (1) holds at a threshold of order
$G(X)$ even for arbitrary sublinear lag ranges. More generally,
simultaneously for all positive integers $q,H$ with $qH\le R$,
at least $H-b+2$ distinct digit and lag pairs have $c_b B$
witnesses with the lag in $\{q,2q,\ldots,Hq\}$. No numerical
value of $c_b$ is extracted here.

We prove a finite assertion. Let $S_a\subseteq[1,R]$ be sets of
allowed equality lags, one per digit, with
$\sum_a |S_a|\le R-b+1$. In a word of length $3R+1$ call a pair
bad if both digits equal $a$ and their positive distance is at most
$R$ but outside $S_a$. There is $\delta_b>0$ such that either
the word has period $R+1$ or it has at least $\delta_b R$ bad pairs.

Suppose otherwise. With no bad pairs all length-$(R+1)$ windows
have the same digit counts, since each count is at most $|S_a|+1$
and these capacities sum to at most $R+1$. Sliding one step gives
period $R+1$. Hence a counterexample sequence must have $R\to\infty$,
with $o(R)$ bad pairs. Mark both endpoints of all such pairs.
Every length-$(R+1)$ window contains between $|S_a|+1-o(R)$ and
$|S_a|+1$ unmarked copies of $a$. Indeed their differences are
allowed, and the total lost capacity is at most the number of marked
positions. All error estimates here are uniform over the windows.

Pass to a subsequence with $|S_a|/R\to\alpha_a$ for each digit,
so $\sum_a\alpha_a=1$. Fix $a$ with $\alpha_a>0$. Its unmarked
locations in each window form a set of size $n=\alpha_a R+o(R)$
with at most $n+o(R)$ positive differences. The reduction modulo
the normalized diameter in the proof of (2) shows that the set lies
in a progression of bounded positive step $d$, from its first point
to its last, with only $o(R)$ holes. Indeed the step is the gcd
of its differences and the normalized diameter is at most
$2|S_a|+1-n$. Consecutive windows give the same step. Their common
unmarked locations lose at most one point from either window, so
contain a pair of consecutive progression points in each description.
The gcd of their differences is therefore the step in both.
The residue also agrees. Write $d_a$ for the common step, constant
after a further subsequence.

In fact $d_a\alpha_a=1$. Take an unmarked $a$ at some $i\in[0,R]$.
In $[i,i+R]$ the last unmarked $a$ lies at
$j=i+d_a\alpha_a R+o(R)$. If $d_a\alpha_a<1$, the window
$[j,j+R]$ starts with another progression of the same asymptotic
length, missing only $o(R)$ points. It would contain an unmarked
$a$ strictly after $j$ and at most $i+R$, a contradiction.
Both windows fit since $j\le2R$. The opposite inequality is
impossible by the window length.

Thus every length-$(R+1)$ window has unmarked $a$ at all but
$o(R)$ sites of its residue class modulo $d_a$. The classes for
positive $\alpha_a$ are disjoint, since an intersection would have
positive density. They cover the integers, by periodicity and
$\sum 1/d_a=1$. Every multiple of $d_a$ through $R$ lies in $S_a$:
for such a multiple $r$ compare the classes in $[0,R]$ and $[r,r+R]$,
where all but $o(R)$ of the candidate pairs are unmarked copies of $a$.

If there are $q$ such classes, then
$$
 R-b+1\ \ge\ \sum_a |S_a|
 \ \ge\ \sum_{\alpha_a>0}\lfloor R/d_a\rfloor
 \ \ge\ R-q+1 .
$$
The last inequality follows since the sum of the fractional parts is
an integer less than $q$. Hence $q=b$ and each $S_a$ is exactly the
set of multiples of $d_a$ through $R$. A copy of $a$ anywhere outside
its class would make a bad pair with every unmarked $a$ in any
length-$(R+1)$ window containing it, contradicting $o(R)$ bad pairs.
The word now respects the classes everywhere, so it has no bad pairs
and has period $R+1$. This proves the finite assertion.

To apply it, take the $S_a$ to be the frequent lags for each digit
at threshold $c_bB$ with $c_b=\delta_b/(2b)$. If (4) failed, the
total number of bad pairs in $I$ would be at most $\delta_b BR/2$.
Each packed interval has length $24U$ and excludes period $R+1$
on every internal block of length $8U$, since $R+1\le K$.
Consequently some length-$(3R+1)$ subword of that interval has no
period $R+1$: take any internal disagreement at that lag and fit
the subword around it. Each such subword supplies at least $\delta_b R$
bad pairs. These charges are disjoint, giving the contradiction.

For the progression version take $S_a\subseteq[1,H]$ to be the
indices $j$ of frequent equalities at lag $qj$ for digit $a$.
In the first $8U$ starts of each packed interval there is a
disagreement at lag $q(H+1)\le2R\le K$. Starting at its first
endpoint read $3H+1$ digits with step $q$, still inside the packed
interval since $8U+3qH<24U$. This sampled word has no period $H+1$.
Now apply the same finite assertion with $H$ in place of $R$,
and again the charges in the original sequence are disjoint.

No minimum-density hypothesis is established for $\pi$.
For example a three-pair tail can have an equality at every lag,
so (1) alone does not force a fourth recurrent adjacent pair.
