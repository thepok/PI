# Six simultaneous marker positions in a seven-digit alternative

**Label — proof sketch.** Use the [fixed phases](20261229-fixed-phases.md)
hypotheses and one-based fractional indices. Consider the decimal
three-pair alternative with loop 9 and isolated digit 6 in $\pi$.
Let $A$ be the positions of 6 after a fixed cutoff $L$, with all
positive differences distinct. Write $J=J(X)=|A\cap[1,X]|$.
If $\pi^2$ has only seven recurrent digits, 9 is absent on a tail
and the following are necessary.

* With $U(X)$ the count of pairs $a<b$ of markers with $a+b\le X$, the numbers of occurrences of 1, of 8 and of the word
  18 through $X$ in $\pi^2$ are each $U(X)+O(J)$. The five pairs
  $00,01,18,80,81$ account for all but $O(J)$ positions. Here
  $U(X)\gg J^2$.
* Put $m=1599090$ from the [weighted tests](20261229-weighted-slots.md).
  There is a fixed $B$ such that, for all but at most
  $(12/m)J+O(1)$ markers $n\le X$, there are at least
  $\lfloor m/4\rfloor$ **different nonzero** integers $\delta$,
  $|\delta|\le B$, with the following property. There are six
  distinct marker positions $a,b,c,n,n',t$, all at most $X$
  except possibly $t$, satisfying
  $$
           n=b+a-i,\qquad n'=b+c-j,\qquad
           t=n+c+\delta=n+n'-b+j+\delta,\qquad |i-j|=1.                  \tag{1}
  $$
  Here $i,j$ are the two labels of a single actual test, in either
  order. The top marker $t$ exceeds both $n,n'$.
  The two intermediate sums $n+c$ and $n'+a$ are consecutive.
  The marker $c$ and the top $t$ are different across the selected
  configurations at a fixed $n$, and $t\le 2X+2$.

Thus one cannot satisfy the remaining loop-nine, jump-minus-three
alternative by using only individual shifted doublings. For example
if each bounded set of shifts gives $o(J)$ configurations (1) with
$n,n'\le X$ along some growing sequence, at least eight digits
recur in the square. No assertion is made for an arbitrary jump,
or for $\pi$ having more than three pairs.

## The sign at a pair of occupied sums

Write $\pi=u-3\sum_{a\in A}10^{-a}$ where
$u=10^{-L}(\lfloor10^L\pi\rfloor+1)$. Write $z_s$ for the
indicator of an off-diagonal sum and $w_s$ for that of a diagonal.
These are disjoint by distinct differences. The uncarried square
coefficient beyond $2L$ is
$$
       R_s=18z_s+9w_s-6u10^L \mathbf1_{s-L\in A}.
$$
The carry $e_s=\lfloor\sum_{v>s}R_v10^{s-v}\rfloor$ is at most
one, since every coefficient is at most 18 and equality throughout
the future is impossible. The digit $y_s$ is
$(R_s+e_s)\bmod10$. In particular
$$
          z_s=z_{s+1}=1\ \Longrightarrow\
                      A\cap[s-L,s+2]\ne\varnothing             \tag{2}
$$
for all large $s$. Otherwise $R_s=18$ and the carry before flooring
is at least $1.8-6u\sum_{k\ge3}10^{-k}>1$, so $y_s=9$.

Outside fixed neighborhoods of $A$ and $2A=\{2a:a\in A\}$ we have
$e_s\in\{-1,0,1\}$, by the same tail bound. A negative carry there
requires $z_{s+1}=0,e_{s+1}=-1$ by the recurrence, giving $y_{s+1}=9$.
Enlarge the neighborhoods by two places to get $e_s=z_{s+1}$
and $y_s=8z_s+z_{s+1}$ everywhere else, using (2). The neighborhoods
cost $O(J)$, proving the counts. Indeed $U(X)\ge\binom{J(X/2)}2$
and $J(X/2)\gg J(X)$ by the shifted-double inequality from
[fixed phases](20261229-fixed-phases.md#the-price-of-seven-digits).

## Using the two slots as a pair

The possible omissions here are 259, 269 and 369, all including 9. In the first eight
million fractional digits of $\{-6\pi\}$, greedy disjoint matches for
a missing digit followed by a digit at most 7 have respective counts
1599747, 1600947 and 1599090. These are the $h=-3,p=0$ checks in
the linked script. Use $m$ disjoint tests with labels $k,k+1$ from the linked
weighted check for the omitted triple. Let $K$ bound the labels.
For every sufficiently late marker $n\le X$, in each test choose a
representation $n+i=a+b$ by earlier markers, preferring distinct
ones. Here use the [fixed-offset compactness argument](20261229-marker-alphabets.md#fewer-phases)
for the reference test with nonnegative carries bounded by two,
as in [fixed phases](20261229-fixed-phases.md#tests-at-one-marker).
If neither sum were present, the carry into the missing digit
would be at most $\lfloor(7+2)/10\rfloor=0$, a contradiction.
Mark a slot at each summand with label $i$, just once for
a diagonal. Distinct positive differences imply that for fixed $b,i$
there is at most one such representation, since $n-a=b-i>0$.
There are at most $J$ diagonal losses over all tests, since each
child has at most one possible diagonal at these fixed offsets once
the gaps diverge. Thus among the $2mJ$ slots, at most $J+O(1)$
are unmarked.

An off-diagonal test at child $n$ gives two directed choices,
according to which of $a,b$ is called $b$. Look at the other label
$j$ of this same test at $b$. If its slot is marked it gives
$n'+j=b+c$. We lose at most $2J+O(1)$ directed choices to initial
diagonals, $J+O(1)$ to missing other slots and $J+O(1)$ to their
being diagonal, since a slot has only one mate. We can ignore a
fixed initial segment of all participants at cost $O(1)$ by slot
uniqueness and gap divergence.

Now $n+c$ and $n'+a$ are consecutive. We may lose at most
$8J+O(1)$ further choices to one sum being diagonal. In fact there
are at most $2J$ consecutive pairs involving a diagonal, since
all four summands are at most $X$. For each pair, the two unordered
representations are unique. There are at most four assignments to
the roles $n,c,n',a$ when one representation is diagonal, allowing
either orientation. Each assignment determines at most one $b$,
since $b=n-a+i$ and the gaps at large $b$ exceed $K$. This also
determines $i,j$. Other coincidences cannot occur since $n,n'$
are strictly later than their respective parents, $a,c$ cannot be
consecutive, and $n,n'$ cannot be consecutive.

Consequently all but at most $12J+O(1)$ of the $2mJ$ choices
give five distinct markers. Outside a set of at most
$(12/m)J+O(1)$ markers $n$, at least $m$ choices survive.
For each fixed $n,c$ there are at most two choices for $n'+a$
and at most two orientations for each. Once $a$ is known,
$b=n-a+i$ is determined by the gap bound. This leaves
$\lceil m/4\rceil$ different $c$.

Apply (2) to the two consecutive sums. It supplies $t\in A$
within $L+3$ of $n+c$, hence beyond all five previous markers
by divergence of the gaps and the bounded offsets. Put
$\delta=t-n-c$, of absolute value at most $B=L+3$.
For fixed $n$, different $c$ give different $t$ by gap divergence,
and distinct $\delta$ because $t-c=n+\delta>0$ determines
$t,c$ uniquely. Discard at most one with $\delta=0$, leaving
$\lfloor m/4\rfloor$ since $m\equiv2\bmod4$. In fact $j+\delta$
cannot vanish either, as $t+b=n+n'$ would violate uniqueness of
unordered sums.
