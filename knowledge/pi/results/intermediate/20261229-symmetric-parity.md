# The sharp isolation threshold for symmetric parity

**Label** — proof sketch, with a finite check for small parameters.
Write $a\ge1$, $b=a+1$, $m=a+b$ and $H=ab$. All indices below are
integers. For a bilateral binary word suppose
$$
     x_n+x_{n+1}=x_{n-a}+x_{n+b}\pmod 2 \qquad(n\in\mathbb Z).       \tag{1}
$$
Call an interval clean if its digits have no adjacent ones. Call (1)
signed if the same equality holds over the integers at every row.

Among solutions which are **not** signed, the maximum length $M(a)$
of a clean interval, measured in digits, is
$$
  M(1)=4,\qquad M(a)=4a+2\ (2\le a\le5),\qquad
  M(a)=H-2a-1\ (a\ge6).
$$
Thus $H-2a$ consecutive clean digits suffice for $a\ge6$.
They force period $a$ or $b$ everywhere, even through parts of the
word for which no isolation was assumed. The quadratic size is needed
for this propagation across an arbitrary parity word.

A finite sample of $L\ge1$ consecutive rows of (1) determines a
unique bilateral solution agreeing with the matched word of $L+m$
digits from the first row minus $a$ to the last row plus $b$.
Indeed the translated offsets are $0,a,b,m$ and either end of the
recurrence is invertible. One may start from any $m$ consecutive
digits of the matched word and fill in both directions. All the
bounds therefore apply to a clean subinterval of the matched word,
without requiring the full sample to be clean.

## The two sets of changes and the possible periods

Use $\oplus$ for addition modulo two. Write
$$
 D_n=x_n\oplus x_{n-a}=x_{n+1}\oplus x_{n+b},\qquad
 E_n=x_n\oplus x_{n+b}=x_{n+1}\oplus x_{n-a}.
$$
By these identities $D$ has period $b$ and $E$ has period $a$.
Use $d,e$ for the numbers of ones in those respective periods.
Summing the changes in steps of $a$ and then separately in steps
of $b$ shows by coprimality that
$$
       x_{n+H}\oplus x_n=d\bmod2=e\bmod2 .
$$
In particular $2H$ is always a period. If $d=0$ or $e=0$ the
word has period $a$ or $b$, respectively, so (1) is signed.
Conversely if both are positive, the Chinese remainder theorem
gives a row with $D_n=E_n=1$. The middle pair then has equal digits
and the two outer digits are their complements. This violates signed
equality. Thus the signed solutions are exactly those with period
$a$ or $b$.

For completeness the possible least periods in the even case are
$pq$ with $p\mid a,\ q\mid b$. Indeed $x$ has period $H$ and every
divisor has that form. Each is realized by the XOR of indicators of
multiples of $p$ and of $q$. A period must change both indicators
by the same constant under XOR, by coprimality. The constant cannot
be one since one period is odd, so it preserves each indicator.
In the odd case let $p,q$ be the least periods of $E,D$.
Then $a/p,b/q$ are odd. Every period of $x$ is divisible by $pq$.
Since $x_n\oplus x_{n+1}=D_n\oplus E_n$, the difference under a
shift by $pq$ is constant modulo two, and it must be one since the
shift by $H$ complements $x$. The least period is thus $2pq$.
All such choices occur. Take $E,D$ to be the indicators of
multiples of $p,q$ and solve $x_n\oplus x_{n+1}=D_n\oplus E_n$.
Summing over $n-a,\ldots,n-1$ gives $e\oplus d\oplus D_n=D_n$
with counts reduced modulo two, and summing over $n,\ldots,n+b-1$
gives $E_n$. This checks the defining identities and (1).

## Upper bound for $a\ge9$

Suppose $d,e>0$ and take $H-2a$ consecutive clean digits. Their
internal edges $n,n+1$ have starts in an interval $C$ of length
$H-2a-1$. The missing residues modulo $H$ form one arc $R$ of
$2a+1$ consecutive starts.

On a fixed progression $E_n=1$ of step $a$, at every $n\in C$
we have $x_n\le 1-x_{n+1}=x_{n-a}$, strictly if $D_n=1$.
Thus at most one start of that progression in $C$ has $D_n=1$.
On a progression $D_n=1$ of step $b$ we similarly have
$x_n\le 1-x_{n+1}=x_{n+b}$, strictly if $E_n=1$, again allowing
at most one strict step. Each progression here is one active
residue class, and its intersection with $C$ consists of consecutive
steps. Over a full period $H$ an active $E$ class meets $d$ active
$D$ classes and conversely. The arc $R$ contains at most three
positions of any class modulo $a$ and at most two modulo $b$.
Hence
$$
                         d\le4,\qquad e\le3.
$$

### Odd counts

First $d=e=3$ is impossible. Each active $D$ class must have two
intersections in $R$. Unwrap $R$ as an integer interval. These two
starts are spaced by $b$ and the earlier lies in the first
$2a+1-b=a$ positions. The three earlier starts therefore give three
distinct residues $S$ modulo $a$. The later ones give $S+1$.
Their union has at least four elements since translation by one
cannot preserve a nonempty proper subset. This contradicts $e=3$.

There remains a singleton support in at least one of the two periods.
Take the other periodic word (either one if both are singletons).
It has a maximal cyclic run of ones of odd length $t\le3$ because
its total number of ones is odd and smaller than its period.
Every repeated copy of this run with both flanking zeros inside
$C$ must see a one of the singleton word somewhere in those $t+2$
positions. Otherwise $x_n\oplus x_{n+1}=D_n\oplus E_n$ has this
odd run bracketed by zeros there. Both zero edges would be $00$
by cleanliness, impossible after an odd number of flips.

The possible integer starts of such a run range over
$|C|-t-1$ places before imposing its residue. There are therefore
at least
$$
       \left\lfloor\frac{H-2a-5}{a+1}\right\rfloor=a-3\ge6
$$
copies. Their starts are distinct modulo the singleton period by
coprimality and the length $<H$. Only $t+2\le5$ residues could
see that singleton on the required positions, a contradiction.

### Even counts

We have $e=2$. If $d=4$, each of the two active $E$ classes needs
three intersections in $R$. Only the residue of the first position
of $R$ occurs three times modulo $a$. Hence $d=2$ as well.

Integrate $E$ and $D$ separately modulo two, obtaining periods
$a,b$ with $A_n\oplus A_{n+1}=E_n$, $B_n\oplus B_{n+1}=D_n$.
These cyclic words exist since both change counts are even.
Adjust one constant so $x_n=A_n\oplus B_n$. Each period has one
cyclic run of ones and one of zeros. Complement both words if
necessary so $A$ has a zero run of length at least $a/2$.
If $B$ has an edge $11$, that fixed residue modulo $b$ combines
with every $00$ edge of $A$ to give $11$ in $x$. There are more
than two such edges, all of which would have to lie in $R$,
impossible. Thus $B$ has a single one. Its $b-2$ zero edges likewise
rule out any $11$ edge of $A$, since $R$ contains at most three
starts of a given class modulo $a$. Both words are singletons.
By the Chinese remainder theorem their XOR is a translate of
the example below, which cannot have the assumed clean length.

## Examples and the small cases

For $a\ge6$ take
$$
          x_n=\mathbf1_{a\mid n}\oplus\mathbf1_{b\mid n}.
$$
Each summand satisfies (1). At $n=0$ the two middle digits are zero
and both outer digits are one. In one period the only adjacent
pairs $11$ start at $a$ and $H-b$. Indeed the two ones must come
from different summands and these are the two Chinese remainder
solutions. Both really occur. Between successive bad starts $i<j$
one can keep digits $i+1,\ldots,j$ inclusive, of length $j-i$.
The two lengths here are $H-a-b=H-2a-1$ and $a+b$. The former
is the larger for $a\ge6$, proving sharpness in that range.

Even forbidding many short distances does not reduce the leading
constant. For $1\le q<a$ the interval
$[qa+1,H-qa-1]$ (when nonempty) has no two ones at any distance
$1,\ldots,q$. For distance $j$ the only possible pairs modulo
$H$ are $(ja,jb)$ and $(H-jb,H-ja)$, again by coprimality.
Neither lies inside that interval. Taking $q\to\infty$ with
$q=o(a)$ leaves $(1-o(1))H$ digits. Also the same bilateral word
passes all symmetric parity tests obtained by replacing $a$ by
$a+kH$ and $b$ by $b+kH$ for $k\ge0$, with the same signed failure.

For $1\le a\le8$ the following exhaustive check gives the maxima
$4,10,14,18,22,29,41,55$ in order. It extends every initial word,
retains exactly the nonsigned cases by the period criterion, and
checks the cyclic gaps between bad starts over the full $2H$ period.
The last $m$ appended digits allow the shifted comparisons without
index wrapping.

~~~python
from itertools import product
for a in range(1, 9):
    b = a + 1
    H = a * b
    best = 0
    for init in product(range(2), repeat=a+b):
        x = list(init)
        for k in range(2*H):
            x.append(x[k] ^ x[k+a] ^ x[k+b])
        if any(all(x[k] == x[k+s] for k in range(2*H))
               for s in (a, b)):
            continue
        bad = [k for k in range(2*H) if x[k] and x[k+1]]
        assert bad
        best = max(best, max(v-u for u, v in
                             zip(bad, bad[1:] + [bad[0]+2*H])))
    print(a, best)
~~~

## Conditional application to comparisons on π

Use the [fixed-characteristic comparison](20261228-fixed-characteristic.md#the-binary-comparison-test)
in any fixed base. Number fractional digits from zero. On $L=7T$
rows starting at $T$ for $T$ sufficiently large, partition
$\{0,a,b,m\}$ into two pairs. Compare the digits at each pair,
reporting one common symbol for equality and otherwise the
unordered pair of unequal digits. Suppose the two reports agree
on every row and
$$
                         L+m\ge M(a)+1 .
$$
Then **two fixed distinct digits each occur doubled in every
$M(a)+1$ consecutive digits** of the matched word
$[T,T+L+m)$. Equivalently for $a\ge6$ the length hypothesis is
$L\ge H-4a-1$. This improves the generic quadratic length for
these symmetric offsets, regardless of which partition is used.

Indeed every digit indicator on the matched word satisfies (1)
with its row index shifted by $a$. The length hypothesis gives
$m=O(\sqrt L)$, so the real signed relation on the base digits
themselves cannot hold on all rows, by the recurrence exclusion of
the linked note. Explicitly the relation would give
$\|B^T(1-B^a)(1-B^b)\pi\|\le4B^{-L}$ in base $B$, contradicting
the cited irrationality bound for denominators at most $B^{T+m}$.
On a violating row at least two indicators have nonzero integer
discrepancy between the two middle and two outer positions, since
those discrepancies sum to zero. Their bilateral extensions are
therefore nonsigned. Apply the clean-interval bound to each.
More generally for $T=O(L)$ with $L$ large, use
[four-shift separation](20261227-shifted-blocks.md#separation)
on that same nonzero multiplier. The [linear window](20261229-adjacent-parity.md)
already gives two doubles somewhere in the full sample for
$L\ge m$. The extra conclusion here concerns every short subinterval.
Arbitrarily late collisions of this type would force two recurrent
doubles by finiteness of the alphabet. No such collisions for
$\pi$ are asserted. The examples concern parity propagation alone.
