# Endpoint runs and a unit digit in the reciprocal

**Label** — proof sketch. In either order take $x,y$ to be $\pi,1/\pi$.
Use decimal digits from one. Suppose $a$ is the least or greatest
recurrent digit of $x$ and $1\le a\le8$. Let $A=A(N)$ count digits
different from $a$ through $N$ in $x$, and $D=D(y,N)$ count adjacent
changes in $y$ through $N$. Put $\gamma=1$ for $3\nmid a$, also
for $a\in\{3,6\}$ if all recurrent digits of $x$ are divisible by
three. Otherwise put $\gamma=2$. The endpoint extension below covers
some cases $a=0,9$.

* On every sufficiently large prefix, the number of digits of $y$
  outside $\{0,3,6,9\}$ is $O(AD)$ and the number outside $\{0,9\}$
  is $O(A^\gamma D)$.
* If $A^{\gamma+1}D=o(N)$ even on a subsequence, **both 0 and 9
  occur in arbitrarily long runs in $y$**, and some digit prime to
  three recurs in $y$. Thus at least five adjacent pairs recur there.
  On those prefixes each endpoint occurs $\gg N/A$ times, some run
  of each has length $\gg N/(AD)$, and one can insist on simultaneous
  $a$'s in $x$ for lengths $\gg N/(A(A+D))$.
* If $y$ has only two recurrent digits, $A^2D\gg N$ on **every**
  sufficiently large prefix, including the case $\gamma=2$.

In particular for three recurrent pairs in $x$ and interior loop
digit $a$, one has $A\asymp D(x,N)$, since the nonloop letter is
isolated eventually. If $y$ has at most two recurrent digits then
$\max(D(x,N),D(y,N))\gg N^{1/3}$, even if both digits in $y$
can double. If $y$ has no digit divisible by three recurring, the
stronger linear product $D(x,N)D(y,N)\gg N$ follows from the first
bullet. Keeping the three-pair and loop hypotheses on $x$ but allowing any
alphabet on $y$, subpolynomial change
counts on the same scales in both streams would force the two
endpoint conclusions and the recurrent unit, including for $\pi$ itself if $x=1/\pi$.

The proof combines the [extreme digit product](20261229-reciprocal-markers.md)
with a residue at most decimal positions. That product alone counts
deviations from a single digit in each stream, which can both be
large even if the second stream has very few changes. There is no
unconditional choice between the alternatives.

## A residue on long runs

Write $s=2$ for $3\nmid a$ and $s=1$ otherwise, and $q=9$ if
$\gamma=1$, $q=3$ otherwise. Fix a prefix length $L$ after which
only recurrent digits occur, and let $d_i$ be the digits of $x$.
Then
$$
 3^s x = u10^{-L}+\sum_{i>L}p_i10^{-i},\qquad
 u=3^s\left(\lfloor10^Lx\rfloor+a/9\right),\qquad
 p_i=3^s(d_i-a).
$$
Here $u$ is integral and prime to three, and every $p_i$ is divisible
by $q$. This is where the interior background matters.

For $i=0,1,2$ let $y_i=y/3^i$, with digits $e_j^{(i)}$ and change
count $D_i$. Use the signed expansion
$$
  9y_i = 9\lfloor y_i\rfloor+e_1^{(i)}
       + \sum_{j\ge1}(e_{j+1}^{(i)}-e_j^{(i)})10^{-j}.
$$
The product of these two series equals $3^{s+2-i}$. Subtract this
constant and write the resulting series as $\sum f_j10^{-j}=0$.
Its integer carries
$$
 T_n=-\sum_{j\le n}f_j10^{n-j}=\sum_{j>n} f_j10^{n-j}
$$
satisfy $\sum_{0\le n\le N}|T_n|\ll A(1+D_i)$.
Indeed the absolute coefficient sum through $N$ is
$O((1+A)(1+D_i))$ by convolution. For the tail use this same
estimate through $N+k$, replacing $A,D_i$ by $A+k,D_i+k+1$ and
summing against $10^{-k}$. The fixed prefix and the bounded endpoint
costs are absorbed since the counts diverge.

At every $n\ge L$ with $T_n=0$, reduce the prefix modulo $q$.
All the $p_j$ disappear, $10\equiv1\bmod q$, and the second prefix
telescopes. Thus for all but $O(A D_i)$ digits through $N$,
$$
                     u e_j^{(i)}\equiv 3^{s+2-i}\pmod q .       \tag{1}
$$
Here $j=n-L+1$ and we absorb the fixed number of lost positions.
In particular at $i=0$ the exceptional count is $O(AD)$ for digits
not divisible by $q$.

In long division by three a digit $d$ divisible by three keeps the
remainder $r$ unchanged and becomes $3r+d/3$. Thus a pair of equal
such digits remains equal, and
$$
 D_{i+1}\le D_i+O(\#\{j\le N:3\nmid e_j^{(i)}\}+1).
$$
When $q=3$, $D_1\ll AD$ and (1) at $i=1$ shows that digits 3 and
6 of $y$ cost $O(A^2D)$, since they become units modulo three.
For $q=9$ the first pass already controls every interior digit.
This proves the first bullet.

## Consequences for actual digits

For either endpoint $b=0,9$, the number of digits different from $b$
in $y$ through $N$ is $\gg N/A$, by the extreme digit product if it
recurs, and trivially otherwise. Under the subsequence hypothesis
all interior digits together number $o(N/A)$. Subtracting these
shows both claimed endpoint counts. Splitting at changes, and
optionally at the $A$ exceptions in $x$, gives the run lengths since $A=o(N/A)$.
Both endpoints carry loops, so a third recurrent digit forces at
least five recurrent edges by strong connectivity.

Suppose all sufficiently late digits of $y$ were divisible by three.
Division by three then has a fixed remainder $r$ on the tail, and
$D_1=D+O(1)$. If $q=9$, (1) at $i=1$ allows only digits 0 and 9
outside $O(AD)$ places. Yet the two abundant endpoint digits of
$y$ become $3r$ and $3r+3$, at least one of which is interior.
If $q=3$, (1) at $i=1$ gives $D_2\ll AD$. At $i=2$ it allows one
fixed residue modulo three outside $O(A^2D)$ places. But the
digits $3r,3r+3$ in $y_1$ become digits congruent to $r,r+1$
respectively in $y_2$. Both cases contradict the endpoint counts.

Finally, if the only recurrent digits of $y$ are $b,c$, choose
$3^i=\gcd(9,b,c)$. Long division by $3^i$ eventually has a fixed
remainder, so $D_i=D+O(1)$ and the two digits become
$(9r+b)/3^i$ and $(9r+c)/3^i$.
For $i=0,1$ at least one is a unit modulo three and violates (1).
For $i=2$ the original digits are 0 and 9, so their images are
consecutive, and (1) still cannot allow both. Thus one of $b,c$
occurs only $O(AD)$ times through $N$. The extreme digit product
with the other one as background proves $A^2D\gg N$.

## Some endpoint backgrounds

The same conclusions hold for $a=0,9$ if all recurrent digits of
$x$ are divisible by three and the eventual residue of
$\lfloor10^L x\rfloor+a/9$ modulo three is nonzero. This residue
stabilizes since $10\equiv1\bmod3$. Take $s=0$ and use $\gamma=1$
if every recurrent digit is 0 or 9, otherwise $\gamma=2$.
The same $u$ is still a unit modulo three and all $p_i$ are
divisible by $q$. The proof above goes through with one change.
For $q=9$ at $i=1$, the congruence now allows only a single digit
3 or 6 instead of 0 and 9. The two images $3r,3r+3$ of the
abundant endpoints still cannot both be allowed.
