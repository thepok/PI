# Recurrent words of fixed rational transforms

**Label** — `proof sketch`. A single well-spaced rotation gives sharp
exception counts for recurrent words of individual, fixed transforms.
For π, the arithmetic input gives a common sequence of finite windows
and growing counts, including on short multiplier progressions. A
separate test at denominator 9999 would select the original stream.
That test remains open for π.

## Sharp counts on progressions

Let $\alpha$ be irrational, $z$ arbitrary real, $q\ge1$ coprime to ten,
and $M\ge1$. Consider the $H=Mq$ streams
$$
       z+(j\alpha+r)/q,\qquad 0\le j<M,\quad 0\le r<q.
$$
The implicit constants below are uniform in all these parameters.

* At most $O(H^{\log_{10}2})$ streams have at most two recurrent digits.
* At most $O(H^{\log_{10}\varphi})$ have at most three recurrent adjacent
  pairs, where $\varphi=(1+\sqrt5)/2$.
* For a given word $w$ of length $\ell\ge1$, at most
  $O_\ell(H^{\log_{10}\lambda_\ell})$ fail to have $w$ recurrently,
  where $1=9\sum_{j=1}^\ell\lambda_\ell^{-j}$ and $\lambda_\ell<10$.

These are statements about fixed transforms. In particular the
exception sets for $m\pi$ satisfy the bounds in **every arithmetic
progression of $H$ integers**, with arbitrary nonzero common difference.
One can add any common real term such as $\pi^2$ or $1/\pi$.
All three exponents are sharp over irrational inputs, the last in the
worst case over words of length $\ell$.

## One common start

For every irrational $\alpha$ and every $M\ge1$ there are arbitrarily
large starts $n$ such that
$$
            \min_{1\le h\le M}\|h10^n\alpha\|\ge 1/(11M).
                                                               \tag{1}
$$
Otherwise at each sufficiently late start choose $1\le h_n\le M$,
$p_n\in\mathbf Z$ with $e_n=10^n\alpha-p_n/h_n$ and
$|e_n|<1/(11Mh_n)$. On consecutive bad starts,
$$
 |10p_n h_{n+1}-p_{n+1}h_n|
       <(10h_{n+1}+h_n)/(11M)\le1.
$$
The integer vanishes, so $e_{n+1}=10e_n$ literally. This cannot
continue forever. On a run of $S$ bad starts from $i$ the same argument
gives $\|h_i10^i\alpha\|<10^{-(S-1)}/11$, since
$h_i\le M$ and $h_{i+S-1}\ge1$.

At any start in (1), the $H$ fractional tails are pairwise separated
by at least $1/(11H)$. For different $j$ multiply the difference
by $q$ and apply (1). For equal $j$ use that $10^n$ permutes the
residues modulo $q$. Put $L=\lceil\log_{10}H\rceil$, assuming $H>1$.
Every length-$L$ cylinder thus holds at most 12 of these tails.
Consequently for any menu of $A$ words of length $L$, at most $12A$
streams have all their sufficiently late length-$L$ words in the menu.
Indeed the common late cutoff for the finitely many such streams is
finite.

For two recurrent digits use the union of the 45 two-letter menus.
For three recurrent pairs an irrational must eventually use two
digits with one loop forbidden. Indeed the graph on recurrent digits
is strongly connected and a cycle would give a periodic tail.
There are 90 ordered choices, each with $O(\varphi^L)$ words by the
Fibonacci recurrence. At most one $j$ can produce rational streams,
but if that happens all $q$ translates might be rational. To include
them uniformly, simply use the union over all menus of three directed
edges. Any directed graph of at most three edges with a branching
strong component uses both crossings and one loop there. Otherwise
its cyclic components are simple cycles. Since a walk never revisits
a component it left, there are only polynomially many walks in the
latter case, bounded by $O(\varphi^L)$. Finally the number $C_L$ of
words avoiding $w$ satisfies $C_L\le9\sum_{i=1}^{\ell}C_{L-i}$ for
$L\ge\ell$ by locating the first mismatch. Hence
$C_L=O_\ell(\lambda_\ell^L)$.

**Sharpness.** Take $x=\sum_{j\ge1}10^{-2^j}$ and the multipliers
$1,\ldots,10^L$. For fixed $m$ the eventual expansion of $mx$
consists of copies of the digits of $m$ separated by growing zero
gaps. The initial contributions terminate and the later copies have
disjoint supports. The $2^L-1$ nonzero binary decimal words give
two-digit tails. Those avoiding 11 give $\gg\varphi^L$ three-pair
tails. For the word $9^\ell$, every multiplier avoiding that word
also gives an avoider. The recurrence for $C_L$ is then equality,
so there are $\gg_\ell\lambda_\ell^L$ such multipliers.

## Many synchronized starts for π

Use the unmarked bands from the [common multiplier proof sketch](20261227-common-multiplier.md), conditional on Anderson's Theorem 4. Fix
$0<\beta<1$ and set $X=N^{1-\beta}$,
$I=[\lceil N^{(1+\beta)/2}\rceil,N)$. Let
$$
               \mathcal G(N)=(\log N)^{3/2}/\log\log N.
$$
Take $\alpha=a\pi+b$ with integers $a\ne0,b$, and allow
$|a|Mq\le10^{N^\beta}$. In the preceding three bounds one may replace
the exceptional condition by any of the following finite ones, with a
sufficiently small constant $c_\beta>0$.

* The third-largest digit count on $I$ is below $c_\beta\mathcal G(N)$.
* The fourth-largest adjacent pair count on $I$ is below
  $c_\beta\mathcal G(N)$.
* The count of the prescribed $w$ on $I$ is below
  $c_\beta\mathcal G(N)$.

Here $N$ is sufficiently large, $w$ fixed, and the same bounds hold
for every real $z$, even varying with $N$. The conclusions for a
given stream are not required to hold at every large $N$.

Indeed the cited bands provide $B\gg_\beta\mathcal G(N)$ disjoint
intervals of $24U$ starts each, inside $I$. Throughout each interval
$$
        \|c10^i\pi\|>10^{-6U}\qquad(1\le c\le10^{8N^\beta})
$$
and $U\ge 160N^\beta$. The lengths $U$ may vary. By the run estimate
at (1), within the first $12U$ starts some single $n$ works for all
$1\le h\le M$ at once. Otherwise $c=|a|h_i$ violates this bound.
The $L$-digit samples then fit inside their respective intervals.

For each deficient stream, select the two most common digits or
the three most common pairs as relevant. At most
$100c_\beta\mathcal G(N)$ intervals contain any start outside this
menu. In the word case at most $c_\beta\mathcal G(N)$ intervals contain
$w$. Thus at least $B/2$ samples belong to the respective language.
Each sample accommodates at most 12 streams per word, and summing
over samples proves the bounds with a factor of two. For $L<\ell$
or $H=1$ the stated bounds hold trivially with the indicated constants.

For a fixed finite family this gives one common unbounded subsequence
of $N$ on which the successful set is fixed, by finite pigeonhole.
In fact one can take a single common subsequence for all positive
integer multiples of π and all fixed words. Diagonalize over the
countably many yes/no tests of whether each count exceeds the stated
threshold, fixing $\beta$. The limiting exceptional sets obey the
same bounds on every finite progression. In particular almost every
multiplier in the sense of natural density has the stated lower
count along that subsequence for each one fixed test. This does not
give a common density-one set satisfying infinitely many tests.

## An explicit family size for a single target

If $H=Mq\ge10\cdot10^k$, every word of length $k\ge1$ recurs in at
least $\lfloor H/(10\cdot10^k)\rfloor$ of the fixed streams. The
streams can depend on the word. The constant 10 is optimal uniformly
in the family parameters, even for finding just one such stream.

For irrational $y$ let $D(y)$ be the largest circular gap among
$jy\bmod1$ for $0\le j<M$, taking the gap to be one for $M=1$.
There are arbitrarily large $n$ with
$$
                         D(10^n\alpha)<10/M.                 \tag{2}
$$
To prove this, choose a reduced $p/v$ with $1\le v\le M$ and
$\delta=|vy-p|<1/M$ by Dirichlet approximation. Reflect if needed
to write $y=p/v+\delta/v$. Group the indices $j$ by residue modulo
$v$. Each group lies in the cell starting at its grid point
$jp/v\bmod1$ of the grid of step $1/v$, since $j\delta<1$.
Within a group the step is $\delta$. Its first index is at most
$v-1$ and its last is at least $M-v$. Hence
$$
 D(y)\le\max\left\{\delta,\frac{1-(M-2v+1)\delta}{v}\right\}.
$$
For $v\ge M/2$ this is less than $3/M$. For $v<M/2$ it is less
than $1/v$. Thus a bad start with $D(y)\ge10/M$ requires $v<M/10$
and
$$
             M\delta\le\frac{1-10v/M}{1-2v/M+1/M}\le1-8v/M.
$$

Use the approximants in the original orientation. At two consecutive
bad starts write them as $p/v,p'/v'$ with errors $\delta,\delta'$.
Then
$$
 |10pv'-p'v|\le10v'\delta+v\delta'
 <1-8v/M+v/M<1 .
$$
The integer vanishes. The signed errors $10^n\alpha-p/v$ therefore
grow by a factor of ten at each step. This proves (2) by irrationality.
On a run of $S$ bad starts from $i$ we obtain
$$
                 \|v_i10^i\alpha\|<10^{-S},
$$
using $v_i<M/10$ and absolute error below $1/M$ at the last start.

Since $10^n$ permutes the residues modulo $q$, the tails of the
$H$ streams are a common translate of all preimages of this
$M$-point set under multiplication by $q$. Their largest gap at
(2) is less than $10/H$. Each open length-$k$ cylinder contains
$\lfloor H/(10\cdot10^k)\rfloor$ disjoint open intervals of length
$10/H$, each containing a tail. This holds for all the words at
once. Taking arbitrarily late starts and using finiteness of the
family proves the recurrence assertion.

In the preceding range for $\pi$, each of the $B$ disjoint intervals
supplies a start in (2) among its first $12U$ starts. Otherwise
$c=|a|v_i$ violates the unmarked-band bound by the run estimate.
For each word the total count across the streams at these chosen
starts is at least
$$
 B\lfloor H/(10\cdot10^k)\rfloor\ge BH/(20\cdot10^k).
$$
Each stream contributes at most $B$, so at least $H/(40\cdot10^k)$
streams each have at least $B/(40\cdot10^k)$ occurrences on $I$.
These bounds are uniform for all $k$ with $10\cdot10^k\le H$.
For a fixed family one can fix the successful sets for all these
words along a common unbounded subsequence of $N$. In particular,
for each target some fixed transform has
$\gg_\beta\mathcal G(N)/10^k$ occurrences along that subsequence.

**Sharpness already for consecutive positive multiples.** Let $r$
be the largest integer below $10^k$ with no prime factors other than
2 and 5. Then $r/10^k\to1$. Indeed the fractional parts of
$a\log_{10}2$ approach one from below by irrational rotation.
For any such $a$, set $d=\lceil a\log_{10}2\rceil$ and use the
candidate $2^a10^{k-d}$ for every $k\ge d$.

Let $\xi$ be an irrational decimal with fractional digits zero
except for ones at positions $s_i$ with $s_{i+1}-s_i\to\infty$.
Here the first fractional digit has position one. Set
$$
     \alpha=\xi/r,\qquad H=\lfloor10r(1-10^{-k})\rfloor-1 .
$$
For each fixed $k$, **none** of $\alpha,2\alpha,\ldots,H\alpha$
has $9^k$ recurrently. Choose $t$ with $r\mid10^t$. At a sufficiently
late start $n$, all markers at $s_i\le n-t$ and the integer part of
$\xi$ contribute integers after multiplication by $j10^n/r$,
$1\le j\le H$. If a marker lies in $(n-t,n]$, it is alone there.
Its contribution modulo one is at most $1-1/r<1-10^{-k}$.
The remaining terms tend uniformly to zero as the gaps grow.
Otherwise the first future marker contributes at most
$H/(10r)<1-10^{-k}$, and again the rest tends to zero.
Both margins are positive for fixed $k$. This proves avoidance,
yet $H/10^k\to10$.

One can even keep a single $\xi$ and use the progressions of
multipliers $j10^t/r$ on it, since this only removes $t$ initial
digits from each expansion. In particular one may take the
[distinct-differences control](20261227-distinct-differences.md)
with the [additional Subspace Theorem property](20261227-sparse-subspace.md)
under the input of that note. Thus even these arithmetic conditions
permit the sharp obstruction. This makes no optimality claim for π.

## Growing words on the same samples

Let $L=\lceil\log_{10}H\rceil$ and take any integer $K\ge1$ with
$10^K\le L/4$. Except for a fraction
$$
                 O\!\left(10^K\exp(-cL/10^K)\right)          \tag{3}
$$
of the fixed streams, every word of every length $1\le k\le K$
recurs. Here $c>0$ is absolute. For $\pi$ in the preceding range,
outside an exceptional fraction bounded by (3), every such word
has at least
$$
                   c_\beta\mathcal G(N)\,L/10^k
$$
occurrences on $I$, simultaneously. For instance, for fixed
$0<\epsilon<1$ and $K\le(1-\epsilon)\log_{10}L$ the exceptional
fraction is $O_\epsilon(\exp(-c' L^\epsilon))$.

Put $m=10^K$. For one prescribed length-$K$ word count its matches
$Z$ at the $m$ starts in a uniform random chunk of $m+K-1$ digits.
Then $\mathbb EZ=1$. At separation $1\le j<K$ a pair of matches
has probability at most $10^{-K-j}$, and at separation at least
$K$ the matches are independent. Thus
$$
          \mathbb EZ^2\le 1+1+2\sum_{j=1}^{K-1}10^{-j}
          \le20/9,\qquad \Pr(Z>0)\ge9/20
$$
by Cauchy–Schwarz. A uniform length-$L$ word contains
$D=\lfloor L/(m+K-1)\rfloor\ge L/(2m)$ independent such chunks,
using $K\le m/10$ and $L\ge4m$. By the multiplicative Chernoff
bound, the probability of fewer than $9D/40$ occupied chunks is
at most $\exp(-9D/160)$. Take a union bound over the $m$ length-$K$ words.
Outside a fraction at most $m\exp(-9L/(320m))$, each has at least
$9L/(80m)$ occurrences. Summing over the $10^{K-k}$ extensions
of any shorter prefix gives at least $9L/(80\cdot10^k)$ distinct
starts for that prefix.

At a start satisfying (1), each length-$L$ sample word occurs in
at most 12 streams. Since $10^L\le10H$, the fraction failing the
sample bound is at most 120 times the random-word bound. Every
stream missing recurrence of any required word fails all sufficiently
late samples, giving (3). For $\pi$, use one start satisfying (1) in
each of the $B$ intervals. Counting failed samples across streams
costs at most a further factor of two to ensure success in at least
half the intervals. The samples lie in disjoint intervals inside
$I$, so their occurrence counts add.

## A rational translation test that would select π

**Label** — `conjecture`. Use the 186 lifts
$y=(x-a/9+j)/h$ of the [eight-shift test](20261227-eight-lifts.md), with $a,b$ distinct digits,
$h=b-a$ and $0\le j<h_0$, the largest divisor of $|h|$ coprime to ten.
For the digit test use only the 93 labels with $h>0$. For each lift
consider its 9999 rational translates $y+u/9999$ with $0\le u<9999$.

* For every positive-gap lift of π, fewer than $8^4$ translates lack
  recurrent 9.
* For every lift of π, fewer than $9^4$ translates lack recurrent 99.

The first statement would give three recurrent digits for π. The
second would give four recurrent pairs. For if the digits of $x$ use
only $a,b$ after $s$ positions, write
$\{10^sx\}=a/9+h t$ with $t$ a binary decimal. In the pair case
choose $b$ as the isolated digit, so $t$ avoids 11. The integer
$C=\lfloor10^s x\rfloor-a(10^s-1)/9$ satisfies
$10^s y=t+(C+10^s j)/h$. Choosing $j$ to cancel the numerator
modulo $h_0$ makes the extra rational terminating. Thus this lift
eventually uses binary digits, with 11 forbidden in the pair case.
This reasoning uses irrational $x$.

The translate $u/9999$ has the four-digit block for $u$ repeated.
In the first case every block on $0,\ldots,7$ adds with no carries
and avoids 9 eventually. In the second case every block on
$0,\ldots,8$ adds with no carries, and a 9 requires an input 1.
Consecutive nines are impossible. The counts are $8^4$ and $9^4$.
The same forced counts apply to sufficiently late finite windows
of any length. This gives fixed arithmetic thresholds, without
claiming the preceding packing bounds attain them.

The tests are strictly stronger than the conclusions. For example
take an irrational on 0,1,2 with isolated markers alternating 1 and 2
at positions $4^j$ indexed from one, $j\ge1$. It has three recurrent
digits and at least five recurrent pairs. For its identity lift,
choose translations whose fourth slot is at most 6 and whose other
three slots are at most 8. At least $7\cdot9^3>8^4$ translates then
avoid 9. To avoid 99 allow all three-slot words with no consecutive
nines, still keeping the fourth slot at most 6. This gives
$7(10^3-19)=6867>9^4$ translates, since the fourth output is never 9.

**Label** — `experiment`. Run Python 3.8 or later on [pi_translation_grid.py](../../../../workflows/experiments/pi_translation_grid.py).
It uses integer enclosures from Machin's identity, testing exact
translated grid intervals. For each of the initial starts 0 and 500,
the table gives the least number of consecutive starts needed for
every indicated lift to fall strictly below the missing-translate
threshold. The last two columns give the maximum remaining count
over the lifts after 128 starts, and the remaining count for the
identity lift of $3+\sum_{j\ge1}10^{-2^j}$.

| Target | Initial start | Starts needed | Maximum for π | Sparse control |
|---|---:|---:|---:|---:|
| 9 | 0 | 10 | 0 | 5184 |
| 9 | 500 | 13 | 1 | 5832 |
| 99 | 0 | 48 | 3333 | 9298 |
| 99 | 500 | 48 | 3469 | 9459 |

This only calibrates finite windows. It gives no evidence that the
thresholds follow from the common-start estimate, which also holds
on the two-letter controls in the cited common-multiplier note.
