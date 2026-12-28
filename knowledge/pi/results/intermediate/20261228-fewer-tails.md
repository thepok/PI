# Fewer simultaneous translates force a whole level

**Label** — `proof sketch`. Write $Tz=10z\bmod1$, $K=10^\ell$,
$\ell\ge2$. Let $s_\ell$ be the least $s$ for which translates of
every $s$-point configuration in the limiting tails force all
length-$\ell$ words to recur. Then
$$
 \left\lfloor K(\ell-1)^{\ell-1}/\ell^\ell\right\rfloor<s_\ell
 \ \le\ \min\{71(K/100+\mathbf1_{\ell>2}),\ O(K/\ell^{1/4})\}.
$$
In particular $26\le s_2\le71$. The exact threshold is open.
These bounds concern [the simultaneous-tail hypothesis](20261227-simultaneous-tails.md), still open for
$\pi$. Each upper bound uses a finite list of shifts for each target,
and a bounded number of iterates. By compactness the same tests work
with a positive perturbation margin.

## Counterexamples

For any $s$ offsets modulo one, use a uniform common translation $z$.
Let $E_i$ be the event that at position $i$ any translated row has
$9^\ell$. Conditional on all digits of $z$ beyond the block, each row
forbids exactly one of its $K$ choices, since the incoming carry is
fixed. Thus the conditional probability of $E_i$ is at most $s/K$.
Events at positions $\ge i+\ell$ are measurable in that suffix.

Let $P_n$ be the probability of avoiding events at the last $n$
positions of a fixed finite list of consecutive starts, with $P_n=1$
for $n\le0$. Then
$$
 P_n\ge P_{n-1}-(s/K)P_{n-\ell}.
$$
Induction gives $P_n\ge cP_{n-1}$ for $c=1-1/\ell$ whenever
$s/K\le(1-c)c^{\ell-1}$. Every finite list is avoidable. Passing
to a convergent subsequence of digit strings yields a translate in
the closed image of the language avoiding $9^\ell$, allowing aliases.
Concatenate all its finite words repeatedly, separating them by zeros,
to realize that image as the limiting tails of one decimal omitting
$9^\ell$. The finite-list argument also applies directly to the
separated-block construction of the simultaneous-tail note.

## Finite covering and the two-digit case

For a target open arc $I=(A/K,(A+1)/K)$ it suffices to find offsets
$\beta_j$ such that for every $z$ some $T^t(z+\beta_j)$ enters $I$.
The limiting tails are forward invariant. For any positive integer
$d$ coprime to ten, $d<K$, it suffices to solve this covering problem
for the arc $dI$ at a cost of multiplying the number of offsets by $d$.
Indeed take all $d$ lifts of each offset under multiplication by $d$.
At time $t$ those lifts still fill the corresponding fibre.

We first cover for **any** open interval $J$ of length $1/100$.
At step $t=0,\ldots,9$ put $r=10-t$. Inductively suppose every
surviving $z$ has $T^tz\in[0,r/10)$. We must exclude the transitions
to $T^{t+1}z\ge(r-1)/10$. For each $i=0,\ldots,r-1$ these lie in
$$
      [(10i+r-1)/100,(10i+10)/100].
$$
Use $12-r$ offsets per interval, so $b_t=r(12-r)$
offsets at step $t$. Consecutive steps need disjoint sets of indices.
This is possible with 71 indices since $\max_t(b_t+b_{t+1})=71$.

To realize the offsets work backwards. Each index used at time $t$
has its next two decimal digits (places $t+1,t+2$) free because of
disjointness. Fix all later digits first. In units of $1/100$ the
left endpoint of $J-T^t\beta_j$ now has a fixed fractional part
$\rho_j$, and we can prescribe its integer part modulo 100 arbitrarily.
Choose the tails beyond place 11 generically, making the fractional
parts within each batch distinct and nonzero. This excludes only
finitely many proper affine hyperplanes across all possible digit
choices. Fill unused places through 11 by zeros. For an interval
$[a,b]$ in these units, assign the $b-a+1$
integer parts $a-1,\ldots,b-1$ in decreasing order of $\rho_j$.
The open intervals of unit length overlap strictly and cover both
ends. Thus no $z$ survives step 9. Take $d=1$ for $\ell=2$ and
$d=K/100+1$ otherwise, using a subarc of $dI$ when necessary.

### Exact rational certificate for decimal pairs

For $J=(A/100,(A+1)/100)$, $0\le A<100$, the generic tail
choice can be pinned explicitly. Take $D=101\cdot10^{11}$,
$S=D/100$ and initialize $\beta_i=B_i/D$, $B_i=i$
($1\le i\le71$). At each stage $t$, $r=10-t$, allocate the
lowest $r(12-r)$ indices not used at the previous stage.
Split them into groups of $12-r$; group $h=0,\ldots,r-1$ covers
$[a,b]=[10h+r-1,10h+10]$ in units of $1/100$.

Process the stages backwards. Compute
$L_i=(AS-10^tB_i)\bmod D$ in $[0,D)$ and sort each group
by decreasing $L_i\bmod S$. For its $j$th index
($j=0,\ldots,b-a$), set $p=a-1+j$ and replace
$$
B_i\leftarrow B_i+
\big((\lfloor L_i/S\rfloor-p)\bmod100\big)S/10^t.
$$
This gives the prescribed left cell and keeps the fractional
remainder. Every added integer is divisible by 101;
$L_i\bmod S\equiv-10^ti\pmod{101}$, so remainders are
distinct and nonzero. Earlier stages at distance at least
two do not change the already fixed endpoints modulo $D$.
Lift cell 99 to cell $-1$ when $a=0$.

**Label** — `experiment`. Two independent exact-integer
implementations constructed offsets for all 100 target cells
and checked 5500 local covers (33000 strict endpoint and
overlap comparisons); the minimum local slack was $10000/D$.
This is not a bound on the actual-$\pi$ tail error.

**Stop rule.** A direct shrink from $r/10$ to $r'/10$,
$0\le r'<r$, costs $r(11-r')$ indices in the same interval
allocation. Enumerating all 512 decreasing integer paths
from 10 to 0 shows the smallest maximum of consecutive
stage totals is still 71 (18 paths attain it). Skipping levels
alone does not lower this bound with disjoint consecutive
stages. This is not a lower bound for other constructions.
No recurrence for $\pi$ is proved.

Research funded by Marcel Richter (thepok).

## Sweeping a digit count

Here is a covering estimate for a projected arc $J$ with center
$\theta$ and length at least $10\cdot10^{-L}$. Suppose
$$
 \|\theta-a/10^h\|\le10^{-L+b},\qquad h+b<L,
$$
where $h,b\ge0$ are integers. Let $p$ divide $L$, with
$h+b=O(p)$, and put $n=L/p$. We claim that $O(10^L/\sqrt n)$
offsets suffice, with the implied constant depending only on the
one in $O(p)$.

For an arbitrary $z$, at time $t$ count digits equal to **4 or 5**
among places $t+1,\ldots,t+L$ of $z$ whose absolute indices are
divisible by $p$. Call this count $u_t$. It changes by at most one
per step. The corresponding count for the $L$-digit prefix of
$\theta-T^tz$ (selecting relative indices $i$ with $p\mid t+i$)
is $u_t+O(1)$. Indeed digitwise complementation preserves this count.
On the integer prefix modulo $10^L$ the difference from the complement
has the form
$$
          a10^{L-h}+e,\qquad |e|\le 10^b+2,
$$
including rounding. This can change the first $h$ and last $b+1$
digits and send one carry or borrow through the middle.
A run of zeros turning to nines or conversely leaves the count
unchanged, with at most one further digit affected. Only $O(1)$
selected positions lie in the two end pieces.

Use stages $j=0,\ldots,n$, each lasting $L$ shifts, starting at
$t=jL$. At some time $|u_t-j|\le1$ because $u_t-j$ starts
nonnegative, finishes nonpositive and changes by at most two.
For each stage list every $L$-digit word whose count at multiples of
$p$ differs from $j$ by at most a sufficiently large constant.
There are $O(10^L/\sqrt n)$ by the maximal mass of a
$\mathrm{Binomial}(n,1/5)$ variable, or Stirling's formula.

Use one offset per listed word, writing two copies of the word at
positions $jL+1,\ldots,(j+2)L$ of that offset. Reuse two alternating
batches of indices, so the prescriptions never overlap. At any time
in the stage the visible prefixes are cyclic rotations of the list.
Since $p\mid L$, they include every prefix meeting the count test on
the selected absolute positions. In particular at the time just
found some offset has the prefix of $\theta-T^tz$. Its error is at
most $10^{-L}$, placing the translated point strictly in $J$.

## Choosing the projection

It remains to obtain $n\gg\sqrt\ell$ with $d10^L=O(K)$. Write
$\theta=dx+d/(2K)$ for the projected center, $x=A/K$. For large
$\ell$ put $m=\lfloor\sqrt\ell\rfloor$, $M=K10^{-m}$, $Q=M/100$
and take a reduced fraction $a/q$, $1\le q\le Q$,
with $|x-a/q|\le1/(qQ)$ by Dirichlet approximation.

* If $q\ge10^m$, choose $d=M+1+10j$ for some $0\le j<q$.
  The points $(M+1)x+10ja/q$ form a translated grid of mesh
  $\gcd(10,q)/q$, and replacing $a/q$ by $x$ costs at most $10/Q$.
  Thus some $d$ gives $\|dx\|\le15\cdot10^{-m}$.
  Take $L=m+2$, $p=1$. The center $\theta$ of $dI$
  satisfies the estimate with $h=0$, $b=4$, and $M\le d\le2M$.
* Otherwise write $q=q_0 2^v5^w$ with $(q_0,10)=1$.
  Set $p=m$, $L=m\lfloor\ell/(2m)\rfloor$. Choose a multiple
  $d$ of $q_0$ coprime to ten in
  $[100K10^{-L},200K10^{-L}]$, possible since $q_0<10^m$.
  Now $da/q$ has a terminating expansion of length
  $h\le4m$, and
  $$
      |\theta-da/q|\le d/(qQ)+d/(2K)\le10^{-L+m+5}.
  $$
  This gives $b=m+5$.

In both cases $|dI|=d/K\ge100\cdot10^{-L}$. Lifting the covering
offsets gives $O(K/\ell^{1/4})$ as claimed. For the special target
$9^\ell$ or $0^\ell$, taking $d=1$, $L=\ell+2$, $p=1$, $h=0$,
$b=2$ gives the stronger $O(K/\sqrt\ell)$ bound directly.
