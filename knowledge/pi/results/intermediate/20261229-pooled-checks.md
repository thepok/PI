# How many scalar congruences recover the Salikhov numerators?

**Label** — proof sketch. Use decimal logarithms and the normalization of
[grid rigidity](20261228-grid-rigidity.md). Write $M=20N$,
$I=[N,M]\cap\mathbb Z$ and $\sigma=4.441788\ldots$ for the growth
rate of $g$. Consider **one coherent list** $r\in(8\mathbb Z)^I$ with
$|r_n-xg_n|\le5$ everywhere for some common $x\in[3,4]$.
The task is to force $r=R$ throughout $I$. This also forces
$|x-\pi|\le(5+o(1))/\max_I g_n$, without determining $x$ uniquely.

Use the integer four-row forms $E_m$ from
[the normalized recurrence](20261228-grid-rigidity.md#why-approximate-hits-obey-an-exact-recurrence).
One shell check is a homogeneous equation
$$
              \sum_m a_m E_m(r)=0\pmod p,\qquad
              a_m\ne0\ \Longrightarrow\ 3(m+3)<p<4m .
$$
Here $p$ is prime. All four indices must be in $I$. Count scalar
outputs, allowing multiple tests at a prime. The equations use no
prescribed values of the integral numerator. They are fixed before
seeing the list and may have dense coefficient vectors.

* Fewer than $102N/\log N$ shell checks suffice for all large $N$.
  Their expanded forms in the $r_n$ together use only $o(N)$ rows.
* Even arbitrary homogeneous linear congruences accepting $R$ at
  primes $p\asymp N$ require at least
  $(20\sigma-19\log(8/5)-o(1))N/\log N$
  checks, with leading coefficient about $84.96$.
* If the expanded forms together use only $o(N)$ rows, the lower
  coefficient becomes $20\sigma=88.8357\ldots$. This is sharp when
  the shell restriction on supports is dropped. Even with all primes
  in $(3N,4N)$ one can then use $(20\sigma+o(1))N/\log N$ checks
  that are combinations of the same $E_m$.

This improves the total number of scalar tests over the
[eighteen-prime observation](20261229-strip-threshold.md)
at fixed tolerance. It gives neither a fast implementation nor a
bound of the same order on total coefficient storage.

## Lower bound by differences

Let $J$ be the union of the supports in the original row variables,
$G=\max_I g_n=10^{20\sigma N+o(N)}$. Take points $t$ in $[0,0.01]$
at spacing $20/G$. For each $n\in J$ independently choose an interval
of length $5-1/N$ with left endpoint uniform in $[0,8)$. Retain $t$
if for every such $n$ there is $y_n(t)\in8\mathbb Z$ with
$y_n(t)-tg_n$ in that interval. Reduction modulo eight and averaging
give a choice retaining $\gg G\,((5-1/N)/8)^{|J|}$ points.
Two retained points with identical scalar outputs on $y$
would give a second passing list. On $J$ use $R+y(t)-y(t')$,
elsewhere the nearest multiple of eight to $(\pi+t-t')g_n$.
The errors are at most five since $|R_n-\pi g_n|<10^{-1.42n}$.
At a maximum of $g$ the displacement of the center times $g_n$
is at least 20, so the list differs from $R$.

Thus the product of the check moduli, counted with multiplicity,
has log at least $20\sigma N-|J|\log(8/5)-o(N)$. This gives both
lower bounds. The log weight of all distinct primes between $3N$
and $80N$ is only $(77\log e+o(1))N$ by the prime number theorem.
Even two checks at each would not suffice.

## A sparse set of rows

Put $a_i=20^{i/11}$ for $0\le i\le11$. Use triple starts
$b_i=\lfloor a_iN\rfloor$ except $b_{11}=M-2$. We choose $o(N)$
triple starts in $[N,M-2]$, including these boundaries, with
successive gaps at most $\lceil\sqrt N\rceil$. Call the union of
their triples $Z$. For each index with $g_n>G/3$ include a chosen triple start
whose triple covers that index.
There are only $o(N)$ of these by $\log g_n=\sigma n+o(n)$.

For each prefix $[N,b_i+2]$ also include enough indices that any
rational recurrence solution taking values in $8\mathbb Z$ on its
selected indices does so on that **entire prefix**. We may include
an index by adding any triple containing it. Express all row values
on this prefix as rational linear forms in its last triple. Outside
primes $\le 4M+24$ and primes dividing the nonzero quartic value
$Q(b_i)$ these forms have integral coefficients locally. Indeed, the
[backward transfer cancellation](20261228-salikhov-gcd.md#propagating-through-the-quartic)
works for every lower endpoint. Its denominator divides $Q(b_i)$
times a product of the displayed linear factors there. Passing from
unnormalized to normalized rows multiplies entries by ratios of
$w$ with prime factors at most $4M+24$.
For each exceptional prime select three row forms with determinant
of smallest valuation, possible since the last triple gives the
identity. By Cramer's rule they span all rows over the local integers.
Apply this to values divided by eight. This adds $O(N/\log N)$
rows over the fixed number of prefixes, without using $R$.

For consecutive chosen starts $s<t$ form the three differences
between the observed triple at $t$ and its prediction from the triple
at $s$, cleared by the product of the leading forward coefficients
of $E_s,\ldots,E_{t-1}$. These are integer linear combinations of
just those $E_m$ by successive substitution. They use only the two
triples. Their coefficients are bounded by $N^{O(\sqrt N)}$ from
the $O(N^{17})$ one-step coefficients. On a candidate the same
bound holds for their values, by subtracting $xg$.

Call band $i$ active if some such equation between $b_i$ and
$b_{i+1}$ has a nonzero integer value. If all preceding bands are
inactive, the number of possible selected values through $b_i+2$
is at most
$$
        10^{F(a_i)N+o(N)},\qquad
 F(t)=
 \begin{cases}
 \sigma,&1\le t<2,\\
 \max(0,4\log e+\beta-t\log4),&t\ge2,
 \end{cases}
 \qquad \beta=1.428486\ldots .
$$
For $t<2$ count the first triple. Its first entry has
$10^{\sigma N+o(N)}$ possibilities, and fixing this entry confines
$x$ to an interval of length $10/g_N$, leaving $10^{o(N)}$ choices
for the next two. All later selected triples are determined.

For $t\ge2$ the selected triples agree with one rational recurrence
solution on the prefix, taking values in $8\mathbb Z$ throughout
by construction. Apply
[the exact-recurrence part of grid length](20261229-grid-length.md#collapsing-the-exact-recurrence)
with $\eta=0$ to this continuation. Its polynomial tolerance is first
used to get the recurrence, already known. Its determinant upper
bound and the bound on $c,d$ in the resulting solution $cR+dg$ use
only bounded errors on the first triple. The remaining valuation
and gcd arguments require integrality but no error estimate on the
unselected rows. Thus $|d|\le10^{\beta N+o(N)}$ and the possible
$d$ have lattice spacing at least $10^{(t\log4-4\log e)N-o(N)}$.
For fixed $d$ two different $c$ differ by a nonzero integer by the
[dyadic gcd](20261229-dyadic-gcd.md), impossible from the first row and $x\in[3,4]$. Bounded
endpoint changes have no effect on these estimates. At $t=20$ the
spacing forces $d=0$, then $c=1$. Hence if no band is active we
have $r=R$ on $Z$. The maximum row confines $|x-\pi|$ to
$(5+o(1))/G$, and outside $Z$ we have
$|r_n-R_n|\le5+5/3+o(1)<8$. This proves equality everywhere.

## Counting and combining the equations

Given the starting triple in band $i$, the number of possible
extensions on the selected rows of that band is at most
$$
                     10^{\sigma(a_{i+1}-a_i)N+o(N)} .
$$
Indeed the first entry confines $x$ to an interval of length
$10/g_{b_i}$. Cut this interval at all endpoints of
$|8k-xg_n|\le5$ for the selected rows through $b_{i+1}+2$ in
the band. There are $O(\sum_n (1+g_n/g_{b_i}))$ cuts, treating
endpoints separately. On each piece there are at most $2^{|Z|}$
choices. On an inactive band the starting triple determines all
selected values uniquely.

In each band take primes $3(b_{i+1}+2)<p<4b_i$.
There are $\gg N/\log N$ since $20^{1/11}<4/3$. For fixed
$\epsilon>0$ take
$$
      \left\lceil
       \big(\sigma(a_{i+1}-a_i)+F(a_i)+\epsilon\big)N/\log N
      \right\rceil
$$
checks, cycling through these primes so each is used only $O(1)$
times. At each check use an independent uniform linear combination
modulo $p$ of the cleared triple equations of the band. If active,
one nonzero value is divisible by only $O(\sqrt N)$ eligible primes.
Away from them the probability of zero is exactly $1/p$.
Thus each active band contributes
$-(\sigma(a_{i+1}-a_i)+F(a_i)+\epsilon)N+o(N)$ or less to the
log probability of acceptance.

For a nonempty active set $A$ the log count of candidate projections
is bounded by
$$
     \left(F(a_{\min A})+\sum_{i\in A}\sigma(a_{i+1}-a_i)\right)N+o(N).
$$
The union bound over the finitely many sets works since the first
active band alone pays the prefix cost. With probability tending to
one there is no false acceptance. The sum of the coefficients before
adding $\epsilon$ is $19\sigma+\sum_{i=0}^{10}F(a_i)\approx 101.7946$.
For example $\epsilon=0.01$ suffices for the stated bound.

Finally without the support restriction combine all cleared triple
equations in every check, cycling primes in $(3N,4N)$. The same
cut count over $[3,4]$ gives at most $10^{20\sigma N+o(N)}$
projections. Every false list has a nonzero equation. The same
argument with $(20\sigma+\epsilon)N/\log N$ checks for arbitrary
fixed $\epsilon>0$ proves the sharp assertion for $o(N)$ rows.


## Cost of screening the three-pair hypothesis

Fix an integer sequence $e_N=o(N)$ increasing to infinity. Put
$l=\lceil\log G\rceil+1$ and restrict **only the witness** $x$
to have its first $l$ fractional digits within $e_N$ substitutions
of one of the 90 [isolated-digit menus](20261228-grid-words.md).
This includes every fixed real in $[3,4]$ with such a tail for all
sufficiently large $N$. Put $h=\log((1+\sqrt5)/2)$.

Fewer than $23.2N/\log N$ shell checks suffice for the implication
that every list with such a witness passing the checks equals $R$.
Dropping the common-shell support restriction gives the upper
coefficient $20h\sigma=18.5655\ldots$ in place of $23.2$,
up to $o(1)$. There is **no claim of sharpness** for this version.
The following count does not presume that a passing list exists.

Every interval of $j\le l$ digit positions in the prefix has
at most $10^{hj+o(N)}$ possible strings, uniformly in the
interval. Indeed a single menu has $F_{j+2}$ strings by the
Fibonacci recurrence, and the number of placements and values of
the changed digits is at most $\sum_{u\le e_N}\binom lu 10^u
=10^{o(N)}$. Thus on the full range we need consider at most
$10^{20h\sigma N+o(N)}$ projections. One cylinder of length $l$
permits at most two values on each of the $o(N)$ selected rows,
since $10+10^{-l}G<16$. The single endpoint $x=4$ can be
counted separately with the same bound. The unrestricted construction now works
with the asserted cost.

In the shell construction inactive prefixes are determined by
the first triple. Using the same count up to the precision
$\lceil\log\max(g_N,g_{N+1},g_{N+2})\rceil+1$ bounds their log
count by $h\sigma N+o(N)$. Thus replace $F$ everywhere by
$\min(F,h\sigma)$. For extensions from a fixed starting triple
in band $i$, the possible $x$ lie in an interval meeting at most
a constant number of cylinders through $\lfloor\log g_{b_i}\rfloor$
places. Extend to one more place than the ceiling of the log
of the largest $g$ on the band including the last triple.
These extra positions have length
$\sigma(a_{i+1}-a_i)N+o(N)$. The string count and two choices
per selected row give the replacement $h\sigma(a_{i+1}-a_i)$
in the extension exponent. Hence the same union bound works with
leading coefficient arbitrarily close from above to
$$
      19h\sigma+\sum_{i=0}^{10}\min(F(a_i),h\sigma)
                   =23.1750\ldots .
$$

Take $\epsilon=0.001$ per band for the stated bound.

This saves comparisons to separate false lists from the true
one. Excluding the true list from the restricted family is still
required for a conclusion about a fourth recurrent pair.
