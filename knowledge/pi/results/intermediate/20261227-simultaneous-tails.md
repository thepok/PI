# How many simultaneous tails force a whole decimal level?

**Label** — `proof sketch`. Fix $s\ge2$ and let $F$ be the set of
limits on the circle of $X_n=\{10^n x\}$ along sequences $n\to\infty$.
Say that $F$ contains translates of all $s$-point configurations if
$$
   \{(z_1-z_0,\ldots,z_{s-1}-z_0):z_0,\ldots,z_{s-1}\in F\}
                   =\mathbb T^{s-1}.                          \tag{1}
$$
This has two different consequences for recurrent words.

* At every length $m$ the count $p(m)$ is at least $10^{m(1-1/s)}$.
  The entropy exponent is exact.
* If $s\ge K=10^\ell$, **all** length-$\ell$ words recur. For
  $\ell=1$ the minimum $s$ forcing this is exactly ten.
  At general length a counterexample is possible for every
  $s\le K/(8\ell)$.

We give two sufficient arithmetic tests below. Neither is known
infinitely often for $\pi$. All starts count digits skipped.

## Why the whole level follows

For the first bound, $F$ is covered by the closed intervals of the
$p(m)$ recurrent words, including endpoint aliases by taking subsequences.
Each $s$-tuple of these intervals covers volume at most
$(2\cdot10^{-m})^{s-1}$ in (1). Apply the resulting bound at length
$vm$, use $p(vm)\le p(m)^v$, and take $v$th roots as $v\to\infty$.

For the second bound we need only **one** configuration. Take
$$
        0,\ \frac1{K-1},\ \ldots,\ \frac{K-2}{K-1},\ \delta,
                                                               \tag{2}
$$
where $\delta$ contains every base-$K$ word, for instance by
concatenating them in increasing length. Suppose a word of value
$A$ occurs only finitely often. Then $F$ avoids the open arc
$I=(A/K,(A+1)/K)$ and is forward invariant under multiplication by $K$.

Let $z$ translate (2) into $F$. The first $K-1$ offsets are fixed
modulo one by $K$. Their avoidance of $I$ says that
$K^n(K-1)z\bmod1$ stays outside the image of $I$ under multiplication
by $K-1$ for every $n\ge0$. This confines it to the single closed cell
$$
                   [-(A+1)/K,-A/K]\pmod1.
$$
Hence $z$ is rational. Indeed an irrational point could never hit
an endpoint and would have to repeat the same base-$K$ digit forever.

But for rational $z$, $K^nz$ is eventually periodic modulo one,
say of period $P$. The orbit of $\delta$ is dense even along every
residue class of $n$ modulo $P$. Given any target word, form a longer
word with copies in disjoint slots starting in all $P$ residues.
Such a word occurs arbitrarily late since every extension occurs.
Thus some $K^n(z+\delta)$ enters $I$, a contradiction.

There is a uniform finite margin here. For each of the finitely many
targets, the sets of translations where some point in (2) enters
$I$ after $n$ steps form an open cover of the circle. Take a finite
subcover. The maximum over those finitely many tests of the distance
to the complement of $I$ is continuous and has positive minimum.
Consequently any sufficiently small perturbation of a translate of
(2) also gives **all** targets within a bounded number of steps,
with bounds depending only on the chosen configuration.

## Two arithmetic tests

Use $N=2^k$, $H=\lfloor\sqrt{k}\rfloor$, $q=3^a$ the largest power
of three at most $2k$, and starts $n_i\in[N,2N)$. Allowing the extra
$k$ starts of [repeated residues](20261227-repeated-residues.md)
also works. All estimates on phases here use circle distance.

1. For $s$ starts suppose that $X_{n_i}-X_{n_0}$ is within
   $10^{-H/2}$ of $a_i/q$ for $1\le i<s$. Require, for each fixed
   nonzero $h\in\mathbb Z^{s-1}$, that eventually
   $q\nmid 9\sum h_i a_i$ along the successful levels. For two
   starts this just asks for the reduced denominator to diverge.
   This test at unbounded levels implies (1).
2. For $K$ starts it suffices to approximate the offsets in (2)
   relative to the first start to within $10^{-H/2}$, replacing
   $\delta$ by **any** $p/q$ with $3\nmid p$. This test at unbounded
   levels forces every length-$\ell$ word to recur. There is only
   one rotating coordinate.

Indeed use the [common offset law](20261227-repeated-residues.md#why-the-labels-reach-a-prescribed-target)
on $0\le j<H/3$ with point weights $O(1/H)$. The perturbations
after multiplication by $10^j$ still tend uniformly to zero.
In test 1 every nonconstant fixed character on the differences has
mean $o(1)$, by the bound there for reduced denominators above nine.
Thus the differences converge in law to Haar by trigonometric
approximation. Taking subsequential limits of the tails proves (1).
In test 2 multiplication by ten permutes the grid, and the same
character estimate applies to the last offset alone. In particular
a fixed neighborhood of $\delta$ receives positive limiting mass.

When $s=K$ in test 1, or under test 2, the finite margin gives
$\gg_\ell H$ **distinct** starts of every length-$\ell$ word on
each sufficiently large successful level. Indeed a positive fraction
of offsets by weight work, and each resulting start can be counted
at most $K$ times the bounded number of steps in the finite cover.

## Sharpness and missing words

All the following controls pass test 1 on **every** large level.
Set $U=3^{\lfloor a/(s-1)\rfloor}$ and prescribe relative differences
$a_i/q=U^{i-1}/q$, $1\le i<s$. Every fixed nonzero combination
of the numerators is a nonzero polynomial in $U$, eventually
nonzero of magnitude $o(q)$. To realize these offsets it is enough
to construct $s$ rows of $2H$ digits, approximate on the circle
to within $2\cdot10^{-2H}$, and insert them as disjoint blocks in
$[N,2N)$ with gaps of at least $2H$. Fill unused positions by zero.
If a common translation is used, truncating each translated value
and then restoring an arbitrary suffix costs at most $10^{-2H}$
per row. All resulting decimals are irrational by the entropy bound.

* To attain the exponent, require a zero at every position divisible
  by $s$. Place the starts in different residue classes modulo $s$.
  Round each desired offset down to the $2H$-digit mesh, including
  offset zero. Add one common translation on that mesh from right
  to left, modulo one. In each column exactly one row must have a
  zero, so the incoming carries determine the translation digit
  uniquely. The rounding and final suffix errors together are at
  most $2\cdot10^{-2H}$ in each difference. There are at most
  $s10^{m-\lfloor m/s\rfloor}$ words of length $m$, and $1^s$
  never occurs.
* For $s\le9$ use the same addition, now forbidding a nine in
  every row. Each row forbids only one translation digit per column.
  There is always a choice. This proves sharpness for single digits.
* To omit $9^\ell$, take the exact offsets and a uniform random
  common translation $z$. For each of the $2H-\ell+1$ possible
  starting positions inside a row, mark a bad event if **any** row
  could display $9^\ell$ there, given just those $\ell$ digits of
  $z$. For each row the translated forbidden interval of length
  $1/K$ in the shifted translation meets at most two half-open grid
  cells of that length. Thus the event has probability at most
  $p=2s/K$ and depends only on these $\ell$ digits. Write $P_i$
  for the probability of avoiding the first $i$ events, with
  $P_i=1$ for $i\le0$. Independence from earlier disjoint slots gives
  $P_i\ge P_{i-1}-pP_{i-\ell}$. For $s\le K/(8\ell)$, induction
  gives $P_i\ge cP_{i-1}$ with $c=1-1/(2\ell)$ because
  $p\le (1-c)c^{\ell-1}$. A good translation therefore exists.
  The separating zeros prevent any crossing copy.

## A finite test for the ten digits

**Label** — `conjecture`. For $\pi$ and every $k\ge14$, put
$u=\lceil H/2\rceil$. In one common $u$-digit prefix of $\{qX_n\}$
the integer labels $\lfloor qX_n\rfloor$ contain a complete coset
$b+jq/9$ for $0\le j<9$ and one additional label $r$ with
$3\nmid r-b$. This implies test 2 for $\ell=1$, since each relative
error is less than $10^{-u}/q$. Even infinitely many successes
would suffice. Any eventual single-digit avoider fails eventually.
The numerical cutoff is sample-informed.

For almost every input a stronger property holds eventually. Every
label occurs with the prefix of $u$ zeros. Each required interval has
length $10^{-u}/q$ and contains a full cylinder of length
$D=u+\lceil\log_{10}q\rceil+1$ digits. Testing at $\lfloor N/D\rfloor$
disjoint starts gives failure probability at most
$q\exp(-10^{-D}\lfloor N/D\rfloor)$, summable over $k$.

**Label** — `experiment`. Run [the integer test](../../../../workflows/experiments/pi_nine_grid.py)
with Python and NumPy from the repository root. Conditional on the
tracked decimal file, all $k=14,\ldots,21$ have $q=27$ and pass.
The table gives the **largest** successful depth, a witness prefix,
the coset representative, the extra label and the number of qualifying
(prefix, coset) pairs at that depth.

| $k$ | depth | prefix | $b$ | $r$ | count |
|---:|---:|:---|---:|---:|---:|
| 14 | 3 | 300 | 0 | 4 | 4 |
| 15 | 3 | 010 | 0 | 1 | 88 |
| 16 | 3 | 000 | 1 | 2 | 1293 |
| 17 | 4 | 0021 | 1 | 0 | 6 |
| 18 | 4 | 0012 | 2 | 0 | 391 |
| 19 | 4 | 0000 | 1 | 2 | 7467 |
| 20 | 5 | 09038 | 1 | 2 | 10 |
| 21 | 5 | 00083 | 1 | 2 | 1152 |

The script encloses each tail with 17 digits, verifies that both
bounds give the same six-digit code using the open right endpoint,
and combines label masks from finer cells to coarser ones. Failure
at depth six excludes all greater depths by nesting. The script
also prints the ten individual starts and rechecks them with Python
integers. These small levels do not establish the growing-denominator
equidistribution premise.
