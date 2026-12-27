# Prime dilations recover the entire diagonal outside an exponentially small set

**Label** — `proof sketch`. This is a different regime of the
[dilation and carry test](20261227-dilated-residues.md). The allowed
offsets from each diagonal and the number of diagonals both grow
exponentially. The carry can be **any** integer from zero to one
less than the dilation. For most prime dilations, every surviving
multiplier lies exactly on a diagonal and is a genuine hit there.
The result holds for arbitrary target sets with a cardinality
constraint. For the original modulus $5^n$ the constraint permits
the entire three-pair language.

The arithmetic information in this theorem controls all the false
hits together. A separate conjecture below on actual $\pi$ would
give entropy above one bit per digit, in particular at least five
recurrent pairs for every fixed positive integer multiple.

## An exact ray statement

Fix $a,b,h,r>1$ and $0\le \sigma\le 1$. Put
$$
 D=2^{\lfloor\sigma n\rfloor},\qquad M=10^n/D,\qquad
 T=\lfloor b^n\rfloor,\quad H=\lfloor h^n\rfloor,\quad R=\lfloor r^n\rfloor,
 \qquad \mathcal P=\{p\ \text{prime}: T/2\le p\le T\}.
$$
Require
$$
        h<b,\qquad hb^3<10/2^\sigma,\qquad ra<b.                \tag{1}
$$
Take any $A\subseteq\mathbb Z/M\mathbb Z$ of size $\le a^{n+o(n)}$.
Take any $R$ integer centers $q$ and an arbitrary real translation
$\theta_q$ per center. For $p\in\mathcal P$ and $|u|\le H$, take
$k=pq+u$. Count the triple $(p,q,u)$ if
$$
 \lfloor M(k\pi+p\theta_q)\rfloor \equiv pQ+c\pmod M,
        \qquad Q\in A,\quad 0\le c<p .                           \tag{2}
$$
Call $q$ genuine if $\lfloor M(q\pi+\theta_q)\rfloor\bmod M\in A$.
For all sufficiently large $n$, the triples in (2) consist of

* **all** $(p,q,0)$ with $q$ genuine, and
* at most $R|A|$ other triples **in total**.

Thus outside an exponentially small fraction of primes the exact
list of genuine centers is recovered simultaneously, with no false
multipliers anywhere in the indicated intervals. The exceptional
prime set can depend on the centers, targets and translations. The
prime number theorem gives $|\mathcal P|\asymp b^n/n$.

**Proof.** We use the irrationality exponent two for $\pi$ from the cited preprint via the one-term estimate in the
[five-adic sieve](20261227-five-adic-sieve.md). Indeed the same result
holds for any $x$ with $\|v x\|\ge |v|^{-1-o(1)}$ for large $|v|$.
For each fixed $q,Q$ rewrite a successful congruence as
$$
   (pq+u)x+p\theta_q=w+p(Q+y)/M,\qquad 0\le y<1,\quad w\in\mathbb Z .
$$
For two witnesses form $\Delta=p'u-pu'$. We obtain
$$
 |\Delta|\le 2TH,\qquad |\Delta x-(p'w-pw')|< T^2/M .
$$
Condition (1) excludes every nonzero $\Delta$, since the product
$2HT^3/M$ is exponentially small, and bounded nonzero $\Delta$
are harmless. Consequently $p'w=pw'$ too. This proves that $u/p$
and $w/p$ are both constant across that group. A repeated prime
cannot give different $u$. If there are two distinct primes, both
ratios are integers. Since $|u|<p$, necessarily $u=0$, and division
of the witness equation by $p$ shows that $q$ is genuine. Conversely
a genuine $q$ supplies (2) at $u=0$ at every prime by multiplication
and taking the floor. Every remaining triple therefore costs a
different $(q,Q)$. This proves the assertion.

For example, take $\sigma=1$, $a=1.62$, $r=1.01$, $h=1.02$, $b=1.66$.
Condition (1) holds. The residues of all decimal words on two letters
with one letter isolated have size $O(\varphi^n)\le a^{n+o(n)}$.
Take $q=Dj$ for $1\le j\le R$ to include the rays
$2^n m10^s$ for every fixed $m$ and $0\le s\le\log_{10}(R/m)$.
Thus the conclusion applies directly at modulus $5^n$ with an
exponentially growing neighborhood of every such ray.

There is also a version with **all** $1\le k\le pR$ and no prescribed
centers. Take a single center zero and $|u|\le TR$, retaining positive
$u\le pR$. Replace (1) by $a<b$, $rb^4<10/2^\sigma$. The proof
shows that two distinct primes for one $Q$ force $u/p$ to be an
integer in $[1,R]$ and $w/p$ integral. Thus at most $|A|$ triples
in total differ from the full list $k=pj$ for genuine $1\le j\le R$.
For instance $a=1.62$, $b=1.63$, $r=1.18$, $\sigma=1/5$ work, and
$r>2^\sigma$ again permits all fixed multiples of $D$.

## An entropy test with arbitrary carries

Here set
$$
 \sigma=1/10,\quad a=2.02,\quad b=2.06,\quad h=1.04,\quad r=1.01 ,
 \qquad q=Dj\ (1\le j\le R),\qquad\theta_q=0.
$$
For an $n$-digit word $W$ and $0\le i<n$, form the empirical conditional
entropy $E_i(W)$, in natural logs, of the next digit given its previous
$i$ digits. Sample the next position uniformly from $i+1,\dots,n$.
Use $A$ consisting of residues modulo $M$ of **all** words with
$$
     E_i(W)\le\log a\quad\text{for some }0\le i\le
                                \lfloor(\log_{10}n)/2\rfloor .
$$
This set has size $\le a^{n+o(n)}$. For each order $i$ there are
at most $(n+1)^{10^{i+1}}$ count tables. Given the first $i$ digits,
the list in chronological order of successors to each context
determines the word. The product of multinomial counts for these
lists is at most $\exp((n-i)E_i)$, by the multinomial theorem with
the empirical proportions. Summing gives the claim.

Write $C_n(x)$ for the total successful triples in (2) with $x$
in place of $\pi$. A **finite-falsification version** of the
proposed target bound is
$$
             C_n(\pi)\le\sqrt n\,|\mathcal P|\qquad(n\ge4).      \tag{3}
$$
**Label** — `conjecture`. The weaker $C_n(\pi)=o(n|\mathcal P|)$
suffices below. For Lebesgue almost every $x$ there are eventually
no hits at all. The probability of any given triple is at most
$p|A|/M$. Thus the union bound has exponential base at most
$rh b^2 a\, 2^\sigma/10<0.97$. This does not prove (3) for $\pi$.
The ray theorem gives, for the number $B_n(\pi)$ of genuine centers,
$$
 0\le C_n(\pi)/|\mathcal P|-B_n(\pi)\le \exp(-\Omega(n)).
$$
In particular this identifies exactly which part of the mean remains
open. There is no independence between primes on the diagonal.

**Consequence.** Let $W_n(m)$ be the first $n$ fractional digits of
$m\pi$. The weaker proposed bound gives $B=B_n(\pi)=o(n)$ and
$$
 E_i(W_n(m))\ge\log 2.02-o(1)
 \quad\text{uniformly for }1\le m\le R10^{-B},\quad
 0\le i\le\lfloor(\log_{10}n)/2\rfloor .                         \tag{4}
$$
This includes exponentially growing ranges of multipliers.

Indeed the $B+1$ indices $j=m10^s$, $0\le s\le B$, are distinct
and in range. For at least one of them $q=Dj$ is not genuine.
Since $MD=10^n$, the residue of the $n$-digit word starting $s$
places later in $m\pi$ lies outside $A$. Its conditional entropy
therefore exceeds $\log 2.02$ at every tested order.

In moving the window by $s$ places the empirical joint laws of
context and next digit change by total variation $\tau\le s/(n-i)$.
Their conditional entropies differ by at most
$h_2(\tau)+\tau\log 10$, where $h_2$ is binary entropy in nats.
Indeed split both laws as a common part of mass $1-\tau$ and a
remainder of mass $\tau$. Conditioning also on the part reduces
entropy by at most $h_2(\tau)$, and each remainder has conditional
entropy between zero and $\log 10$. This proves (4) without any
factor depending on the context count.

Fix $m$ or choose any sequence of multipliers in this range.
Every subsequential limit of the empirical block distributions
is stationary by the endpoint error. Its entropy on length-$L$
blocks is at least $L\log 2.02$ by (4) and the chain rule.
Consequently the $\lceil 2.02^L\rceil$-th most frequent length-$L$
block has frequency bounded away from zero as $n$ tends to infinity
for every fixed $L$. Otherwise some limit would have support
of size strictly smaller than $2.02^L$. This gives at least three
recurrent digits and five recurrent pairs. It also excludes
zero-entropy controls containing every word, for instance a stream
of successively longer zero runs interrupted at position $2^{j^2}$
by the $j$-th finite word in length-lexicographic order, using each
word recurrently by containment in longer words. The inserted digits
have density zero. The test fails on every two-letter tail, including
the shifted-block control satisfying the arithmetic input.

## Experiment

**Label** — `experiment`. Run [pi_prime_mask.py](../../../../workflows/experiments/pi_prime_mask.py)
with standard Python. In this range the entropy order is zero,
$R=H=1$, and the center is $D$. Given a residue $z$ on the left
of (2), loop over $0\le v<p$ and $0\le j<D$ testing
$\lfloor(z+Mv)/p\rfloor+jM$ as an $n$-digit word. These are all
the possible lifts. Entropy is tested by integer powers, and the
floors use alternating Machin bounds. The control
$3+\sum_{j\ge1}10^{-2^j}$ gives the central hit at every prime
at every tested level. Its shifted central hits eventually violate
(3), as do those of any eventually binary expansion.

| $n$ | primes | genuine centers | $C_n(\pi)$ | nonempty primes | hits with $u\ne0$ |
|---:|---:|---:|---:|---:|---:|
|3|2|1|6|2|4|
|4|3|0|6|3|4|
|5|5|0|7|5|5|
|6|9|0|5|5|3|
|7|16|0|3|3|1|
|8|29|0|1|1|1|
|9|54|0|4|4|4|
|10|96|0|6|6|5|
|11|188|0|1|1|1|

The bound fails at three and holds with equality at four. The finite
conjecture is calibrated on this sample. Its unbounded content, even
in the weaker form, is open.
