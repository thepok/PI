# Prescribed words across prime multiples of π

**Label** — `proof sketch`, using the [varying-cofactor estimate](20261228-mask-bases.md#exceptional-scales-with-independent-cofactors).
Here an occurrence at position $i$ means the zero-based start in the
fractional digits. The multiplier can depend on the band. There is
no conclusion at multiplier one or at any prescribed fixed prime.

Fix $b\ge2$ and $0<\epsilon<1/4$. For each large $h$, outside
$O_\epsilon(h^2\log^2 h)$ dyadic bands $[P,2P)$, **simultaneously**
at every $i$ in the band and for every
$$
                  b^{i/h}\le M\le b^i
$$
the following holds. Write $\mathcal P_M=\{p\text{ prime}:M<p\le2M\}$.
For every arc $I$ of length $\Delta\ge M^{-1/4+\epsilon}$,
$$
 \#\{p\in\mathcal P_M:\{p b^i\pi\}\in I\}
  =\Delta|\mathcal P_M|\big(1+O_\epsilon(M^{-\epsilon/10})\big).     \tag{1}
$$
In particular this counts every prescribed length-$k$ word at that
exact start in $p\pi$ up to $k=(1/4-\epsilon)\log_b M$.
Discarding $P<h^2$ costs $O(\log h)$ bands and is understood.

There is also a **single-prime** version at shorter word lengths.
Take a common $b^{2P/h}\le M\le b^P$, and put $L=\lfloor\log_b M\rfloor$.
For all but $o(|\mathcal P_M|)$ primes in the interval, every digit
window in $[P,2P)$ of length $N\ge L$ in $p\pi$ has each prescribed
length-$k$ word
$$
     (1+o(1))N b^{-k}\quad\text{times},\qquad
     1\le k\le\log_b\big(L/(\log L)^{1+\epsilon}\big).               \tag{2}
$$
Count only occurrences wholly within the window, allowing overlap.
All errors are uniform in these choices as $h\to\infty$ at fixed
$b,\epsilon$. The power loss in (1) concerns prescribing a word at a
specified position across primes. In (2) we ask for many occurrences
within each window in one stream.

For comparison, [Maynard, Pandey and Radziwiłł, Theorem 1.1, p. 2](https://arxiv.org/pdf/2608.14777#page=2)
give a pointwise exponential-sum estimate with a term $N^{19/24+o(1)}$.
Here an elementary average over frequencies suffices. No estimate from
that preprint is assumed. The interval lower bound
$|\mathcal P_M|\gg M/\log M$ is the usual consequence of the prime
number theorem.

## The arithmetic input

Put $y=b^i\pi$ and $\sigma=\epsilon/8$. On the asserted bands we
have simultaneously
$$
            d\|dy\|>M^{-\sigma}\qquad(1\le d\le M).              \tag{3}
$$
Indeed cover $\log_b M/i\in[1/h,1]$ by ranges $[u,2u]$ starting at
$u=1/h$ and doubling. In each, round $\log_b d/i\le 2u$ up to a
multiple $v$ of $\sigma u/4$. Put $\delta=v/(1+v)$,
$h'=\lceil 8/(\sigma u)\rceil$ and $q=d b^i$. We have
$d\le q^\delta$, $P\le\log_b q\le 4P$ and
$$
 (\delta+1/h')\log_b q\le iv+2i/h'
           \le\log_b d+\sigma\log_b M.
$$
A failure of (3) makes the nearest integer to $dy$ divided by $q$
an exceptional approximation to $\pi$ for $\delta,h'$.
Apply the linked estimate (enlarging the constant in $h'$ if needed).
There are $O_\epsilon(1)$ roundings per range and the costs sum
geometrically to $O_\epsilon(h^2\log^2 h)$.
Using only [Darling, Theorem C and Proposition 3](https://hexagonmath.org/pdf/2612.03143v1#page=6)
instead gives $O_\epsilon(h^4\log^3(2h))$ bands, by rounding $h'$ up
to a power of two and using both dyadic lower endpoints $P,2P$.

For integers $1\le R\le M$, (3) separates $0,y,\ldots,Ry$ modulo
one by at least $M^{-\sigma}/R$. Counting by distance to zero gives
$$
           \sum_{1\le d\le R}\|dy\|^{-1}
                    \ll R M^\sigma\log(2R).                    \tag{4}
$$

## Averaging the prime exponential sums

Let $e(z)=\exp(2\pi\mathrm i z)$, $H=\lfloor M^{1/4-\epsilon/2}\rfloor$,
and let $J$ be any interval in $(M,2M]$. We claim
$$
       \sum_{j=1}^H\left|\sum_{n\in J}\Lambda(n)e(jny)\right|
                       \ll_\epsilon M^{1-\epsilon/6}.           \tag{5}
$$
Use the identity, with $U=M^{1/3}$ and $*$ Dirichlet convolution,
$$
 \Lambda=\mu_{\le U}*\log-\mu_{\le U}*\Lambda_{\le U}*1+
                 \Lambda_{\le U}+\mu_{>U}*\Lambda_{>U}*1 .
$$
It follows from $\log=1*\Lambda$ and $\mu*1$ being the identity.
The third term vanishes here. The first two have a factor
$d\le M^{2/3}$ with coefficients bounded by $M^{o(1)}$, and an
inner interval sum with weight one or logarithm. Geometric summation
and partial summation bound the inner sum by
$O(\log M/\|jdy\|)$. Grouping by $jd$, using the elementary divisor
bound $\tau(l)=l^{o(1)}$ and (4), gives
$$
               \ll M^{o(1)} H M^{2/3+\sigma}.
$$

In the final term group the second and third factors. The two
variables both exceed $U$, and their coefficients have modulus at
most $1+\log(2M)$. Split into dyadic ranges $s\asymp A,t\asymp B$,
$A\le B$, $AB\asymp M$, $A\gg M^{1/3}$. Absorb the absolute values
in (5) with unit weights on $j$. For one such piece write $S$ for
the resulting triple sum. Cauchy–Schwarz in $t$, followed by expansion,
gives
$$
 |S|^2\ll B M^{o(1)}
       \big(HA B+(HA)^2 M^\sigma\big).
$$
Indeed terms with $js=j's'$ contribute $O(B)$ each and have total
multiplicity $O(HA M^{o(1)})$ by the divisor bound. For each nonzero
difference $d=js-j's'$, its multiplicity is $O(HA M^{o(1)})$
since one product determines the other. The $t$-sum on the intersection
of the two product constraints $st,s't\in J$ is bounded by
$O(1/\|dy\|)$, so (4) applies up to $O(HA)<M$.
This yields
$$
 |S|\ll M^{o(1)}
        (H^{1/2}M^{5/6}+H M^{3/4+\sigma/2}).
$$
With the chosen parameters all bounds have the saving in (5), even
after summing the logarithmically many dyadic pieces.

For (1), convolve indicators of the arc extended or trimmed at each
end by $s=M^{-1/4+3\epsilon/4}$ with a smooth nonnegative kernel of
mass one supported on $[-s,s]$. Use the full circle if extension
covers it. The resulting majorant and minorant have means
$\Delta+O(s)$, and Fourier coefficients at $j$ bounded by
$O_D(\Delta(1+s|j|)^{-D})$ for each fixed $D$. This follows by scaling
one fixed smooth bump and integrating by parts. The terms through
$H$ contribute $O_\epsilon(\Delta M^{1-\epsilon/6})$ by (5).
Above $H$ the sum of coefficient bounds is
$O_D(\Delta s^{-1}(sH)^{1-D})$, sufficient by taking $D$ large
in terms of $\epsilon$. The weighted estimate on any subinterval $J$ is
$$
 \sum_{n\in J:\{ny\}\in I}\Lambda(n)
      =\Delta\sum_{n\in J}\Lambda(n)
            +O_\epsilon(\Delta M^{1-\epsilon/6}).
$$ Higher prime powers cost $O(\sqrt M\log^2 M)$,
which is smaller. Remove the prime logarithms by partial summation
to obtain (1).

## All target words in one stream

Set $\ell=\lfloor(\log_b M)/6\rfloor$. For this argument use (1)
with $\min(\epsilon,1/16)$, adding its exceptional bands. Thus at any
fixed start every set of length-$\ell$ words has probability at most
twice its independent uniform-digit probability, for a uniformly
chosen prime in $\mathcal P_M$.

Here are the needed elementary tail bounds for that independent model.
For a fixed word of length $k$, count its starts in a string of length
between $\ell/2$ and $\ell$. Partition the valid starts into consecutive
groups of $k$ starts, with a possible final shorter group. For the
count $Z$ in a group of size $j\le k$,
$$
     \mathbb EZ=jb^{-k},\qquad
     \Pr(Z\ge r)\le 2jb^{-k} b^{-(r-1)}\quad(r\ge1).
$$
For $r\ge2$ the first and last starts have difference $d\ge r-1$ and
$d<k$. For any given pair the probability is at most $b^{-k-d}$
by overlap. Sum over the first start and the possible differences.
Thus $\mathbb E[Z^2\exp(cZ)]\ll\mathbb EZ$ for an absolute $c>0$.
Taylor's bound gives
$\mathbb E\exp(t(Z-\mathbb EZ))\le\exp(Ct^2\mathbb EZ)$
for $|t|\le c$. Groups of the same parity use disjoint digits.
Applying Cauchy–Schwarz to the two parity classes therefore gives
the same estimate with adjusted constants for the total count.
For its mean $\mu_0$ and $0<\eta<1$, exponential Markov in both
directions bounds the relative-error probability by
$2\exp(-c'\eta^2\mu_0)$.

In the range (2), $\mu_0\gg(\log L)^{1+\epsilon}$. Take
$\eta=(\log L)^{-\epsilon/4}$. The error probability is smaller
than every inverse power of $L$, even after multiplying by two to
pass to prime multiples. Union bound over all starts, all lengths
from $\ell/2$ to $\ell$, and all the indicated words. Their total
number is polynomial in $L$, since $P\ge h^2$ and $M\ge b^{2P/h}$
give $P=O(L^2)$. All but a vanishing fraction of the primes pass.

Finally split any longer window of length $N\ge L$ into pieces of
lengths between $\ell/2$ and $\ell$, for instance by balancing
$\lceil N/\ell\rceil$ pieces. The total possible count lost across
cuts is $O(kN/\ell)=o(Nb^{-k})$ uniformly, since
$k b^k/\ell=O((\log L)^{-\epsilon})$. This proves (2).

## A shorter prime interval / finer word tradeoff under Dirichlet GRH

**Label — proof sketch, with (3) and Dirichlet GRH.** The new
[GLn prime-sum theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Hecke/LFunctions/PrimeSums.lean#L7-L10)
has a constant uniform in the character, with a log-conductor factor.
It suggests using character orthogonality on the *whole target arc*,
rather than bounding each additive Fourier frequency separately.
In fact the ordinary Dirichlet case suffices, independently of the
unfinished verification of the giant GLn export: see the separately
[checked Dirichlet GRH](https://math.mit.edu/~drew/shortgrh/) and
the classical GRH estimate in
[Gao–Zhao, (2.3)](https://arxiv.org/pdf/2104.09909#page=4).
No identification of all the GLn Hecke definitions is needed here.

Fix $0<\epsilon<1/3$. With the same unmarked-band convention as
above, choose (3) with $0<\sigma\le\epsilon/8$, using a smaller
fixed parameter there if necessary. Uniformly at every eligible
start $i$, every eligible $M$, every interval $J=(u,u+H]\subset
(M,2M]$, and every circular arc $I$ of length $\Delta$ with
$$
                         H\Delta\ge M^{2/3+\epsilon},
$$
we have
$$
 \#\{p\in J:\ p\text{ prime},\ \{pb^i\pi\}\in I\}
 =\Delta\,\#\{p\in J:\ p\text{ prime}\}
           \left(1+O_\epsilon(M^{-\epsilon/4})\right).          \tag{6}
$$
In particular at $H=M$ the word-length exponent in (1)
increases conditionally from $1/4-\epsilon$ to $1/3-\epsilon$.
For prime intervals of length $M^\theta$ with $\theta>2/3$,
one can prescribe words of length up to
$(\theta-2/3-\epsilon)\log_b M$ (when this is positive).

To prove this put $y=b^i\pi$, $Q=\lfloor H M^{-1/3}\rfloor$.
Dirichlet approximation, reduced to lowest terms, gives
$(a,q)=1$, $1\le q\le Q$ and $|qy-a|\le Q^{-1}$.
By (3), $q>QM^{-\sigma}$. Work with the rational rotation
**centered at the left endpoint of the interval**:
$$
 py = pa/q+u(y-a/q)+(p-u)(y-a/q).
$$
The final term has absolute value at most
$$
 r=H/(qQ)\ll M^{2/3+\sigma}/H=o(\Delta).
$$
Thus the desired count lies between counts for the rational
rotation on extended and trimmed shifted arcs of lengths
$\Delta+O(r)$. Use the full circle if extension covers it.

For either such arc let $S$ be the set of units modulo $q$ lying
in it after multiplication by $a$. Since $a$ permutes the units,
inclusion-exclusion over divisors of $q$ gives
$$
 |S|=(\Delta+O(r))\varphi(q)+O(\tau(q)).
$$
The indicator of $S$ on $(\mathbb Z/q\mathbb Z)^\times$ has character
coefficients $c_\chi$ with principal coefficient $|S|/\varphi(q)$.
By Parseval and Cauchy–Schwarz,
$$
                 \sum_\chi |c_\chi|\le\sqrt{|S|}.
$$
This avoids a loss of one inverse arc length from counting
the residue classes separately. All primes in $J$ are units
because $q\le M^{2/3}<M$. For every nonprincipal character,
the GRH prime-sum estimate and partial summation give
$\left|\sum_{p\in J}\chi(p)\right|\ll\sqrt M\log^2 M$ uniformly
in $q$; an imprimitive character has the same values here as
its inducing character. The prime count in $J$ is
$\gg H/\log M$ by the principal GRH prime estimate, since
$H\ge M^{2/3+\epsilon}$. The error relative to the main term
$\Delta\,\#\{p\in J\}$ from nonprincipal characters is therefore
$$
 \ll \log^3 M\sqrt{\frac{Mq}{\Delta H^2}}
 \le \log^3 M\sqrt{\frac{M^{2/3}}{\Delta H}}
 \ll_\epsilon M^{-\epsilon/4}.
$$
Here $|S|\ll\Delta q$ follows from the preceding arc count,
$\Delta q\gg M^{1/3+\epsilon-\sigma}$ and $\tau(q)=q^{o(1)}$.
The errors from the arc displacement and from the principal
coefficient are respectively $O(r/\Delta)$ and
$O(\tau(q)/(\Delta\varphi(q)))$, both smaller. This proves (6).
The argument uses no cancellation of a character sum at a
single specified multiplier.

Finite arithmetic controls: 43,375 reduced-residue arc counts
for $2\le q\le75$, all unit multipliers and 25 arcs with endpoints
on the seventeenths grid, tested the inclusion-exclusion error
bound $2\tau(q)$. A further 11,808 exact rational phase comparisons
tested the centered displacement on translated intervals. These
are tests of the finite steps, not an independent Lean proof of (6).

**Denominator tuning limit.** With only the centered arc
displacement and the character $\ell^1$ bound used above,
choosing another denominator cannot give a fixed-power gain
over (6). In fact (3), for $q\le M$, gives
$|y-a/q|>M^{-\sigma}/q^2$. The displacement budget
$H|y-a/q|\ll\Delta$ thus requires
$q\gg (HM^{-\sigma}/\Delta)^{1/2}$, while making
$\sqrt{Mq/(\Delta H^2)}$ small, even ignoring logarithms,
requires $q\ll\Delta H^2/M$. Together these budgets require
$H\Delta\gg M^{2/3-\sigma/3}$. Taking the separation loss
arbitrarily small explains the $1/3$ exponent at $H=M$.
This is a limitation of the two error estimates, not of actual
prime distribution. Reopen for a power improvement only with
cancellation in the character-weighted error or an arc argument
avoiding worst-case displacement.

**Transfer limit.** The estimates use the same arithmetic
separation (3) as the preceding argument, not a phase at
multiplier one. In particular the [three-pair sparse Subspace-Theorem
control](20261227-sparse-subspace.md) satisfies (3) at sufficiently
late starts for each fixed $h$. Indeed for $D=db^i$ and the nearest
integer $a$ to $Dx$, the archimedean forms $D,Dx-a$ and the
coordinate forms at primes dividing $b$ have product at most
$d\|d b^i x\|$. If (3) fails then this is at most $M^{-\sigma}$,
while $D\le M^{h+1}$ and the vector height is $O_x(D)$.
The integer Subspace Theorem therefore places the violating
pairs on finitely many rational lines; $a/D\to x$ excludes each
of them eventually. GRH is independent of the choice of real,
so (6) also holds for this control on those starts.
It improves the prime-multiplier companion but does not choose a
fixed multiplier or settle a new recurrent digit pair of $\pi$.
Reopen for that purpose only with a bound that couples such
a prime sample to the actual unmultiplied decimal cylinder.

Research funded by Marcel Richter (thepok).
