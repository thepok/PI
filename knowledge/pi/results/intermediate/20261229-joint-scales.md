# How often the joint prefix radical reaches the larger exponent

**Proof sketch conditional on ordinary abc**, with the same period
input as [prefix radicals](20261229-prefix-radicals.md). Let $L(X)$
denote the base-$b$ log radical of all the nonzero integer prefixes
of $\pi,1/\pi$ through fractional position $X$, including integer
parts as there. For each $9/8\le\gamma\le5/4$ there is $c>0$ such
that for every $n$,
$$
 \#\{1\le j\le n:L(2^j)\ge c2^{\gamma j}\}
 \ \ge\ \frac{(3/2-\gamma)^2}{\gamma(\gamma-1)}n-O(1).       \tag{1}
$$
In particular the $5/4$ exponent holds on at least one fifth of
the dyadic scales, up to bounded error. There is also a tradeoff,
writing $a,d$ for the liminf and limsup of $\log L(X)/\log X$,
$$
                       d\ge \frac{2a}{4a-3}.                  \tag{2}
$$
Thus attaining the smaller exponent $9/8$ even in the liminf
would force the larger exponent up to at least $3/2$ in the limsup.

Write $L_j=L(2^j)$, let $D_j$ count all nonzero fractional digits
of the two streams through $2^j$, and $J_j=D_j-D_{j-1}$. The
inclusion-exclusion estimate and local product bound of prefix
radicals give, for all sufficiently large $j$,
$$
 D_j\gg 2^{j/2},\qquad J_j\ll (L_j/2^j)^2,
 \qquad D_j(L_j/2^j)^2\gg2^j.                                \tag{3}
$$
Indeed the quarter-to-end count dominates $J_j$, and the square
root estimate for that count applies even if bounded since
$L_j\gg 2^j$. We use monotonicity of $L_j$ throughout.

Call $j$ good if $L_j\ge c2^{\gamma j}$. First take $\gamma<5/4$
and put $f=(3/2-\gamma)^2/(\gamma(\gamma-1))$, $\beta=3-2\gamma$.
If $n$ is bad then $D_n\gg c^{-2}2^{\beta n}$. Some suffix
$[k,n]$ with $k\ge k_0=\lceil\beta n\rceil$ must have at least
fraction $f$ good indices. Otherwise for every such $k$ the first
bad index $k+r\ge k$ satisfies $r\le f(n-k+1)$. By (3),
$$
 J_k\ll c^2 2^{2((\gamma-1)k+\gamma f(n-k+1))}.
$$
The exponent decreases geometrically in the sense that increasing
$k$ by one subtracts the fixed positive number
$2(\gamma f-\gamma+1)$. At $k=\beta n$ the exponent equals
$\beta n+2\gamma f$. Summing and using $D_{k_0-1}\le 2^{k_0}$
contradicts the lower bound for sufficiently small fixed $c$.
Remove that suffix, or just the final index if good, and repeat
backwards down to a fixed cutoff. This proves (1) below the endpoint.

At $\gamma=5/4$ put $P_j=2^{-j/2}D_j-Ac^2$ with $A$ sufficiently
large and then $c$ sufficiently small. By (3), $P_j$ is bounded
below by a positive constant for large $j$. For any bad $j$,
$P_j\le 2^{-1/2}P_{j-1}$, since the newly added digits cost
$O(c^2)$ after normalization. For $g\ge1$ consecutive good
indices $s+1,\ldots,s+g$ immediately followed by a bad index,
$$
 D_{s+g}-D_s\ll \sum_{k=s+1}^{s+g}(L_{s+g+1}/2^k)^2
                  \ll c^2 2^{s/2+5g/2}.
$$
It follows that
$P_{s+g}\le 2^{-g/2}P_s+O(c^2 2^{2g})\le 2^{2g}P_s$.
For any endpoint $n$ that is bad, multiply these estimates over
all good runs and bad indices after a fixed cutoff. With $G$
good indices through $n$ this gives
$1\ll 2^{2G-(n-G)/2}$ and hence $G\ge n/5-O(1)$.
A final run of good indices only improves the bound.

Finally $a,d$ may be computed on dyadic scales by monotonicity.
Fix $d'>d$ and $a'>a$, and choose arbitrarily large $n$ with
$L_n\le 2^{a'n}$. From (3)
$$
 2^{(3-2a')n}\ll D_n\ll 1+\sum_{k=1}^n
     \min(2^{2(d'-1)k},2^{2a'n-2k})
 \ll 2^{2a'(1-1/d')n},
$$
splitting at $k=a'n/d'$. Taking limits yields (2).
No prescribed digit or unconditional radical exponent follows.

## Sharpness at the level of the counting estimates

The following abstract sequences obey (3) and monotonicity. They
are not asserted to arise from actual prefix integers. Fix
$1/2<\lambda\le1$, $1<R\le2\lambda$. Start with a large integer
$t_0$, take $t_{i+1}=\lfloor R t_i\rfloor$, and in each band
$t=t_i\le j<t_{i+1}$ set
$$
 J_t=\lfloor 2^{\lambda t}\rfloor,\qquad
 J_j=\lceil 2^{j-\lambda t}\rceil\quad(j>t),\qquad
 D_j=\sum_{k\le j}J_k,\qquad
 L_j=\max_{k\le j}2^k\sqrt{J_k},
$$
starting the sums and maxima at $t_0$. Here
$D_j\asymp 2^{\lambda t}$ since $j\le2\lambda t$ and the
earlier bands have geometrically smaller total contributions. Thus
(3) holds and
$$
 L_j\asymp \max(2^{(1+\lambda/2)t},2^{(3j-\lambda t)/2}).
$$
Indeed any contribution from a previous band is at most a constant
times $2^{(1+\lambda/2)t}$, since at $k<t$ belonging to the band
starting at $u$ one has $(3k-\lambda u)/2\le5k/4$ by $k\le2\lambda u$.

For (1) take $\lambda=1$ and $R=1/(3-2\gamma)$. In each band
the good indices extend to $3t/(2\gamma)+O(1)$ and there are at
most $O(1)$ further good indices near the end. At the ends of the
bands their cumulative proportion tends to
$(3/(2\gamma)-1)/(R-1)$, exactly (1), for any fixed threshold
$c>0$. For (2) take $R=2\lambda$. The two terms in the maximum
cross at $j=(2+2\lambda)t/3$, inside the band. Hence
$d=1+\lambda/2$ and $a=3d/(4d-2)$, attaining equality throughout
the tradeoff range $5/4<d\le3/2$. The remaining case $a=d=5/4$
is attained by $J_j=\lceil 2^{j/2}\rceil$ and the same cumulative
definitions of $D_j,L_j$. In particular both endpoint
exponents from the original argument are optimal for these inputs.
