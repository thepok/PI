# Thirty-five digits of uniform readings and the signal at digit thirty-six

**Label** — proof sketch with an exact finite check. These are decimal
digits of the **rational approximants**, tested jointly with actual
digits of $\pi$. We use the asymptotic expansion and the external
curve-period irrationality exponent input as in
[second cutoff](20261229-second-cutoff.md). Take the modified Salikhov
rationals $y_n$, $m_n=\lfloor n\omega\rfloor$, $\omega=5.87027448\ldots$.
For integers $N\le n<2N$ put $p=m_n+d$ and use a fixed stride $s\ge1$
and fixed length $t\ge1$. Read
$$
 x_j=\{10^{m_{n+sj}+d}y_{n+sj}\},\qquad D_j=\lfloor M x_j\rfloor,
 \qquad 0\le j<t .
$$
For $M=10^b$ this reads $b$ decimal digits from each rational,
beginning just after its own position $m_{n+sj}+d$. Write $\mathbb E$
for the uniform mean over these $n$.

## How many digits decouple

Fix $A>0$, an integer $a\ge1$ and an integer
$M\ge2$ dividing $10^{\lfloor6as\omega\rfloor}$. Use integer offsets
$$
 0\le d\le A\log_{10}N,\qquad
             d\ge a\log_{10}N\quad\text{if } a\ge2.
$$
For every $\epsilon>0$ and **any one** function $|w(p)|\le1$,
all but a bounded number of these offsets satisfy
$$
 \max_{v\in\{0,\ldots,M-1\}^t}
   \left|\mathbb E\big[w(p)(\mathbf1_{D=v}-M^{-t})\big]\right|
                         \le\epsilon .                         \tag{1}
$$
The bound on the exception count depends on the fixed parameters
and tolerance, uniformly in $N$ and the weight. The function can
depend on $N$, but must be the same across offsets. In particular
one can use the indicators of **all** true $\pi$ words of any fixed
length starting just after position $p$, taking a finite union of
exceptional sets. The assertion is absolute, including for rare words.
No independence of successive $\pi$ digits is assumed.

For stride one this gives **35 digits** throughout the range and
**70 digits** once $d\ge2\log_{10}N$. The following distinctions
hold even without selecting on rotation intervals.

| Offset range | Readings | Width satisfying (1) | First width failing (1) | Length of a true $\pi$ word sufficient to detect failure |
| --- | ---: | ---: | ---: | ---: |
| $0\le d\le 2\log_{10}N$ | 7 | 35 | 36 | 60 |
| $2\log_{10}N\le d\le3\log_{10}N$ | 13 | 70 | 71 | 140 |

For the failure statements there is a fixed positive tolerance
at which the simultaneous tests over the indicated true words and
rational readings fail for **all but a bounded number** of offsets.
The witnessing words may depend on $N,d$. The marginal law without
a true word is a different question. For fewer than seven readings
there is no finite width limit in the first range.

This sharpens [relative boxes](20261229-relative-boxes.md) for fixed
lengths by working at individual offsets and against the actual word,
with no entropy assumption. It gives no guarantee for a particular
offset such as zero. Neither row rules out an eventual two-digit
alphabet for $\pi$.

## Bessel's inequality at common decimal positions

Fix an increment profile $\Delta_j=m_{n+sj}-m_n$. This restricts
$\{n\omega\}$ to an interval $I$ in a finite partition. For an integer
vector $k\ne0$ form
$$
 R(X)=\sum_{j<t} k_j 10^{\Delta_j} X^j,\qquad
 \lambda=\alpha/\Lambda,\qquad \ell=\operatorname{ord}_{\lambda^s}R
$$
with the small and large characteristic roots as in
[grid words](20261228-grid-words.md). Put $e(u)=\exp(2\pi i u)$.
We first show that for $\ell<a$, and any fixed $\eta>0$,
$$
  \left|\mathbb E\big[w(p)\mathbf1_I(\{n\omega\})e(k\cdot x)\big]\right|
                          \le\eta                              \tag{2}
$$
apart from boundedly many offsets.

Use vectors on the integer positions $p$ from $m_N$ through
$m_{2N}+\lceil A\log_{10}N\rceil$ with inner product normalized
by $1/N$. The vector $v_d$ equals
$\mathbf1_I(\{n\omega\})e(k\cdot x)$ at $p=m_n+d$ and zero elsewhere.
Its squared norm is at most one. For $d>d'$ a common position requires
$m_{n+r}-m_n=d-d'$ with $r\ge1$. There is at most one such $r$,
since $|r\omega-(d-d')|<1$ and $\omega>5$. We have $r=O(\log N)$.
The overlap, including both profile conditions, cuts $\{n\omega\}$
into boundedly many intervals. Trimming the ends costs $O(r/N)$.

The phases on the overlap have **exactly the same**
$R(1)10^p\pi$ term. Use the [full expansion](20261229-second-cutoff.md#why-the-power-is-two)
to order $L>A+a+3$. For the earlier index the remaining phase is
$$
 -10^{d-\{n\omega\}}\Re\big(e(n\tau)G(n)\big)
             +O(10^d N^{-L-1}),\qquad
 G(n)=c\sum_{j<t} k_j10^{\Delta_j}\lambda^{sj}
                       \sum_{u=0}^L z_u(n+sj)^{-u},
$$
where $\tau=\arg(\alpha)/(2\pi)$, $c\ne0$, $z_0=1$, $z_1\ne0$.
For the later index replace $G(n)$ by $\lambda^r G(n+r)$.
If $\ell=0$ the leading term of $G(n)$ is $cR(\lambda^s)$.
Otherwise it is
$$
   c z_1(-s)^\ell ((X\partial_X)^\ell R)(\lambda^s)n^{-\ell-1}.
$$
Indeed in each inverse power the sums over powers of $j$ below
degree $\ell$ vanish. The first surviving term comes from $u=1$.
Write $b=0$ if $\ell=0$ and $b=\ell+1$ otherwise. Then
$N^b(G(Nv)-\lambda^r G(Nv+r))$ has modulus bounded away from zero
and bounded derivatives of each fixed order on $[1/2,3]$. Its leading
term is a nonzero constant times $(1-\lambda^r)v^{-b}$ with error
$O((1+r)/N)$ in every fixed derivative order.

The [polynomial frequency estimate](20261229-second-cutoff.md#oscillations-at-polynomial-frequencies)
now gives $\langle v_d,v_{d'}\rangle=o(1)$ whenever
$10^d N^{-b}\to\infty$. To see why boundedly many exceptions suffice,
suppose their number in (2) tends to infinity on a subsequence.
Choose any fixed $J$ largest exceptions. Even the smallest of these
is a diverging distance above the lower endpoint, so the off-diagonal
entries of their Gram matrix tend to zero. Bessel's inequality with
this Gram matrix gives
$$
 J\eta^2\le(1+o(1))\|\bar w\|^2\le\omega+o(1),
$$
a contradiction for sufficiently large fixed $J$. For $s=1$, one
reading and $d$ between $D\to\infty$ and $(\log_{10}N)/20$, one
can sum the squared correlations over **all** these offsets with
the same upper bound. Indeed [the short frequency bound](20261228-grid-words.md#a-uniform-oscillatory-estimate)
and the first-order error give off-diagonal entries
$O_k(10^{-d/4}+10^d/N+(\log N)/N)$ for $d>d'$. The off-diagonal
absolute row sums tend uniformly to zero.

## Which characters survive rounding

The primitive minimal polynomial $P_s$ of $\lambda^s$ has degree
six and equal constant and leading coefficients. The six root
ratios for $s=1$ are distinct and conjugate by
[the minimal polynomial calculation](20261228-grid-words.md#why-the-threshold-is-exactly-seven).
They come in three pairs distinguished by absolute value.
Within each conjugate pair the quotient of the two numbers is a
nontrivial power of $e(\tau)$, of infinite order. Thus taking
powers preserves distinctness and the reciprocal pairing.

If $\ell\ge a$, remove the first active monomial factor
$10^{\Delta_i}X^i$ from $R$, obtaining $V=P_s^a Q$ with
$Q\in\mathbb Z[X]$ by primitivity. At either prime $q=2,5$ use
$$
 \nu(F)=\min_j(v_q(F_j)-s\omega j).
$$
This is additive on products, since irrationality makes the
minimizer unique in each factor and prevents cancellation at their
sum. We have $\nu(V)>-1$ from the increments and
$\nu(P_s)\le v_q(P_{s,0})-6s\omega$. Since $k_i=P_{s,0}^a Q_0$,
$$
                   v_q(k_i)>6as\omega-1 .
$$
Thus $M\mid k_i$. This step uses both primes separately.

Consequently the Fourier coefficient of any cell product at this
mode is zero. Convolve with a product Fejér kernel, retaining all
such zeros. For a fixed convolution order, (2) now handles every
nonconstant term, and the constant coefficient is $M^{-t}$.
To justify removing the smoothing, the unweighted one-coordinate
laws approach uniform measure to every fixed tolerance outside
boundedly many offsets. Indeed a monomial cannot vanish at
$\lambda^s$, so (2) and continuous upper and lower approximations
apply. Hence a prescribed thin neighborhood of all the boundaries
has mass at most its summed marginal lengths plus any fixed
tolerance, again with boundedly many exceptions. Away from this
neighborhood the convolutions converge uniformly. Choose the
neighborhood, then the order, then the finite list of tolerances
in (2). This proves (1), including exact ties. The same reasoning
applies to any fixed bounded function of these cells whenever we
retain its surviving Fourier terms. For $t\le6$ there are no
nonconstant resonances even for $a=1$, hence no width constraint.

## Where the true decimal word enters at the next digit

Now take $a=1,2$ respectively in the two rows of the table and
$s=1$, $t=6a+1$. Use $P=P_1$ with positive leading coefficient,
$V=P^a$, and the profile $\delta_j=\lfloor j\omega\rfloor$.
Put $B=\delta_{6a}$, $M=10^{B+1}$ and define
$$
 L=\operatorname{lcm}_{j<t}
       \frac{10^{\delta_j}}{\gcd(V_j,10^{\delta_j})},\qquad
 H_j=L V_j/10^{\delta_j},\qquad K=L V(1).
$$
Here $H$ is primitive, no $H_j$ is zero, $v_5(H_0)=B$ and
$v_5(H_j)\le B$ for all $j$. Consider
$$
 F(x)=e\left(\sum_{j<t} H_j D_j/M\right),\qquad
 w(p)=e(-K10^p\pi).
$$
The uniform cell mean of $F$ is zero. Its Fourier support lies in
$k\equiv H\bmod M$ coordinatewise by summing the translated cells.
At any profile, multiplicity at least $a$ forces
$\sum k_j10^{\Delta_j}X^j$ to be proportional to $V$ by degree.
In particular
$$
                 V_j k_0=V_0 k_j10^{\Delta_j}.
$$
If $\Delta_j=\delta_j+1$ anywhere, this is impossible at five,
since the valuations of $k_0,k_j$ are the same as those of $H_0,H_j$.
Thus only the base profile $\Delta=\delta$ contributes. Its limiting
proportion is $\mu=\min_{j<t}(1+\delta_j-j\omega)>0$ by irrational
rotation. The surviving vectors are precisely $k=uH$ with
$u\equiv1\bmod M$, by primitivity. Their coefficients are
$c_u=c_1/u^t$, from integration over each cell, where
$$
 |c_1|=\prod_{j<t}\left|\frac{M\sin(\pi H_j/M)}{\pi H_j}\right|
       \ge\prod_{j<t}\frac{7\operatorname{dist}(H_j,M\mathbb Z)}
                                  {11|H_j|}.
$$
The inequality uses concavity on the half-period and $\pi<22/7$.
The sum of absolute coefficients other than the first among these
survivors is at most $4(2/M)^t |c_1|<0.01|c_1|$.

On the base profile the leading mode satisfies
$$
         w(p)e(H\cdot x)=1+O(10^d N^{-a-1})
$$
by the expansion with $\ell=a$. For any fixed error tolerance we
can drop boundedly many offsets just below and including the
upper endpoint to make that error small. Apply the same Fejér
argument as for (1) with (2) for the other modes of multiplicity
below $a$. The multiplier on the leading mode tends to one with
the convolution order, while the other surviving modes are
bounded by the absolute sum just given. With errors sufficiently
small this yields $|\mathbb E[w(p)F(x)]|\ge0.98\mu|c_1|$
outside boundedly many offsets.

Replace $w$ by $w_r(p)=e(-K\lfloor10^r\{10^p\pi\}\rfloor/10^r)$.
This costs at most $2\pi |K|10^{-r}$. The following lower bounds
hold outside boundedly many offsets in the respective rows.

| $a$ | $B$ | $r$ | $\mu$ | $\lvert c_1\rvert$ | $\lvert\mathbb E[w_r F]\rvert$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 35 | 60 | $>0.129$ | $>7.8\cdot10^{-10}$ | $>9\cdot10^{-11}$ |
| 2 | 70 | 140 | $>0.03$ | $>1.5\cdot10^{-31}$ | $>4\cdot10^{-33}$ |

Run `python workflows/experiments/pi_offset_width.py` for the
rational checks. It brackets $\Lambda$ using the cubic of grid words
and uses $\Lambda|\alpha|^2=2048/108$ to bound $\omega$.
The table gives analytic bounds.

Since $w_r$ is a function of one true word, expanding $w_r$ and
$F$ on their cells bounds the signal by $10^r M^t$ times the maximum
error in (1) over true word indicators. This proves the claimed
failure. It rules out a product with **uniform** rational symbols.
It does not refute a product of the two empirical marginals.

## Test on a replacement constant

Take $x_*=3+\sum_{i\ge2}10^{-i^2}$, which has just three recurrent
pairs. Round $x_*+y_n-\pi$ to $m_n+n$ decimal places. For these
rationals and center $x_*$ the expansion to every fixed order
survives. The overlap calculation still cancels the common term,
and the same two transition statements hold with $x_*$ in the
weight. In fact $w_r(p)=1$ on a proportion tending to one for this
control, as each fixed window misses the square positions outside
a vanishing fraction. Here the signal already appears in the
unweighted rational law. Distinguishing that possibility for
$\pi$ needs information on the shared decimal phase beyond the
difference estimates.
