# One real word at the exact cutoff, even given binary residues

**Label** — `proof sketch`, conditional on the arithmetic inputs below.
Use the actual modified Salikhov rational
$y_n=-c_n/q_n=-a_n/b_n$, and put $m_n=\lfloor\omega n\rfloor$
as in [cutoff words](20261229-cutoff-words.md). For $L=10^k$ read
$$
 X_n=\{10^{m_n}y_n\},\qquad V_n(k)=\lfloor L X_n\rfloor .
$$
For $y_n=P_n/A_n$ with $A_n>0$ this is exactly the integer
$\lfloor L((10^{m_n}P_n)\bmod A_n)/A_n\rfloor$. Use uniform
$N\le n<2N$ and natural logarithms for entropy.

* For **every** $k\to\infty$ with $k\le\frac12\log_{10}N$ and
  fixed $\epsilon>0$, any list of at most $L^{2/3-\epsilon}$
  words contains $V_n(k)$ with probability $O_\epsilon(1/k)$.
  Thus $\mathcal H(V_n(k))\ge(2/3-o(1))\log L$.
* For all but $o(\log\log N)$ of the widths $k=1,2,4,8,\ldots$
  in that range, $\mathcal H(V_n(k))=(1-o(1))\log L$.
  If the word entropy of $\pi$ is zero, every individual word
  has probability at most $L^{-1+o(1)}$ for **all** the growing
  widths in range.
* Even after revealing residues of the odd parts of **both** coefficients
  and a substantial part of the index, a list of the first size has
  success probability $o(1)$ for $k=\lfloor a\log_{10}N\rfloor$,
  $0<a\le10^{-7}$. The precise information and a version at larger
  widths are below.

These are results at one start on each rational, with no averaging
over starts on that rational. They do not give a lower bound for
the time words of one fixed bit or two fixed digits in cutoff words.
The first two assertions use the signed asymptotic and hold also for
its translated controls. The binary conditioning uses the actual
arithmetic of the two coefficients.

## Rotation packing

Use the constants $\lambda=\alpha/\Lambda$, $\rho=|\alpha|$,
$\tau=\arg(\alpha)/(2\pi)$ and $\omega=\log_{10}(\Lambda/\rho)$
of [grid words](20261228-grid-words.md). Write
$$
 R_n=(\{n\omega\},\{n\tau\}),\quad
 Z_n=c\,10^{-\{n\omega\}}e^{2\pi\mathrm i n\tau},\quad
 C_n=\{10^{m_n}\pi\},
$$
where $c$ is the fixed nonzero complex amplitude including the phase.
For $t\ge0$, $\Delta_t=m_{n+t}-m_n$, the signed asymptotic gives
$$
 X_{n+t}\equiv10^{\Delta_t}(C_n-\Re(Z_n\lambda^t))+O(N^{-1})
 \pmod1.                                                        \tag{1}
$$

We use the logarithm case of the
[externally checked Schanuel statement](https://math.mit.edu/~drew/schanuel/#Schanuel)
and the [integer Subspace Theorem with curve-period coefficients](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace),
without independently verifying those inputs. The former gives
linear independence over the rationals of $1,\omega,\tau$.
Indeed $\log 10,\log(\Lambda/\rho),2\pi\mathrm i,\log(\alpha/\rho)$
are logarithms of algebraic numbers. They are rationally independent
by separating real and imaginary parts and using the irrationalities
in grid words. Their algebraic independence gives the assertion
by clearing the two denominators. The ratios are in the curve-period
field by integrating $dz/z$ on the multiplicative group.

For every $\delta>0$ and $q\ge1$ we therefore have
$$
 q\,2^{-v_2(q)}\|q\omega\|\|q\tau\|\gg_\delta q^{-\delta}.       \tag{2}
$$
Use the nearest integers $b,d$ and the forms
$q,q\omega-b,q\tau-d$ at infinity, the coordinates at 2.
In an infinite exceptional subspace one could divide by $q$ and
pass to the limit to get a rational dependence. The other two
finite factors are at most one.

Every square of side $L^{-1}$ in the rotation plane has probability
at most $L^{-2+o(1)}$ for all growing widths stated above. Partition
the indices into blocks of length $L^2$. Within each block (2)
gives pairwise separation $L^{-1-o(1)}$, so packing suffices,
including one incomplete block. The same bound holds for discs
of that radius in the $Z$ plane, since the parametrization is
bi-Lipschitz with the circular convention in angle, on a fixed
annulus bounded away from zero. In particular any interval of
length $O(L^{-1})$ in $\Re Z_n$ costs at most $L^{-1+o(1)}$ by
covering with $O(L)$ discs. For a given value of
$\lfloor LC_n\rfloor$ and $V_n(k)$ this restricts $\Re Z_n$ to
boundedly many such intervals by (1). When $h_\pi=0$ the first
integer has at most $L^{o(1)}$ possible values, proving the
individual word bound.

More generally, with natural-log word entropy $h_\pi$,
$$
       \max_v\Pr(V_n(k)=v)\le L^{-1+h_\pi/\log 10+o(1)} .
$$
Thus a word of probability at least $L^{-\beta}$ infinitely often
at growing widths forces $h_\pi\ge(1-\beta)\log 10$. A subpower
loss from probability one in this exponent sense would force
every decimal word, since omitting one word strictly lowers
entropy by counting disjoint blocks of its length. This is an
implication only. Such heavy concentration would also fail for
well-spread cutoff words.

## Three observations determine the rotation to high precision

Fix $0<t<u\le T$. Given the three words at $n,n+t,n+u$, there are
at most $\exp(O(T))$ possible discs of radius $L^{-1}$ covering
the compatible $Z_n$. Indeed each $\Delta$ has at most two choices.
Divide the three equations (1) by $10^{\Delta}$, allowing
$\exp(O(T))$ choices for the integer lifts, to obtain three linear
conditions on $C_n,\Re Z_n,\Im Z_n$ to error $O(L^{-1})$.
Their matrix has inverse of norm $\exp(O(T))$. To see this,
the matrix of powers of $1,\lambda,\bar\lambda$ at $0,t,u$
is nonsingular by the five-adic argument in cutoff words, using
three columns instead of five. Explicitly the first three derivative
values at 1 of a nonzero polynomial on these exponents are not all
zero, and all later derivative values have valuation at least
their minimum $m$ by falling-factorial reduction. With
$1<v_5(\eta)<\min(v_5(\lambda-1),v_5(\bar\lambda-1))$
in a suitable extension,
the scaled polynomial at $1+\eta U$ has initial valuation at most
$m+2v_5(\eta)$ and all coefficients of degree $j\ge3$ have strictly
larger valuation by $v_5(j!)\le(j-1)/4$. Primitive reduction cannot
then have three roots counted with multiplicity at zero. An algebraic
norm after clearing fixed bases to power $T$ gives the claimed
inverse bound. Covering the resulting larger discs proves the count.

Take $T=\lfloor c_\epsilon k\rfloor$ with $c_\epsilon$ small.
The probability that the list is hit at all three indices of any
such triple is at most
$$
 T^2 L^{2-3\epsilon}\exp(O(T))L^{-2+o(1)}\le L^{-\epsilon}.
$$
For each start, the number of hits in the next $T+1$ indices is
at most two plus $(T+1)$ times the indicator of some triple,
where one also allows the first position of the triple to move.
The extra factor $T+1$ in the union bound is harmless. Average
over starts, at boundary cost $O(T/N)$ in the proportion. This
proves the first assertion. Taking the most probable list gives
the stated entropy bound by considering its complement.

## Most widths have full entropy

Use base-ten entropy $H$ in this section only. Put
$C^k=\lfloor10^k C_n\rfloor$, $R^k=\lfloor10^k R_n\rfloor$
coordinatewise and $h(k)=H(C^k)/k$. With
$F^k=\lfloor10^k\Re Z_n\rfloor$, the interval estimate gives
$H(F^k)\ge(1-o(1))k$. Given $R^k$, this integer has only boundedly
many possibilities. Given $V_n(k),C^k$ it also has only boundedly
many possibilities. Thus
$$
 H(V_n(k))\ge H(F^k\mid C^k)-O(1)
             \ge (1-o(1))k-I(C^k;R^k).
$$

For a positive integer $B\le\log\log N$ we have
$$
 \frac{I(C^k;R^k)}k
 \le h(k)-h(Bk)+2/B+O(1/k+Bk\log N/N).                         \tag{3}
$$
First reveal $R^k$, at cost at most $2k$. For each $0\le i<B$
put $t_i=\lfloor ik/\omega\rfloor$. The corresponding $R_{n+t_i}^k$
has at most four possibilities after this reveal. The $k$ digits
from $C_{n+t_i}$ therefore cost at most $H(C^k\mid R^k)+O(1)$,
apart from the translated sampling interval. Translation changes
the joint and marginal entropies by $O(Bk\log N/N)$, by splitting
off the $O(Bk/N)$ boundary fraction on each side and using at most
$N$ atoms. The start offsets $\Delta_{t_i}$ differ from $ik$ by
at most six, so recording each offset and filling gaps costs
$O(B)$ more in total. These data recover $C^{Bk}$. Divide the
resulting entropy inequality by $Bk$ to get (3).

Take $B=2^{\lfloor\log_2\log\log N\rfloor}$ and average (3)
over the indicated dyadic $k$. The differences telescope except
for $O(\log B)$ endpoint terms bounded by one. The other terms
have mean $o(1)$. This proves the claimed all-but-$o(\log\log N)$
assertion by nonnegativity and Markov's inequality.

## Binary information can be revealed first

Take $m=\lfloor(\log_2N)/4\rfloor$,
$r=\lfloor10^{-8}\log_2 N\rfloor$ as in
[uniform odd parts](20261229-salikhov-units.md).
With $s(n)$ binary digit sum and $u$ the odd part, the list may
be selected separately for every value of
$$
 \left(
 n\bmod 2^m,\ \lfloor n/2^{3m}\rfloor,\ s(n),s(3n),\
 v_2(c_n)-2n,\ v_2(q_n),\
 u(c_n)\bmod2^r,\ u(q_n)\bmod2^r
 \right).                                                      \tag{4}
$$
The error sign can also be given. In addition to the stated
$a\le10^{-7}$ version, for $0<a\le1/4$ one may always use lists
of size at most $N^{(2a-2\cdot10^{-8})/3-\epsilon}$ with any fixed
$\epsilon>0$. Consequently (4) includes genuine information on the
arithmetic of the two coefficients, even when the real word is read
at its approximation cutoff, far from the binary period boundary.

Discard the two partial blocks of length $2^{3m}$, and freeze the
two index entries in (4). The conditional sample is a progression
of length $2^{2m}$ and step $2^m$. By (2) its rotation points have
spacing at least $N^{-1/4-o(1)}$, so discs of radius $L^{-1}$ have
conditional probability at most $N^{-2a+o(1)}$ whenever $a\le1/4$.
Let $W(t)=u(t!)$ and
$U=(W(n),W(3n))\bmod 2^r$. Outside a set of $o(N)$ individual
indices the two unit entries in (4) are determined by the low
$m$ bits and $U$, and the two centered valuations by these low bits
and the two digit sums, by (2) and its proof in uniform odd parts.

For shifts up to $T=O(\log N)$ the factorial pair $U$ at $n$
also determines both factorials at each shift given the frozen
bits, apart from $o(N)$ more starts. Indeed multiply the odd parts
of the next $T$ and $3T$ factors, excluding a multiple of
$2^{m-r}$ among them. This exclusion costs $O(T2^{r-m}N+T)$
indices by congruence counting, since three is odd. The shifted
high index entry has at most two possibilities. Thus after fixing
$U$ there are only $(\log N)^{O(1)}$ possible lists at any of the
shifted **good** hits. One can discard bad hits themselves before
counting triples, without multiplying their exceptional proportion
by $T$. Counting all $2^{2r}$ options for $U$ gives the larger-width
version directly by the triple argument.

For the smaller widths, uniformly over a specified unit pair $U_0$
and a specified rotation square $Q$ of side $L^{-1}$,
$$
 \Pr(U=U_0,\ R_n\in Q\mid\text{frozen bits})
                 \ll 2^{-2r}N^{-2a+o(1)}.                       \tag{5}
$$
Indeed expand the indicator of the unit pair in group characters.
For conductor below $2^{16}$ there are boundedly many characters
and each contribution before Fourier normalization is bounded by the
rotation probability just proved. For every other character the
switch estimate (4) in uniform odd parts, **before** the unit
character sum, bounds its average with any additive twist $e(\xi n)$ by
$$
 (1-2^{-11}(1-2^{-1/2}))^{m/128}\le N^{-4\cdot10^{-7}}
$$
for large $N$. To apply this to $Q$, majorize the square indicator
by a nonnegative trigonometric polynomial. Enlarge each side by
$1/L$, convolve with the Fejér kernel of order $N$, and multiply
by two in each coordinate. Its one-dimensional kernel mass at
distance above $1/L$ is $O(L/N)$ by the sine formula, so the product
majorizes and has Fourier coefficient sum $O(\log^2 N)$. Its mean
on the progression is $O(N^{-2a+o(1)})$ by the same packing bound
on translated enlarged squares. Apply the character expansion to
the **product of this majorant and the unit indicator**. The total
high-conductor contribution after normalization is at most
$O(N^{-4\cdot10^{-7}}\log^2 N)$, negligible since
$2a+2\cdot10^{-8}<4\cdot10^{-7}$. This proves (5). The same
bound holds for the discs in the $Z$ plane by the annulus argument.
Now summing over the possible factorial pairs costs only a bounded
factor. The triple argument again shows that the proportion of good
hits tends to zero, proving the binary assertion.

For $0<a\le10^{-7}$, (5) also transfers the individual word
argument to this setting. Conditional on the frozen bits and
specifying the factorial pair, the joint probability of this pair
and an interval of length $O(1/L)$ in $\Re Z_n$ is at most
$2^{-2r}L^{-1+o(1)}$. If lists depending on (4) have length
$L^{b+o(1)}$, the overall success probability is therefore at most
$$
              o(1)+L^{b-1+h_\pi/\log 10+o(1)}
$$
by summing over the factorial pairs, the polynomially many in
$\log N$ digit-sum choices, and the possible words on $\pi$.
In particular when $h_\pi=0$ every such list with $b<1$ fails on
a proportion tending to one.

This does not prove positive entropy of $\pi$. Under the sparse
alternatives the rotation term already forces the full one-word
exponent.
