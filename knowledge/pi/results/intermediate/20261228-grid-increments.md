# Positive density and a power of the index in the Salikhov spacing test

**Label** — `proof sketch`. Use the notation $A_n,X_n,Y_n,L,k$
and the candidates from [grid neighbors](20261228-grid-neighbors.md).
Thus $g_n=A_n/4^n$, $X_n=\log_{10}g_n$, $Y_n=\log_{10}A_n$.
For every sufficiently large $N$, at least $0.06N$ indices
$n\in[N,2N)$ have the following property.

**Any two distinct candidates differ by more than $N^{0.015}$ in
grid index.** Even differences $v10^s\le 10^{X_n-k}$ with
$1\le v\le N^{0.015}$, $s\ge0$ integers are excluded.
This holds simultaneously for all initial digits and all 90 menus.
For each fixed integer part and fixed initial $k$-digit prefix, the
number of grid fractions is therefore
$$
          O(\varphi^{X_n-k} N^{-0.015\log_{10}\varphi}),
            \qquad \varphi=(1+\sqrt5)/2.
$$
This strengthens the spacing and count in a density direction, with
no assertion that the successful indices are consecutive.

## Dispersion of one-step increments

Let $Z_n$ be either $X_n$ or $Y_n$. For any set $E_N$ on the circle
covered by $O(N^{0.099})$ arcs of length $N^{-1/5}$, at least
$0.06N$ indices in $[N,2N)$ satisfy $Z_n\bmod1\notin E_N$.
The set may vary arbitrarily with $N$. The successful indices
can depend on the chosen coordinate and the set. The threshold in $N$ can
depend on the implied constant in the covering bound.

To prove this discard $o(N)$ steps $n\to n+1$ where $D_n$ changes
or where the square-root cutoff in $\Phi_n$ crosses a prime.
The first count is bounded by the number of prime powers up to
$8N$, the second by $O(\sqrt N)$. Use the
[prime selection and recurrence ratio](20261228-grid-neighbors.md).
On any other step a prime entering $\Phi$ divides $2n+1$, and
a prime leaving it divides either $3n+1$ or $3n+2$. Each entry
is exactly a prime divisor $p>\sqrt{3(n+1)}$ of $2n+1$, since
the residue increases from $(p-1)/2$ to $(p+1)/2$ across the boundary
$1/2$. There is at most one entry and at most two exits.

For a fixed $1/2<\sigma<1$, the number of steps with an entering
prime $p\le N^\sigma$ is
$$
                      (\log(2\sigma)+o(1))N .
$$
Here $\log$ alone is natural. Indeed one can use the fixed
lower cutoff $\sqrt{7N}$, losing $o(N)$ by the reciprocal prime
sum on $[\sqrt{3N},\sqrt{7N}]$. Sum $N/p+O(1)$ over the primes
in the resulting range and use the reciprocal prime asymptotic.
The same argument through $4N$ gives $(\log2+o(1))N$ total
entries. The total exit count differs by $o(N)$, by telescoping
the number of prime factors of $\Phi_n$, which is $O(N/\log N)$.
Thus at most $(\tfrac12\log2+o(1))N$ steps have two exits.

Retain the steps having an entering prime $p\le N^{4/5}$ and
at most one exit. There are at least
$$
           (\log(1.6)-\tfrac12\log2-o(1))N>0.123N
$$
of them for all sufficiently large $N$. On these,
$$
 Z_{n+1}-Z_n=c_{n\bmod2}-\log_{10}p+
 \begin{cases}
 0&\text{without exit},\\
 \log_{10}q&\text{with exit }q
 \end{cases}
 +O(1/N),
$$
with fixed constants for the chosen coordinate. The consecutive
ratio proof in the linked note gives the $O(1/N)$ error. Replace
the rational recurrence coefficients by their leading ratios at
cost $O(1/N)$, then iterate the contraction on successive pairs
of ratios for $\lfloor N/4\rfloor$ pairs of steps. The errors
form a bounded geometric sum times $1/N$.

If both ends of a retained step lie in $E_N$, then either
$\log_{10}p$ or $\log_{10}(p/q)$ modulo one must lie in a union
of $O(N^{0.198})$ arcs of length $O(N^{-1/5})$. This condition
holds at only $o(N)$ steps, by the following direct count.

* Without exit, in each dyadic interval $[P,2P)$, we may count
  **all integers** in the required logarithmic arcs. Each arc
  accounts for $O(1+PN^{-1/5})$ choices, by monotonicity and a
  bounded number of wraps. Each prime would contribute $O(N/P)$
  steps, and $P\gg\sqrt N$. The total is
  $O(N^{0.998}\log N)$.
* With exit set $2n+1=ap$, $3n+i=bq$, $i\in\{1,2\}$.
  Then $a\gg N^{1/5}$ and $a,b\ll\sqrt N$. Crucially,
  $3ap-2bq=3-2i=\pm1$, hence $(a,b)=1$.
  Each possible pair of cofactors therefore accounts for
  $O(1+N/(ab))=O(N/(ab))$ steps by CRT. Moreover
  $p/q=(2/3)(b/a)(1+O(1/N))$. In each dyadic interval $[T,2T)$
  for $a$, at fixed $b$, the required arcs thus permit
  $O(N^{0.198}(1+TN^{-1/5}))$ integers $a$.
  Multiplying by $O(N/(Tb))$, then summing over the dyadic
  intervals and $b$, gives $O(N^{0.998}\log^2 N)$.

Each remaining step has at least one endpoint outside $E_N$.
Each endpoint is counted at most twice. This proves dispersion.

## Application to the full grid of candidates

Let $K$ be the finite union of the infinite decimal sets for the
90 menus and write $d=\log_{10}\varphi$. At mesh $\eta$ the compact
set $F=(\mathbb Z+K-K)\cap[1/2,11]$ costs $O(\eta^{-2d})$ intervals.
As in the [neighbor argument](20261228-grid-neighbors.md), a difference
$v10^s$ as stated forces $X_n$ modulo one to be exponentially close
to $\log_{10}v-\log_{10}F$ modulo one. Indeed multiply the two grid
fractions by $10^j$ with $j=\lceil X_n-\log_{10}(v10^s)\rceil$,
so $k\le j\le X_n+1$ and the positive difference is in $[1,10)$.
The union of all forbidden phases including their $N^{-1/5}$
neighborhoods costs
$$
       O(N^{0.015+2d/5})=O(N^{0.099})
$$
at that mesh. Dispersion gives the stated exclusions. Count
prefixes through $\lceil X_n-0.015\log_{10} N\rceil+1$ as in
the earlier argument to obtain the count.

## A single-numerator obstruction with logarithmically many digits

Here is a separate application of dispersion to $Y_n$. Fix any
$\kappa<1/2-d$, and put $r=\lfloor(\log_{10} N)/5\rfloor$.
Choose **any** family $\mathcal B_N$ of at most $10^{\kappa r}$
length-$r$ words. On at least $0.06N$ indices $n\in[N,2N)$ the
following holds. For every candidate index $u$, every integer
$k\le e\le0.80n$ and every integer $z$ with
$$
       0<h=|4^n 10^e u-zA_n|\le A_n,
$$
the first $r$ significant decimal digits of $h$, padding on the right
with zeros, lie outside $\mathcal B_N$. If necessary for $\kappa$
close to its endpoint, use $O(N^{0.1-\epsilon})$ arcs in dispersion
for any fixed $\epsilon>0$. The proof above is unchanged, with the
saving $0.002$ replaced by $2\epsilon$.

In fact $j=\lceil Y_n-\log_{10}h\rceil$ satisfies
$e+j\le L-\Omega(n)$. Thus $10^{j-Y_n}h$ lies exponentially close
to $F_1=(\mathbb Z\pm K)\cap[1/2,11]$. A forbidden mantissa lies
in one of at most $10^{\kappa r}$ intervals of length $10^{1-r}$.
The possible phases of $Y_n$ are within $O(N^{-1/5})$ of the
differences of the logarithms of these intervals and $F_1$.
They cost $O(N^{(\kappa+d)/5})$ arcs, as required.

In particular, under the three-pair hypothesis, use the actual
unreduced numerator $P_n$ with $u=P_n/4^n$. The same assertion then
holds simultaneously through **all** $k\le e\le5.86n$, with both
residue signs nonzero. Indeed the [tail estimate (3)](20261228-cauchy-rank.md#arithmetic-estimate-at-the-actual-tails)
gives $\|10^e\pi\|\ge10^{-o(n)}$ uniformly, so $j=o(n)$ for the
actual residues by $|P_n/A_n-\pi|<10^{-5.87n}$. Shift the actual
tail through $e+j$ and transfer with exponentially small error.

For example take $\mathcal B_N$ to consist of the words whose
empirical entropy in nonoverlapping blocks of some fixed length
$m$ is less than $0.29m$ in base ten. For $r$ large the method
of types gives the required bound with any
$0.29<\kappa<1/2-d$. There are polynomially many types and each
type costs at most ten to the number of full blocks times its
entropy, with $<m$ leftover digits. One may use any fixed finite
list of $m$'s. Thus under that hypothesis all those shifted
numerators must show a uniform positive block entropy on these
leading digits on the selected indices. This is a necessary
condition. It does not show that the actual numerators violate it.

## Actual joint numerator entropy without the three-pair hypothesis

An unconditional consequence uses both endpoints of a step.
Put $r=\lfloor(\log_{10}N)/5\rfloor$ as before. Fix a positive
integer $C$ and $0<\epsilon<1$. Choose any list of at most
$10^{(1-\epsilon)r}$ pairs of $r$-digit words. For at least $0.12N$
indices $n\in[N,2N)$, simultaneously for every nonzero
$$
 v=\sum_{i=1}^{t} c_i 10^{e_i},\qquad
 t,|c_i|\le C,\quad 0\le e_i\le5.86n
$$
with integral parameters, let $h_n,h_{n+1}$ be the least nonnegative
residues of $vP_n,vP_{n+1}$ modulo $A_n,A_{n+1}$ respectively.
Both are nonzero and the pair of their first $r$ significant
digits avoids the list.

Indeed the same tail estimate applied to the bounded-height linear
polynomial $\sum_i c_i x_i-m$, taking $m$ nearest to
$\sum_i c_i\{10^{e_i}\pi\}$, gives $\|v\pi\|\ge10^{-o(n)}$
uniformly by irrationality. Thus for $s=n,n+1$ we have
$h_s/A_s=\{v\pi\}+O_C(10^{-0.01n})$, with no wrap. Consequently
$$
      \log_{10} h_{n+1}-\log_{10} h_n
          =Y_{n+1}-Y_n+O_C(10^{-0.009n}).
$$
A listed pair would locate the increment modulo one in one of
$O(N^{(1-\epsilon)/5})$ arcs of length $O(N^{-1/5})$. The same
count on retained steps in the dispersion proof excludes all these
arcs except on $O(N^{1-\epsilon/5}\log^2 N)$ steps. No union bound
over $v$ is needed.

For instance the joint empirical base-ten entropy of the paired
leading digits, in nonoverlapping blocks of any fixed length $m$,
must be at least $(1-2\epsilon)m$ on those steps, by excluding
lower-entropy types. The maximum possible joint entropy per block
is $2m$. This statement concerns the integer residues and does not
give an entropy lower bound for the decimal stream of $\pi$.


### A single actual residue for a prescribed family

A related unconditional statement holds for a smaller family of
multipliers. Choose in advance $O(N^\lambda)$ nonzero multipliers
of the form above independent of $n$, with exponents at most $5.86N$.
Take a list of at most $10^{\kappa r}$ single words. If
$\lambda+\kappa/5<0.1$, then at least $0.06N$ indices simultaneously
avoid the list in the first $r$ significant digits of **every**
such $h_n$. In fact
$$
      \log_{10} h_n=Y_n+\log_{10}\{v\pi\}+O_C(10^{-0.009n}).
$$
Translate the logarithmic arcs for the list by the negative of
the second term for each multiplier. Their union fits the dispersion
bound with exponent strictly below $0.1$, as required.
