# Products of integer prefixes of π

**Label** — `proof sketch`, using [the polynomial estimate on actual
tails, (3)](20261228-cauchy-rank.md#arithmetic-estimate-at-the-actual-tails)
under its stated integer Subspace Theorem input. Fix an integer base
$b\ge2$ and set
$$
      p_n=\lfloor b^n\pi\rfloor,\qquad
      q_n=b^{-n}p_n,\qquad x_n=b^n\pi-p_n .
$$
Here $p_n$ includes the integer part and the first $n$ fractional
digits. For $n<m$, equality $q_n=q_m$ means exactly that the
fractional digits at zero-based positions $n,\ldots,m-1$ all vanish.

For a fixed length and many starts see the
[separate block result](20261228-block-products.md).

## Products, including arbitrarily different scales

Fix $k\ge1$. For any two lists of at most $k$ sufficiently late
indices, repetitions allowed,
$$
            \prod_i p_{n_i}=\prod_j p_{m_j}
$$
holds **if and only if** the index sums agree and the multisets of
normalized prefixes $q_{n_i}$ and $q_{m_j}$ agree. In particular on
indices whose last digit is nonzero, every product of at most $k$
prefixes determines its multiset of factors. There is no upper
bound on the indices in terms of the smallest one.

Here is a quantitative statement. Set $r_k=\max(1,k-1)$. For every
$\epsilon>0$ there is
$c=c(b,k,\epsilon)>0$ with the following property. Take $1\le t\le k$
indices with $N=\min_i n_i$ sufficiently large and all $q_{n_i}$
distinct, and any nonzero integers $e_i$ with $|e_i|\le b^{cN}$.
Then
$$
 \left|\sum_i e_i\log(q_{n_i}/\pi)\right|
                         \ge b^{-(r_k+\epsilon)N}.                  \tag{1}
$$
Consequently the $q_n$ have no nontrivial multiplicative relation
within these bounds. For the $p_n$ this consequence holds if the
total signed exponent is zero, or merely bounded independently of
$N$. Indeed an equality for the $p_n$ gives
$$
  (\sum_i e_i n_i)\log b+(\sum_i e_i)\log\pi
                 =-\sum_i e_i\log(q_{n_i}/\pi)=o(1),
$$
taking $c<1/2$. For bounded total signed exponent the left side is
in a finite union of discrete translates of $(\log b)\mathbb Z$.
It must vanish, and both sums vanish by transcendence of $\pi$.
For the $q_n$ alone the index term is absent, so even an unbounded
nonzero total signed exponent is impossible. When normalized values
repeat, first group equal values on the right, retaining the original
two integer sums on the left. For the product assertion apply (1)
with at most $2k$ surviving values and bounded exponents. The
converse follows from $p_n=b^n q_n$.

## Proof of (1)

We use the following consequence of the cited estimate. For a fixed
number of indices $m_j=O(N)$ and an integer polynomial $F$ of
bounded degree and height $b^{o(N)}$,
$$
      F(\pi,(x_{m_j})_j)\ne0
        \quad\Longrightarrow\quad
      |F(\pi,(x_{m_j})_j)|\ge b^{-o(N)} .                         \tag{2}
$$
Use the cited (3) with all divisibility exponents zero, including
the tail at start zero and adding the fixed integer part to it.
Each other Taylor coefficient at these bounded arguments has size
at most $b^{o(N)}$. The assertion permits repeated indices and any
spacing. Height here means maximum absolute coefficient.

If (1) fails, take a sequence of counterexamples with $N\to\infty$
and $\max|e_i|\le b^{o(N)}$, by sending $c$ to zero. Pass to a
subsequence with $t$ fixed and each $n_i/N$ converging in $[1,\infty]$.
Group equal **finite** limits into classes $C$ and denote their
limits by $a_C$. Terms with infinite limit are $b^{-\omega(N)}$
in the logarithmic sum since $0<\pi-q_n<b^{-n}$.

For each finite class let $r_C$ be the first $r\ge1$ for which
$$
                 \sum_{i\in C}e_i(T-q_{n_i})^r
$$
is a nonzero polynomial in $T$. This order exists and is at most
$|C|$. If $\sum_{i\in C}e_i\ne0$ it is one. Otherwise, Vandermonde
invertibility on the distinct $q_{n_i}$ gives a first nonzero
moment $\sum_{i\in C}e_i q_{n_i}^r$ with $1\le r\le |C|-1$,
and the displayed polynomial at that order is exactly the nonzero
constant $(-1)^r$ times this moment. Pass to a subsequence fixing all
these orders and which classes have nonzero exponent sum.

Put $\lambda=\min_C a_C r_C\le r_k$, using the class with limit one,
and keep the classes attaining this minimum. Expand
$\log(q_n/\pi)=-\sum_{r\ge1}(\pi-q_n)^r/(r\pi^r)$.
All earlier orders vanish exactly within their classes. The
discarded terms contribute $O(b^{-(\lambda+\delta)N})$ for some
fixed $\delta>0$, by separation of the finitely many larger limiting
weights and geometric decay from the next order in each class.

Over the kept classes set $R=\max_C r_C$ and
$M=\max_{C,i\in C}r_C n_i=\lambda N+o(N)$. Multiplying the surviving
sum by $-k! b^M\pi^R$ gives the evaluation at $T=\pi$, $Y_i=x_{n_i}$
of the polynomial
$$
      \sum_C \frac{k!}{r_C}T^{R-r_C}
              \sum_{i\in C} e_i b^{M-r_C n_i}Y_i^{r_C}.
$$
Its coefficients are integral of size $b^{o(N)}$. This evaluation
is nonzero. Indeed substitute $Y_i=b^{n_i}(T-q_{n_i})$. All kept
classes have different orders, since $a_C r_C=\lambda$ and the
$a_C$ are distinct. A class with nonzero exponent sum can only be
the unique order-one class and contributes a nonzero coefficient at
$T^R$. If there is none, the kept classes contribute nonzero
monomials at distinct powers $R-r_C$. Either way the resulting
rational polynomial cannot vanish at $\pi$.

Now (2) bounds the surviving sum below in modulus by
$b^{-\lambda N-o(N)}$. This dominates the discarded terms and
contradicts the assumed failure of (1).

### Sharp exponent

For every sufficiently large $N$ one can take $k$ distinct normalized
prefixes at indices $N=n_1<\cdots<n_k=N+o(N)$ and nonzero integer
exponents of size $b^{o(N)}$ giving a logarithmic sum in (1) of
absolute value $b^{-r_k N+o(N)}$. Indeed (2) applied to a single
tail gives $x_n\ge b^{-o(n)}$, so the next nonzero digit after any
start is within $o(n)$ positions. Use these changes successively.
For $k=1$ the result follows already from (1) and $x_N<1$.

For $k\ge2$ write $q_{n_i}=q_N+b^{-n_k}a_i$ with distinct integers
$a_i$ of size $b^{o(N)}$. Use the signed maximal minors of the
matrix $(a_i^j)_{0\le j<k-1,\,1\le i\le k}$ for $e_i$. These
are nonzero by Vandermonde, have size $b^{o(N)}$ and annihilate
all moments of orders $0,\ldots,k-2$. Taylor expansion of
$\log(q/\pi)$ at $q_N$ gives the upper bound. The lower bound
follows by (1) for every fixed $\epsilon>0$.

## Polynomial relations at separated indices

There is a different strengthening at separated indices. Fix
$t,d,J\ge1$ and $\rho>0$. For some $c>0$, whenever $n_1=N$ is
sufficiently large and $n_{i+1}\ge(1+\rho)n_i$, **no nonzero**
polynomial of total degree at most $d$ vanishes at
$(q_{n_1},\ldots,q_{n_t})$ if each coefficient is a sum of at
most $J$ terms
$$
                   h b^m,\qquad h,m\in\mathbb Z,\quad |h|\le b^{cN}.
$$
The exponents $m$ are unrestricted. Thus the same holds for the
integer prefixes $p_{n_i}$, by monomial rescaling. No separation
of the monomial weights $\sum_i\alpha_i n_i$ is required.

We first prove a size formula on one scale. Assume
$\rho N\le n_1<\cdots<n_t\le C N$ with all successive gaps at
least $\rho N$, and use $|h|\le b^{o(N)}$. Write the nonzero
polynomial uniquely as
$$
 P(X)=\sum_{\alpha,r} c_{\alpha,r} X_t^r
                   \prod_{i<t}(X_i-X_{i+1})^{\alpha_i}.
$$
Each new coefficient is still a sum of boundedly many powers of
$b$ times integers of size $b^{o(N)}$. Then
$$
 |P(q_{n_1},\ldots,q_{n_t})|
     = b^{o(N)}\max_{\alpha,r}
              |c_{\alpha,r}|\, b^{-\sum_{i<t}\alpha_i n_i}.       \tag{3}
$$
In particular for ordinary integer coefficients of height
$b^{o(N)}$ the exponent is minus the least weight of a nonzero
term of this expansion, up to $o(N)$.

Proceed by induction on $t$, proving the statement for every fixed
degree and sparsity bound at once. The upper bound is immediate.
If the lower bound fails exponentially along a sequence, pass to
a subsequence and group the finitely many powers in the scaled
coefficients $c_{\alpha,r}b^{-\sum\alpha_i n_i}$ into descending
levels, two exponents in the same level if their difference is
$o(N)$ and successive levels separated by $\Omega(N)$. This is
possible by taking limits of all pairwise differences divided by
$N$ in the extended reals. At each level factor out the smallest
power of $b$ there and combine equal monomials. Discard zero levels.
The first surviving level gives an integral nonzero polynomial
$F(T,Y_1,\ldots,Y_{t-1})$ of height $b^{o(N)}$ and a common factor
$b^M$. Thus the maximum on the right of (3) is $b^{M+o(N)}$,
and, writing $q=(q_{n_i})_i$,
$$
 b^{-M}P(q)
 = F\big(q_{n_t},(b^{n_i}(q_{n_i}-q_{n_{i+1}}))_{i<t}\big)
       +O(b^{-\Omega(N)})
 = F\big(\pi,(-x_{n_i})_{i<t}\big)+O(b^{-\Omega(N)}).
$$
The last replacement uses the separation of the starts.

If this last evaluation vanishes, transcendence of $\pi$ gives
the polynomial identity
$$
            F\big(T,(b^{n_i}(q_{n_i}-T))_{i<t}\big)=0 .
$$
For $t=1$ this already contradicts $F\ne0$. Otherwise every
coefficient in $T$ on the left is a polynomial in the first
$t-1$ normalized prefixes, with bounded degree and sparsity
and integer multipliers of size $b^{o(N)}$. By induction every
such coefficient polynomial vanishing at these prefixes must be
identically zero for large $N$. This is impossible since the
substitution with the first $t-1$ prefixes treated as independent
variables is invertible over $\mathbb Q$. Therefore (2) applies
and proves (3).

Finally allow arbitrary ratios subject only to
$n_{i+1}\ge(1+\rho)n_i$. A failure of the stated height bound
would again supply an infinite sequence with $|h|\le b^{o(n_1)}$.
Pass to a subsequence fixing the limits of $n_i/n_t$. The indices
with positive limit are on one scale with gaps comparable to
$n_t$. If there are earlier indices, they are all $o(n_t)$.
Substitute those earlier rational prefixes first. By induction on
the number of indices in this arbitrary-ratio assertion the
resulting polynomial is nonzero for large $n_1$, using any
nonzero coefficient polynomial of the later variables. The new
coefficients still have bounded sparsity and integer multipliers
of size $b^{o(n_t)}$, since $q_{n_i}=p_{n_i}b^{-n_i}$ and the
earlier $p_{n_i}$ have that size. Formula (3) on the last scale
excludes the purported zero, finishing the proof.

These conclusions concern exact arithmetic relations between
prefixes. They do not exclude an eventual two-digit expansion with
one digit isolated, and they give no prescribed word occurrence.
