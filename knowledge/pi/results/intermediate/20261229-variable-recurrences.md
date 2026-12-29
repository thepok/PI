# Polynomial coefficients in recurrences on digit windows

**Label — proof sketch.** Use [interval rank](20261227-interval-rank.md)
as the arithmetic input. Let $a_n$ denote fractional digits of $\pi$
in a fixed base, or any nonconstant complex affine recoding,
allowed to vary by window.
The same conclusions apply to $1/\pi$ with the corresponding rank
input. Fix $C>0$ and a positive integer $d$. For large $N$ take
any length-$N$ window starting in $[0,CN]$, in forward **or reverse**
order, and call its entries $u_0,\ldots,u_{N-1}$.

* Every relation
  $$
           \sum_{j=0}^t P_j(n)u_{n+j}=0\qquad (0\le n<N-t)
                                                               \tag{1}
  $$
  with $P_j\in\mathbb C[T]$ of degree at most $d$, not all zero,
  has $t\gg N/\log N$. There is **no height condition**. In
  particular the $(d+1)h$ columns $(n^k u_{n+j})_n$ with
  $0\le k\le d$, $0\le j<h$ are independent on $0\le n\le N-h$
  for $h\le cN/\log N$.
* For $R(X)=\sum_{j<N}u_j X^j$ no nonzero $B\in\mathbb C[X,V]$
  with $\deg_V B\le d$ and $\deg_X B\le c' N/\log N$ satisfies
  $B(X,R(X))=0\pmod {X^N}$.
* In [reverse interpolation](20261229-reverse-interpolation.md),
  the number of lengths $n\in[N,2N]$ with nonzero endpoints and
  reciprocal gcd of degree at least $\epsilon N$ is **$O_\epsilon(\log N)$**
  for each fixed start $0\le s\le CN$, uniformly in that start,
  using one common recoding throughout the band and conjugating
  the coefficients in the reverse polynomial.
  Every interval of $c_\epsilon N/\log N$ lengths has only
  $O_\epsilon(1)$ exceptions.

Constants may depend also on the fixed base and $C$ but are
uniform in the recoding.
These are finite constraints even when the relation or polynomial
is fitted to each sample separately.

## Intertwining two sets of rows

Let $q=\max_j\deg P_j$. It suffices to prove (1) on the raw
integer digits. Substituting any nonconstant affine recoding into
(1) yields a relation on the raw digits with a polynomial right
side of degree at most $q$. Apply the forward difference operator
$q+1$ times to kill this side. The width grows by at most $q+1$
and the polynomial encoding the coefficients of $n^q$ is multiplied
by $(X-1)^{q+1}$, so stays nonzero.

For $q=0$ the linear bound on $t$ is
already interval rank. Take $1\le q\le d$, and set
$h=\lfloor N/(8(q+1))\rfloor$. We may assume $t<h$.
On $0\le n\le N-h$ form the integer matrix $H$ with columns
$$
     n^k u_{n+j},\qquad 0\le k<q,\quad 0\le j<h .
$$
Write $D$ for the diagonal matrix of row indices $n$. Then
$$
          \operatorname{rank}[H,DH]\le\operatorname{rank}H+t.
                                                               \tag{2}
$$
Indeed the only new columns have degree $q$. Shift (1) by
$0,\ldots,h-1-t$ to obtain $h-t$ independent relations on those
columns modulo the span of $H$. Their coefficient vectors are
translates of the same nonzero leading-coefficient list. The lower
terms of each shifted polynomial are already represented in $H$.

Take $q+1$ blocks of rows
$[4ah,4ah+2h)$, $a=0,\ldots,q$. Each has rank at least $h$
by interval rank on the $k=0$ columns. In reverse order simply
reverse rows and offsets in the unweighted submatrix. As the blocks are appended in order the rank increases by a total
of at most $qh$. Hence one block increases it by at most
$qh/(q+1)$, and this cannot be the first block.

Take a basis of earlier rows, extend it by rows of this block to
a basis $I$ of the rows so far, and extend just the new rows
inside the block to a basis of that block. Call the latter extra
rows $J$, so $m=|J|\ge h/(q+1)$. Write $H_J=F H_I$.
Restriction to rows $I,J$ in (2) and row subtraction give
$$
          \operatorname{rank}(D_J F-FD_I)\le t.                \tag{3}
$$
Indeed the restriction of $H$ has the row rank of $H_I$, and
the dimension increment from adding columns cannot increase
under coordinate projection. The subscript on $D$ selects the
corresponding diagonal entries. The columns of $F$ indexed by
earlier rows have rank $m$ because the rows of $J$ together with
the new basis rows are independent. Select $m$ such columns
giving an invertible matrix $A$, and let $D_-$ be the diagonal
of the selected earlier indices. Then
$$
      \operatorname{rank}(D_J A-A D_-)\le t,\qquad
      \|D_J^{-1}\|\,\|D_-\|\le\rho_q<1                       \tag{4}
$$
in Euclidean operator norm, by the gaps between blocks.

Every minor of $A$ has absolute value at most
$Z=\exp(O_q(N\log N))$, and $|\det A|\ge 1/Z$.
Indeed choose any invertible square column restriction of $H_I$.
Each minor of $F$ is up to sign the ratio of the determinant
after replacing the corresponding basis rows by rows from $J$ to
the original determinant. These determinants are integers and
Hadamard gives the bound on both. In particular **all** products of
the largest $j$ singular values of $A$ are at most $2^m Z$, by
bounding its $j$th exterior power entrywise.

## Decay from the gap between blocks

Iterating (4) gives
$$
            A=D_J^{-k} A D_-^k+E_k,\qquad
            \operatorname{rank} E_k\le kt .
$$
For $t=0$ this contradicts invertibility by taking $k\to\infty$.
For $1\le t\le m/4$ take $k=\lfloor m/(2t)\rfloor$, $a=kt$.
For the singular values in decreasing order, the rank perturbation
inequality and the operator bounds give
$$
             s_{j+a}(A)\le \rho_q^k s_j(A)
                         \qquad(1\le j\le m-a).
$$
Indeed one can approximate the first term by a matrix of rank
below $j$ by truncating the singular value decomposition of the
middle $A$, then add $E_k$. Multiplying and using the minor
bounds at orders $a,m-a$ gives
$$
          Z^{-1}\le |\det A|\le
                    \rho_q^{k(m-a)}(2^m Z)^2.
$$
Since $m\gg_q N$, this gives $N^2/t\ll_q N\log N$, proving
the first assertion. Larger $t$ already satisfy the bound.

## Consequences for polynomial constraints

Use [the differential step](20261229-reverse-interpolation.md#a-small-differential-equation-to-finite-precision)
with $H=\max(1,\deg_X B)=o(N)$. This step works over $\mathbb C$
unchanged, since only degree and order at zero enter through (3)
of that note. Even for a repeated factor it produces a nonzero
operator $\sum_{j=0}^d C_j(X)\partial_X^j$ of coefficient degrees
$O_d(H)$ annihilating $R$ modulo $X^{\lfloor c_dN\rfloor}$.
No bound on its coefficients is required.

On an interior proportional range of indices $m$ this says
$$
          \sum_{j,i} C_{j,i}(m-i+j)^{\underline j}
                               u_{m-i+j}=0 .
$$
Group terms by offset $j-i$. For a fixed offset all the appearing
falling factorials have distinct degrees, so this is a nontrivial
recurrence with polynomial coefficients and width $O_d(H+1)$.
Restrict to the subwindow covered by these rows and offsets, then
reindex. The first assertion gives $H\gg_d N/\log N$.

Finally take $k=d_0^2$ lengths with $d_0=\lceil6/\epsilon\rceil$
and span at most $H=\lfloor c_\epsilon N/\log N\rfloor$.
The interpolation and lcm step through (2) of the linked proof
only requires $H=o(N)$. For complex coefficients conjugate the
reversed tail $J_i$ there and likewise the reversed polynomials.
It gives a relation on the reversed
shortest window of $V$-degree at most $d_0$ and $X$-degree
$O_{d_0}(H)$, impossible by choosing $c_\epsilon$ sufficiently
small. Cover $[N,2N]$ by $O_\epsilon(\log N)$ such intervals.
[Comparing clusters](20261229-raw-windows.md) further reduces the count
to $O_\epsilon(\log\log N)$ and handles zero endpoints separately.


## Fixed lags and arbitrary local rules

Suppose the expansion of $\pi$ has an eventual two-digit alphabet
and its binary indicator $u$ has no good fixed lag in the sense of
[division lags](20261229-division-lags.md). Then every fixed
sliding block rule $v_n=f(u_n,\ldots,u_{n+k-1})$ has, on a tail,
the form
$$
             v_n=w_n+\sum_{j=0}^{k-1} c_j u_{n+j}
$$
with $w$ periodic. The coefficients and $w$ can be taken integer
when $f$ is integer-valued.

Indeed in the periodic background case the errors have diverging
gaps and occupy one residue of the background period by that note.
Thus in a late window there is at most one error, with fixed
context on either side. In the separated holes case use the
prescription at spacing greater than $k$. Again at most one
position is free with uniform surrounding context. Take $c_j$ to
be the change of $f$ from bit zero to one in this common context
when the free site has offset $j$. Subtracting these terms leaves
the periodic background output with the same subtraction, filling
any holes by zero.

Thus either such a rule is eventually periodic or all the
polynomial recurrence bounds (1) apply to it. Shift a proposed
relation by a period $p$ of $w$ and difference $d+1$ times with
this step, killing every polynomial times a periodic sequence.
One obtains a recurrence on $u$ of width increased by at most
$k-1+(d+1)p$. Its leading coefficient polynomial is multiplied
by $(X^p-1)^{d+1}\sum c_j X^j$, which is nonzero for a
nonperiodic rule. A fixed initial exceptional segment can be
discarded. Reversing the rule handles reverse windows too.

For every rule with output in the original digit alphabet
$\{0,\ldots,b-1\}$, the real number represented by its digits
therefore belongs to $\mathbb Q+\mathbb Q\pi$, by summing
the displayed representation at $1/b$. It is a nonconstant
rational affine image whenever the output is not eventually
periodic. The same statement holds with $1/\pi$ in place of
$\pi$. This conditional structural consequence does not imply
a fourth adjacent pair.
