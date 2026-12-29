# Recurrences with finitely many exponential frequencies

**Label — proof sketch.** Let $u_0,\ldots,u_{N-1}$ be any length-$N$
window of the fractional digits of $\pi$ in a fixed base, starting
in $[0,CN]$, in forward or reverse order. The same results hold
for $1/\pi$. Use [interval rank](20261227-interval-rank.md) and
[variable recurrences](20261229-variable-recurrences.md).

Fix $s\ge1$, nonzero complex numbers $\lambda_1,\ldots,\lambda_s$
such that no ratio of two different entries is a root of unity, and
an integer $d\ge0$. This includes finite Fourier sums at fixed real
frequencies with pairwise irrational differences modulo one. If
$$
   \sum_{a=1}^s \lambda_a^n \sum_{j=0}^t P_{aj}(n)u_{n+j}=0
                \qquad(0\le n<N-t)                            \tag{1}
$$
where $P_{aj}\in\mathbb C[T]$ have degree at most $d$ and are not
all zero, then for all large $N$,
$$
             t\gg\begin{cases}
                      N & d=0,\\
                      N/\log N & d>0.
                   \end{cases}
$$
The polynomials can vary with no restriction on height. The constants
may depend on the fixed data. The recurrence assertions allow replacing
the digits by any nonconstant complex affine recoding, varying with
the sample.

For $d=0$ either of two additional hypotheses on the fixed
frequencies gives the sharp asymptotic for the least $t$,
$$
                        t=(1/(s+1)+o(1))N.                     \tag{2}
$$
One is that they have pairwise distinct absolute values at **one**
place of a number field containing them. The other is that **every
pairwise ratio is transcendental**. This second case allows algebraic
relations among the frequencies.

There is also a version with moving frequencies. Take
$\lambda_a=z^{e_a}$ for distinct integer exponents and a nonzero
complex $z$ which is not a root of unity.
For example one may take $1,z,z^2,\ldots,z^{s-1}$ even for an
irrational rotation $z=e^{2\pi i\theta}$. Keep $s,d$ fixed but
allow $z$ and the exponents to vary with the window, without any
bound on the exponents. For any prescribed $D_N\ge1$ with
$D_N=o(N/\log N)$, allow $z$ transcendental or algebraic of degree
at most $D_N$. Then (2) holds uniformly for $d=0$, and the
$N/\log N$ lower bound holds uniformly for $d>0$.

Equivalently in the cases covered by (2), for the digit polynomial
$U(X)=\sum_{j<N}u_j X^j$ the least degree bound $t$ allowing
$$
           \sum_{a=1}^s A_a(X) U(\lambda_a X)
                       =B(X)\pmod {X^N}
$$
with $\deg A_a\le t$, $\deg B<t$, some $A_a\ne0$, is given by (2).
Indeed matching coefficients from $t$ onwards is exactly (1) with
$d=0$, by setting $[X^{t-j}]A_a=\lambda_a^{-j}P_{aj}$.

## Specializing the frequencies

We first work with the raw digits, handling affine recodings at
the end. The rank matrices have entries polynomial over
$\mathbb Q$ in the frequencies. A specialization preserving their
polynomial identities can only decrease the ranks. We can
specialize to algebraic frequencies retaining the condition on ratios.

Indeed take a transcendence basis $T$ of the generated field over
$\mathbb Q$ and a primitive element of the finite extension over
$\mathbb Q(T)$, of degree $D$. Write each frequency as a polynomial
in that element over $\mathbb Q(T)$. Invert finitely many polynomial
denominators to include these expressions and the coefficients of
its monic minimal polynomial. The resulting monic quotient over this
localized polynomial ring embeds in the field by monic division.
Specializing $T$ at rational values and taking any root of the
specialized monic polynomial therefore preserves all identities.
To avoid zeros and ratios of finite order, also include expressions
for the inverses of all frequencies and of $\lambda_i^k-\lambda_j^k$
for $i\ne j$ and all $k$ with $\varphi(k)\le D$. This excludes
every possible torsion ratio in the resulting field of degree at most
$D$. The list is finite and rational values avoiding the finitely
many denominator zeros exist. For distinct powers of one
transcendental number one can simply specialize the number to two.

When all pairwise ratios are transcendental we can arrange distinct
complex absolute values. For $s\ge2$ vary $T$ in a small complex
polydisc about its original values, keeping the denominators nonzero.
The chosen root of the monic polynomial continues holomorphically
there by separability and the implicit function theorem. Each
ratio is nonconstant on this branch. Indeed it satisfies a nonzero
polynomial over $\mathbb Q[T]$, so a constant value would annihilate
all the coefficients obtained by collecting powers of $T$, and
would be algebraic. By the open mapping theorem each locus where
a ratio has modulus one is closed with empty interior in the
polydisc. Avoid all these finitely many loci at once, taking $T$
in the dense set of tuples over $\mathbb Q(\mathrm i)$. The chosen
root is then algebraic, and this specialization still preserves
all polynomial identities.

Work henceforth in a fixed number field $K$. Write $|\cdot|_v$ for
its ordinary real, complex or extended $p$-adic absolute values. Every
set of at least two of the frequencies admits a place where their
absolute values are **not all equal**. Otherwise the ratio of two
would be an algebraic integer with all conjugates of absolute value
one. Its positive powers have bounded monic integral minimal
polynomials of bounded degree, forcing a repetition.

## A rank bound by grouping equal absolute values

Put $W(N)=N$ for $d=0$ and $N/\log N$ otherwise. Consider the matrix
$$
      H_{n,(a,k,j)}=\lambda_a^n n^k u_{n+j},
      \quad 0\le n<N-h+1,\quad 0\le k\le d,\quad 0\le j<h .
$$
For each fixed $\eta>0$ there is $c>0$ such that, uniformly for
$1\le h\le cW(N)$, the rank is at least
$$
                         s(d+1)h-\eta h.                       \tag{3}
$$
We induct on $s$. For one frequency, remove the row factors and
use interval rank for $d=0$, or the polynomial recurrence result
for $d>0$.

For several frequencies choose a place as above. Partition them
into groups $G_1,\ldots,G_g$ in increasing order of
$\gamma_i=\log|\lambda_a|_v$ on group $i$. Use $g$ ordered blocks
of $\lfloor\delta N\rfloor$ rows, the first beginning at zero,
the rest at $l_i=\lfloor(i-1)N/(2g)\rfloor$, with
$0<\delta<1/(8g)$ to be chosen. Take $h\le N/4$. The gaps
are $\gg_g N$ independently of $\delta$.

In block $i$, restricted to the columns of $G_i$, choose a
nonsingular minor of order
$$
                     m_i\ge |G_i|(d+1)h-\eta h/(2g).
$$
This is possible by induction, shrinking $c$ after fixing $\delta$.
One can apply it to a subwindow of length
$\lfloor\delta N\rfloor+h-1$ with a new fixed bound on the start.
Translation of the row index only rescales the exponentials and
changes the polynomial basis by an invertible triangular matrix.

Combine the selected rows and columns into a square matrix of order
$m=\sum m_i$. Fix a representative frequency $\theta_i$ of each
group $G_i$. We scale the matrix so its diagonal blocks have entries
$$
                  (\lambda_a/\theta_i)^{n-l_i}n^k u_{n+j},
$$
and every off-diagonal entry has absolute value at most
$\exp(-\kappa N)$ at $v$, where $\kappa>0$ is independent of
$\delta$. Here are details. Multiply column $(a,k,j)$ of group $i$
by $c_i\lambda_a^{-l_i}$ and divide row $n$ of block $i$ by
$c_i\theta_i^{n-l_i}$. Choose $c_i\in K^\times$ so the lines
$$
                \log|c_i|_v+(n-l_i)\gamma_i
$$
for successive groups meet at the midpoints $p_i$ of the intervening
gaps, rounded down. Take $c_1=1$ and
$c_{i+1}=c_i\theta_i^{p_i-l_i}/\theta_{i+1}^{p_i-l_{i+1}}$.
On block $i$ its line exceeds each adjacent line by $\gg N$,
and hence every other line by at least as much, since the slopes
and crossing points are ordered.
The row division subtracts exactly this block's line from every
column on the log scale, making the diagonal exponential factors
units at $v$. The polynomial and digit factors cost at most
$O_{b,d}(\log N)$ on that scale.

Write the scaled matrix as $D+E$, where $D$ keeps just its diagonal
blocks. The determinant of $D$ is nonzero and
$$
           \log|\det D|_v\ge -C_1 m(\delta N+\log N).           \tag{4}
$$
Indeed at each place the entries of $D$ have logarithmic upper bound
$O(\delta N+\log N)$ for their absolute values, with constant
independent of $\delta$. Outside a fixed finite set they have
absolute value at most one. Bound the determinant at all places
other than $v$ by expansion and apply the product formula.

If the scaled matrix has rank $m-r$, expand
$\det D=\det((D+E)-E)$ by columns. Each surviving term needs
at least $r$ columns from $E$, so
$$
        \log|\det D|_v\le -\kappa Nr+C_2 m(\delta N+\log N).
$$
This includes the cost of the $2^m m!$ summands. Thus
$r\ll m(\delta+(\log N)/N)$ with implied constant independent
of $\delta$. Choose $\delta$ small enough to lose at most
$\eta h/2$ for large $N$. This proves (3).

## Distinct slopes and moving powers

Suppose $s\ge2$ and the slopes at one place are pairwise distinct,
with minimum gap $\Delta>0$. Allow the field and the frequencies to
vary here. For $d=0$ take $h=\lfloor(1/(s+1)-\epsilon)N\rfloor$
for any small fixed $\epsilon>0$. There is room in $N-h+1$ rows
for $s$ blocks of length $h+\lfloor\epsilon N/4\rfloor$ with
proportional gaps. Each frequency supplies an invertible minor of
order $h$ on its block by interval rank. For $d>0$ take instead
$s$ blocks of length $\lfloor N/(4s)\rfloor$ with proportional
gaps and $h=\lfloor cN/\log N\rfloor$ for sufficiently small
fixed $c>0$. The one-frequency polynomial recurrence result on
each subwindow supplies an invertible minor of order $(d+1)h$.

In the preceding scaling each group is a singleton. The diagonal
blocks now have integer entries $n^k u_{n+j}$, so for
$m=s(d+1)h$ the determinant of their direct sum is a nonzero
integer of absolute value at most $\exp(O(m\log N))$. At a finite
place a nonzero integer $a$ satisfies $|a|_v\ge 1/|a|$.
Thus (4) costs only $O(m\log N)$, independently of the field.
Every off-diagonal entry has absolute value at most
$\exp(-c_*\Delta N+O(\log N))$ at $v$, where $c_*>0$ depends
only on the block spacing. The same column expansion therefore
gives rank loss
$$
                   r\ll\frac{m\log N}{\Delta N}.                \tag{5}
$$
In particular $r=O_\epsilon(\log N)$ for $d=0$ and fixed frequencies
with distinct slopes.

For the moving powers, specialize a transcendental $z$ to two,
including negative powers by inverting $z$. For algebraic $z$ of
degree $D\le D_N$ there is a place of $\mathbb Q(z)$ with
$\log|z|_v\ge(\log 2)/(4D)$. Indeed if $z$ is not integral, some
finite place has $|z|_v>1$, giving at least $(\log 2)/D$ on
the log scale by the ramification index. For an algebraic integer
of degree $D>1$ its monic irreducible polynomial in $\mathbb Z[X]$
is noncyclotomic by hypothesis. Apply
[Dimitrov, Theorem 1](https://arxiv.org/pdf/1912.12545#page=1)
to obtain a conjugate of modulus at least $2^{1/(4D)}$.
In degree one a nonzero integer other than $\pm1$ has modulus at
least two. The exponents are distinct integers, so
$\Delta\ge(\log 2)/(4D_N)$ in all cases. Now (5) gives $r=o(h)$
uniformly, with no dependence on the sizes of the exponents.

## Recurrence width

When $t<h$, translating (1) by $0,\ldots,h-1-t$ gives $h-t$
independent column relations in $H$. Indeed in any nonzero
frequency component take its highest occurring power of $n$.
The corresponding coefficient vectors are shifts of the same
nonzero list multiplied by nonzero scalars. Taking $\eta=1/2$
in (3) gives $t\ge h/2$ for $h=\lfloor cW(N)\rfloor$.
For distinct slopes, (5) gives $t\ge h-o(h)$ at the indicated
widths whenever $\Delta N/\log N\to\infty$. In particular for
$d=0$ let $\epsilon$ decrease to zero. Conversely when
$s(t+1)>N-t$ the homogeneous linear system in the constant
coefficients has a nonzero solution,
which proves (2). For $s=1$ the same conclusion follows from
interval rank alone.

For a recoding $u\mapsto Au+B$ with $A\ne0$, substitution in
(1) leaves an exponential polynomial on the right. Kill it with
$Q(S)=\prod_a(S-\lambda_a)^{d+1}$, where $S$ shifts the start
by one. This costs $s(d+1)$ extra positions in the width and
multiplies the leading coefficient polynomial in each nonzero
frequency component by $Q(\lambda_a X)$, preserving nonvanishing.
The dimension upper bound is unchanged.

The non-torsion hypothesis is essential to this method. A periodic
coefficient can test a single residue class of positions, and
interval rank alone does not give the needed rank on such a class.
The conclusions concern arbitrary linear filters on the actual
digits. They force no particular digit.
