# Nonlinear combinations of automatic streams on residue classes

**Label** — `proof sketch`. This treats a subclass of
[Problem 9.7 of Castronuovo, Dennunzio and Margara, v2, pp. 34–35](https://arxiv.org/pdf/2612.06376v2#page=34).
The example below permits every output map, although neither input
has a vanishing window. Its binary XOR output has quadratic factor
complexity, admits no stammering prefixes of fixed exponent and
has a power lower bound for prefix mismatches against additive
automatic models with fixed bases and state bound. The two-input rational-or-transcendental conclusion
uses only classical theorems.

## A finite sufficient condition

Let $a_i(n)$ be automatic streams in distinct prime bases $p_i$.
Let $F$ be any map on their joint alphabet with values in
$\{0,\ldots,b-1\}$. Write
$$
          y_n=F(a_1(n),\ldots,a_s(n)),\qquad
          \xi=\sum_{n\ge0}y_nb^{-n-1}.
$$
Fix an integer $h\ge1$. For each input choose a leading base-$p_i$
word representing a positive integer $m_i$, with no leading zero,
and a residue class of suffix lengths $\nu_i\bmod T_i$.
For each $r\bmod h$ take the set $S_{ir}$ of possible values of
$a_i(n)$ at $n\equiv r\bmod h$ inside
$$
                [m_i p_i^\nu,(m_i+1)p_i^\nu)
$$
for all large $\nu\equiv\nu_i\bmod T_i$. Choose the lengths so
these sets stabilize. The input bases and number of streams are fixed.

Require that for every $r$ the restriction of $F$ to $\prod_i S_{ir}$
is a sum of single-coordinate functions, with the functions allowed to
depend on $r$. In particular **every** $F$ qualifies if at most one
$S_{ir}$ has more than one element for each $r$. The varying coordinate
can be different for different $r$.

For fixed $h$ this test is finite. Adjoin the current index modulo $h$
to each automaton state and enumerate the states accessible after a
nonzero leading digit followed by arbitrary further digits. From any
one of them, the set of states reached by all suffixes of length $\nu$
follows a deterministic map on a finite power set. Enumerate the eventual
cycle and use its period for $T_i$. This covers any stabilizing choice
by refining its progression. The restriction on $F$ is finite linear
algebra. An additive decomposition on a product may be taken integral
by varying one coordinate at a time from a fixed reference tuple.

Under this condition the following hold.

* $\xi$ is rational or transcendental. For $s\le2$ no new arithmetic
  input is needed. With more inputs use the externally verified
  [Schanuel theorem](https://math.mit.edu/~drew/schanuel/#Schanuel)
  for synchronization.
* Under the arithmetic input of [mixed automatic streams](20261228-mixed-automata.md),
  $\xi$ is outside the irrational real curve periods. In particular
  the first $N$ fractional digits of $\pi$ disagree with $y$ at
  $\omega(\log N)$ positions.

Indeed, the logarithmic intervals have fixed positive lengths and
periods $T_i\log p_i$. Their reciprocal periods are rationally
independent for two primes by unique factorization, and in general
by Schanuel as in the linked note. The continuous diagonal flow
therefore meets the product of their middle thirds with bounded
time gaps. This gives common windows $[A,(1+\gamma)A)$ at scales
with bounded gaps in $\log A$, for fixed $\gamma>0$. On all these
windows $y$ is a sum of fixed automatic streams, absorbing $n\bmod h$
into each machine. The local mismatch estimate in the linked note
applies on each window. Select $\gg\log N$ disjoint windows below
$N$. Its proof works unchanged for each irrational real curve
period in place of $\pi$.

For clarity, the algebraic case has a classical proof. If $\xi$ is
algebraic irrational its expansion is unique. The sparse relation
in the linked note on each exact window gives
$$
         \left|\xi\sum_i c_i b^{e_i}-p\right|<b^{-\epsilon A}
$$
for some fixed $\epsilon>0$, an integer $p$, boundedly many bounded
integer coefficients, $A\le e_i\ll A$ and nonzero multiplier.
Pass to a subsequence and combine exponents with bounded gaps,
absorbing their fixed differences into the coefficients. Delete
zero coefficients, leaving fixed nonzero $c_i$ and increasing
$e_i$ with all successive gaps tending to infinity. Use
[Adamczewski–Bugeaud, Theorem E, p. 8](https://arxiv.org/pdf/math/0511674#page=8)
over $\mathbb Q$ on $(p,b^{e_1},\ldots,b^{e_d})$ with all coordinate
forms at primes dividing $b$, replacing only the first archimedean
form by the displayed linear form. The unnormalized product is
at most $b^{-\epsilon A}$ since the powers cancel. All finite norms
outside those primes are one, so normalizing contributes the inverse
$(d+1)$-st power of projective height, which itself is $b^{O(A)}$.
The theorem gives a fixed nontrivial rational dependence on a
subsequence. Dividing by $b^{e_d}$ and using
$p/b^{e_d}\to c_d\xi$ forces the coefficients of $p$ and $b^{e_d}$
to vanish. The remaining powers are independent along this subsequence
by the diverging gaps, a contradiction.

## A pair without vanishing windows

Put $u(n)=v_2(n+1)\bmod2$ and $v(n)=v_3(n+1)\bmod2$. Modify the latter
to $w(n)=0$ when $n$ is odd and its leading ternary digit is one,
and set $w(n)=v(n)$ otherwise. These are automatic in the indicated
bases by counting trailing maximal digits modulo two and tracking
the first digit and index parity. Neither $u$ nor $w$ has arbitrarily
long constant blocks. For $w$ it suffices to inspect even positions
with $n+1$ equal to $1$ or $3$ modulo nine.

Take any output $F$ on the two bits. On $[3^j,2\cdot3^j)$, $u$ is zero
on even positions and $w$ is zero on odd positions, so
$$
              F(u,w)=F(u,0)+F(0,w)-F(0,0).
$$
This single family of windows already proves both conclusions above,
with no flow argument. In fact **every nonconstant** $F$ gives a
transcendental number. To see irrationality, on
$[2\cdot3^j,3^{j+1})$ the stream is $F(u,v)$. If $F$ is additive
and nonconstant it cannot have a fixed period $D$ on these intervals
as $j\to\infty$. For a nonzero $u$ coefficient choose $n+1$ of
valuation $v_2(D)+1$ at two and a residue modulo three avoiding
$0,-D$, so $v(n)=v(n+D)=0$ and $u$ changes. If only $v$ contributes,
choose valuation $v_3(D)+1$ at three. The required congruences occur
well inside every large interval. For nonadditive $F$ the lemma below
excludes any such period.

For binary XOR, agreement for $L$ consecutive positions at positive
lag $D$ implies
$$
                            D>L^2/216
$$
for all sufficiently large $L$. The first congruence argument still
works everywhere since $v=0$ implies $w=0$. One residue class modulo
$12\cdot2^{v_2(D)}$ forces a mismatch, so $L<12\cdot2^{v_2(D)}$.
In particular $D$ is even for large $L$. At even $n$ both binary
inputs at $n,n+D$ are zero in the first coordinate, while the
second coordinates are unmodified. Taking $v_3(n+1)=v_3(D)+1$
on one such class modulo $18\cdot3^{v_3(D)}$ forces another
mismatch. Multiply the two strict bounds. Thus the factor count
is $\gg L^2$ and also $O(L^2)$ by the linear factor complexity of
each input. The spacing rules out all fixed-exponent stammering
of [§5.2](https://arxiv.org/pdf/2612.06376v2#page=13), since repeating
a block of length $D$ to exponent $1+\epsilon$ requires agreement
on $\gg_\epsilon D$ positions at lag $D$.

## Why this example cannot be reduced to a global additive mixture

Let $f(n)=F(u(n),v(n))$ without the leading-digit modification.
Assume $F(1,1)-F(1,0)-F(0,1)+F(0,0)\ne0$. Fix $s\ge1$ and $C>0$.
On any integer interval of length $L$ with nonnegative starts, for
distinct nonnegative offsets $t_1,\ldots,t_s\le CL$, real scalars with
$c_1\ne0$, and any real $c$, the relation
$$
                   \sum_i c_i f(n+t_i)=c
$$
fails at $\gg_{s,C} L^{1/s}$ starts.

Put $Y=6(C+1)L^{1-1/s}$. Choose integers $a,b'\ge0$ with
$Y/3<2^a3^{b'}\le Y$ such that $2^a3^{b'}$ divides no $t_i-t_1$
for $i>1$. Indeed run $a$ from zero through $\lfloor\log_2 Y\rfloor$
and take $b'=\lfloor\log_3(Y/2^a)\rfloor$.
For a fixed nonzero difference $D$ the forbidden values satisfy
$$
     \log_2 Y-(v_3(D)+1)\log_2 3<a\le v_2(D).
$$
For $s\ge2$ and large $L$, there are at most $\log_2(6CL/Y)$
such integers since $2^{v_2(D)}3^{v_3(D)}\le CL$. The total excluded
is less than $\log_2 Y$ by $Y^s>(6CL)^{s-1}$. For $s=1$ there is
nothing to exclude.

Fix $J$ with $2^{J-2}>s$. Choose two residues of $n$ modulo
$2^{a+J}$ forcing $v_2(n+t_1+1)$ to be $a$ and $a+1$, respectively.
Avoid all $s$ residues $-1-t_i$ modulo $2^{a+J}$, possible by the
choice of $J$. Make the corresponding two choices modulo $3^{b'+J}$
with valuations $b',b'+1$, avoiding the analogous $s$ residues.
Combine them into four classes by the Chinese remainder theorem.
Every shifted valuation in question is fixed in each class.
For $i>1$ at least one of the two valuations at offset $t_i$
is unchanged across the choices for its prime, by nondivisibility.
The mixed difference across the four classes therefore cancels
all terms except the first, which contributes the nonzero mixed
difference of $F$ times $\pm c_1$. One class must violate the
relation, and its modulus is $O_{s,C}(L^{1-1/s})$.

Now compare the modified stream $F(u,w)$ to any additive mixture
of fixed input bases and total state bound $R$, with arbitrary
nonnegative shifts and real outputs. In every large unmodified
interval $[2\cdot3^j,3^{j+1})$ the mixture has an exact nonzero
integer relation with at most $(R+1)!$ signed terms on a subinterval
of comparable length, using only positions within the original
interval, by the sparse relation in the linked note. Collecting
equal offsets gives the hypotheses of the lemma. Every violated
relation needs a comparison error at least $1/(R+1)!$ there,
by integrality of $F$, and each position can account for at most
$(R+1)!$ violations. Thus the first $N$ positions have
$\gg N^{1/(R+1)!}$ such errors by taking the last full
unmodified interval. The implicit constant may depend on the input
bases and state bound, with no dependence on the chosen machines.

The modification on leading ternary digit one was essential to
our positive argument. The same sparse-relation obstruction holds
on every large interval for the unmodified nonlinear stream.
The general algebraic dichotomy of Problem 9.7 remains open here,
as does the recurrence of a specified digit of $\pi$.
