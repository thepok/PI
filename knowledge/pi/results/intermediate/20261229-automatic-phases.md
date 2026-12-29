# Prime phases of automatic words beyond geometric exceptions

**Label** — proof sketch, conditional where indicated on the Dedekind
zeta GRH used in [Kurlberg–Pomerance, Theorem 6](https://math.dartmouth.edu/~carlp/arnoldfinal.pdf#page=6).
Under the mathematical interpretation of
[the GLn Artin assertion](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L22706-L22714)
the trivial representation gives this input for each number field.
This transfer has no formal verification here.
The elementary conclusions below need no GRH.

Let $x$ be a fixed non-eventually periodic $q$-automatic word,
$q\ge2$. For a factor $W$ let $A_W(N)$ count starts below $N$,
and let $P_p(W)$ be the set of residues modulo $p$ containing
infinitely many such starts. Write
$$
  D_h(N)=\#\{0\le i<N:x_i\ne x_{i+h}\},\qquad
  k_p=\min_{a\bmod p}\#\{W:|W|=p,\ a\in P_p(W)\}.
$$
Thus the aligned count in base $b^p$ for a base-$b$ digit stream
is one of these phase counts.

Under GRH, outside $O_q(X\log\log X/\log^2 X)$ primes $p\le X$
(and a fixed finite set depending on $x$), **simultaneously for all
finite words $W$ of arbitrary lengths**,
$$
\begin{array}{ll}
 A_W(N)\ne O(\log N) &\Longrightarrow |P_p(W)|\ge p-1,\\
 A_W(N)\ne O((\log N)^2) &\Longrightarrow |P_p(W)|=p .
\end{array}                                                     \tag{1}
$$
The second conclusion holds unconditionally for every sufficiently
large prime for words whose counts are not bounded by any power
of $\log N$.

This gives the following dichotomy, strengthening the
[automatic order bound](20261228-recurrent-menus.md#automatic-words).

* If $D_h(N)=O(\log N)$ for some fixed $h\ge1$, the defects from
  period $h$ lie, up to finitely many points, on a finite union of
  geometric progressions with fixed rational translations.
  At every sufficiently large prime **each** phase count is
  $\asymp_x\operatorname{ord}_p(q)$.
* Otherwise $k_p\ge p-1$ on the GRH set of primes in (1). If no
  $D_h$ is $O((\log N)^2)$ then $k_p\ge p+1$ on the same set.
  If no $D_h$ is bounded by any power of $\log N$, the latter
  bound holds unconditionally at all sufficiently large primes.

The estimates are about automatic digit streams. They give no new
automatic model or prescribed word of $\pi$.

## Where the arithmetic enters

For fixed $q$, Theorem 6 cited above with parameter $\log X$
gives $\operatorname{ord}_p(q)>(p-1)/\log X$ except for the
stated number of primes. Discard also $p\le\sqrt X$, so the
index is at most $2\log p$.

For any fixed $h>0$, set $H=\langle q^h\rangle$ in
$\mathbb F_p^\times$. Its index $d$ is at most $2h\log p$.
For any nonzero $A,B$, the sum $A H+B H$ contains every
nonzero residue at large $p$. Indeed for target $t\ne0$ expand
the two coset indicators on $u,t-u$ by the $d$ characters trivial
on $H$, including the trivial character and extending all by zero
at zero. The count equals $(p-2)/d^2+O(\sqrt p)$ uniformly.
To see the error, rescale to $t=1$. Terms with one trivial
character have modulus one, as do terms from two nontrivial inverse
characters by the substitution $u/(1-u)$. In the remaining terms
multiply the Jacobi sum by the Gauss sum of the product character
to obtain the product of the two Gauss sums, grouping by the sum
of their arguments. Each nontrivial Gauss sum has modulus $\sqrt p$
by orthogonality after squaring and substituting the ratio of
the two nonzero arguments. This proves positivity. Three such
cosets cover **all** residues by varying the third term.

## A finite list of regular languages

For a deterministic automaton reading canonical indices from the
most significant end, fix any state pair reached at $j,j+1$
for $j\ge1$. The canonical strings for these $j$ form a regular
language, by reading padded pairs with the successor relation and
projecting, as in the linked automatic bound. There are finitely
many such languages. For a word of length $m$ choose $q^\nu\ge m$.
In the two successive aligned $q^\nu$-blocks starting at $j q^\nu$
the entire output is determined by the state pair. Thus apart from
finitely many starts, the starts of $W$ are a finite union of
sets $q^\nu j+c$, $0\le c<q^\nu$, with $j$ in these fixed
languages. This reduction is why the prime exceptions can be
uniform in $W$.

In a trimmed deterministic automaton for one such language,
a strongly connected component with two distinct internal edges
leaving the same vertex gives two distinct equal-length loops
there, by closing the edges and repeating to equalize lengths.
Fix a path to and from this vertex. For all sufficiently large
$p\nmid q$ the integer difference of the two loop strings is
nonzero modulo $p$. Use arbitrarily many loops, with $p-1$
independent choices at positions whose distances in loops from
the end are multiples of $\operatorname{ord}_p(q)$. The changes
then have the same nonzero effect modulo $p$. Every residue
occurs at arbitrarily large indices. This is unconditional.

Otherwise each cyclic component is a simple directed cycle.
The language is a finite union of families
$$
                  u_0 v_1^{n_1}u_1\cdots v_l^{n_l}u_l
                   \qquad(n_j\ge0)
$$
by fixing the path of components, the entry and exit choices,
and the terminal state. Each parameter counts full circuits,
so distinct tuples in a family give distinct strings by determinism.
Such a family contributes $O((1+\log N)^l)$ indices up to $N$.
If there are at least $r$ loops, for any fixed positive integer $r$, freeze all but $r$
at zero and take each remaining loop in powers of equal common
length $h$ by replacing it with a suitable repetition.
The represented integers have the form
$$
         A_0+\sum_{j=1}^r A_j q^{h(n_j+\cdots+n_r)}
$$
for fixed rationals by geometric summation. Every $A_j$ for $j>0$
is nonzero. Otherwise change just that suffix sum by one, keeping
all others fixed and taking the original counts large enough.
This contradicts injectivity and canonical representation.
Outside finitely many primes the suffix sums can independently
take arbitrary residues modulo $|H|$, even with arbitrarily
large parameters, by back substitution. The coset result proves
(1) since $q^\nu j+c$ preserves phase counts. All constants
$h,A_j$ needing prime exclusions come from a fixed finite list.

## From phases to distinct aligned words

Use the [critical cut argument](20261229-prime-alignment.md#a-critical-cut-and-simultaneous-restrictions).
A cut is $p$-critical if no square of arm at most $p$ is centered
there. For fixed $p$, put $h=p!$. If $x_i\ne x_{i+h}$, the word
from $i$ to $i+h$ has no period at most $p$, so has an internal
$p$-critical cut by the critical factorization theorem as in that
argument. Each cut is charged at most $h$ times. Thus if $D_h$
is not $O((\log N)^r)$, some length-$2p$ word with central
$p$-critical cut also has counts not $O((\log N)^r)$, since
there are finitely many such words. The same reasoning applies
to absence of every polylogarithmic bound.

The $p+1$ length-$p$ words starting at offsets $-p,\ldots,0$
from this cut are distinct. Equality at $-j,-i$ for
$0\le i<j\le p$ gives a square of arm $j-i$ at the cut by
comparing the positions $-(j-i),\ldots,-1$ with their translates.
For every fixed start phase, $p-1$ different cut phases therefore
give at least $p-1$ distinct aligned recurrent words. All $p$
phases give $p+1$ by using both endpoints when the cut is itself
in the desired phase. This proves the second case. For any
nonperiodic automatic word the same proof with one loop or a
branching component gives the lower bound $\gg_x\operatorname{ord}_p(q)$
in every phase, since there are infinitely many critical cuts and a single loop yields at least $\operatorname{ord}_p(q)/h$ residues.

Finally the positions of $x_i\ne x_{i+h}$ form a regular language
of indices by the fixed-addition automaton. In the first case only
families with at most one loop occur, since two loops already give
$\gg (\log N)^2$ indices. Thus the defect positions are eventually
a finite union of $A q^{ln}+B$ with $A>0$. By splitting exponents
and shifting the initial indices, take a common $l$ and normalize
$1\le A<q^l$. Equal centers then form bounded clusters with fixed
offsets. Distances between different clusters tend to infinity.
For fixed $p$, each sufficiently late length-$p$ word therefore
meets at most one cluster of internal defects. In a fixed start
phase there are $O_x(\operatorname{ord}_p(q))$ possible relative
positions for a specified defect, by reducing the displayed formula
modulo $p$. The other internal defects are determined by the
cluster. The initial $h$ letters and the letters immediately
$h$ places after the internal defects determine the entire word,
with boundedly many choices. This proves the upper bound too.

## A sharp distinction for individual factors

For $q=4$ mark the integers $4^u+4^v$, $u>v\ge0$, by ones and
all other positions by zeros. This is automatic and the one-letter
word $1$ occurs $\asymp(\log N)^2$ times. It misses phase zero
at every prime $p\equiv3\pmod4$ since $-1$ is a nonsquare.
Thus the one missing phase in the first line of (1) is necessary.
For the geometric progression $4^u$ the phase count of $1$ is
exactly $\operatorname{ord}_p(4)$ at odd primes.

## Unconditional bounds with six and seven loops

Outside $O_q(X^{0.94})$ primes $p\le X$ and a fixed finite set
depending on $x$, (1) holds simultaneously for all words after
replacing the two growth bounds by $O((\log N)^5)$ and
$O((\log N)^6)$ respectively. The same substitutions in the lower
bounds from critical cuts give $k_p\ge p-1$ and $k_p\ge p+1$,
respectively, when no $D_h$ satisfies the corresponding upper bound.

Indeed outside this many primes
$\operatorname{ord}_p(q)>p^{0.47}$ by counting prime divisors
of $\prod_{j\le X^{0.47}}(q^j-1)$ via its logarithm, excluding also
$p\mid q$. For a fixed loop length $h$ put $T=|H|\gg_h p^{0.47}$,
$F(t)=T^{-1}\sum_{y\in H}e^{2\pi i t y/p}$ and
$S_j=\sum_{t\ne0}|F(t)|^j$. Let $T_3(H)$ count ordered solutions to
$y_1+y_2+y_3=y_4+y_5+y_6$ in $H$. Orthogonality gives
$$
          1+S_6=p T_3(H)/T^6 .
$$
Use Murphy–Rudnev–Shkredov–Shteinikov,
[Lemma 4.1](https://numdam.org/item/10.5802/jtnb.1095.pdf#page=12)
and [Theorem 6.2](https://numdam.org/item/10.5802/jtnb.1095.pdf#page=18).
The lemma gives $T_3(H)\le\mathcal T(H)$ since all product and
quotient sets there equal $H$. The theorem bounds
$\mathcal T(H)-T^6/p$ above by constant multiples of
$$
\begin{cases}
  T^4\log T & T<\sqrt p\log p,\\
  T^5/\sqrt p & \sqrt p\log p\le T\le p^{2/3},\\
  \sqrt p\,T^{7/2} & T>p^{2/3}.
\end{cases}
$$
In the last two ranges the errors are $O(T^6/p)$.
Thus $S_6\ll 1+pT^{-2}\log p$. Since $F$ is constant on each
nonzero multiplicative coset of size $T$, $T\max_{t\ne0}|F(t)|^6
\le S_6$, hence
$$
        S_7\le S_6^{7/6}T^{-1/6}
          \ll_h p^{-1/120}(\log p)^{7/6}=o(1).
$$
For any seven nonzero cosets the count of representations of any
target as a sum of their elements is $T^7(1+O(S_7))/p$, by Fourier
inversion and Hölder on the nonzero frequencies. Thus seven cosets
suffice for all residues. Six suffice for every nonzero $t$ by
using $-tH$ as the seventh coset at target zero and rescaling.
The same regular-language proof with six and seven loops applies.

### One fewer loop on a density-one set

For some $\alpha,\delta>0$, outside $O_q(X/(\log X)^{1+\alpha})$
primes up to $X$, Pappalardi's order estimate as quoted in
[Kurlberg–Pomerance, §1.1](https://kurlberg.github.io/eprints/rsa-ea.pdf#page=2)
gives $\operatorname{ord}_p(q)\ge\sqrt p\exp((\log p)^\delta)$.
Thus $T>\sqrt p\log p$ eventually. Keeping the main term exactly
in the preceding estimates gives $S_6\ll\sqrt p/T$ in the middle
range and $S_6\ll p^{3/2}/T^{5/2}$ in the last, both $o(1)$.
The same argument now uses five and six cosets, giving the growth
thresholds $O((\log N)^4)$ and $O((\log N)^5)$, including the
corresponding critical-cut consequences.
