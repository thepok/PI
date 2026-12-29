# Four types suffice for a recurrent comparison word

**Label** — proof sketch. The threshold three in the [nested tiling argument](20261229-three-tiles.md) is sharp even with binary branching and very fast recurrence.
The comparison below also passes a sparse arithmetic test stronger
than just distinct early blocks.

Let $E(n)\to\infty$ be arbitrary. Replacing it by a smaller function,
assume it nondecreasing. There is a binary word $d$ with a weakly
primitive nested presentation from the origin using at most **four**
types, each parent having at most two children, and minimum emitted
length tending to infinity. Every factor of length $n$ occurs in
every segment of length $\lfloor nE(n)\rfloor$ for all large $n$.
For any integer base $b\ge 2$ let $x=\sum_{k\ge 0}d_k b^{-k-1}$.
For fixed $t,C,\epsilon>0$ and all sufficiently large $L$, one has
$$
     \|T x\|>b^{-\epsilon L},\qquad
     T=\sum_{j=1}^t h_j b^{s_j}\ne0,\qquad
     0\le s_j\le CL,\quad |h_j|\le b^{L/E(L)}
$$
for integers $s_j,h_j$. In particular two-block separation cannot
exclude arbitrary bounded widths. This does not claim
separation for coefficients of fixed positive exponential rate.

## Presentation

Write $M_i=|A_i|$, $m_i=|B_i|=|C_i|$. Start with
$A_0=11$, $B_0=0$, $C_0=1$, and put
$$
 A_{i+1}=A_i\prod_{j=1}^{t_i}(C_i B_i^j),\qquad
 B_{i+1}=A_iB_i,\qquad C_{i+1}=B_iA_i.
$$
Always $M_i>m_i$, $A_i$ does not start with $B_i$, and $B_i\ne C_i$.
Indeed the last assertion at the next level follows by comparing
prefixes of length $m_i$, and the second by comparing $C_i,B_i$
after $A_i$. Take the prefix limit of $A_i$.

Let $g(N)=\max(4,\min(\log N,E(\lfloor\sqrt N\rfloor)^{1/10}))$
with $E$ taken positive. Choose the first $t_i\ge2$ for which
$M_{i+1}\ge g(M_i)M_i$. Since the added length is
$m_i t_i(t_i+3)/2$, we have $t_i\to\infty$ and eventually
$$
 g(M_i)\le M_{i+1}/M_i\le 2g(M_i),\qquad
 m_i\sim M_{i-1},\quad m_{i+1}/m_i\to\infty .
$$

Refine this displayed construction using four registers. Keep $A_i,B_i$
unchanged, initially take the accumulator $H=A_i$ and $U=C_i$,
then for each $j=1,\ldots,t_i$ first replace $U$ by $UB_i$ and
then $H$ by $HU$. The initial duplicate $H=A_i$ is simply a
one-child type. Finally retain $H$ and form the two indicated
concatenations of $A_i,B_i$. Discard any unused types at intermediate
stages. This has the advertised branching and growing minimum length.
Every intermediate type occurs inside a completed type at the next
macro level. Both the completed transition over two levels and every
sufficiently long composition from any intermediate level contain
all the earlier types in each later type. Indeed $A_{i+1}$ contains
all level-$i$ types, and every level-$(i+2)$ type contains $A_{i+1}$.

At level $i$ the only possible adjacent pairs of types are
$AC,CB,BC,BB,AB,BA,AA$. This follows by inspection inside the next
types and at their seams. All occur within $A_{i+3}$, since the first
six occur inside level-$(i+1)$ types and $AA$ across
$C_{i+1}B_{i+1}$ in $A_{i+2}$. Thus for $m_{i-1}<n\le m_i$,
every factor of length $n$ occurs in every level-$(i+4)$ tile, and
$2M_{i+4}$ is a recurrence bound. For large $i$,
$\sqrt{M_{i+3}}\le M_{i-2}<n$ since only five steps of
growth by at most twice the logarithm intervene. Thus
$2M_{i+4}\le 2n(2E(n)^{1/10})^6\le n E(n)$ eventually.

## Separating sparse integer powers

Call $[M_i,M_{i+1})$ chunk $i$. Use a common interval of variable
integer positions $k$ inside $[\epsilon L/4,\epsilon L/2]$. All
$k+s_j$ are in $[cL,C'L]$ for fixed positive $c,C'$, which meets
at most two consecutive chunks for large $L$. Cut at the chunk
boundary pulled back by each shift, and trim a longest piece. This
gives an interval $J$ of length $\gg L$ such that each $k+s_j$
stays in one chunk and at distance $\gg L$ from both its ends.
Each relevant width $m=m_i$ satisfies
$$
     L/E(L)=o(m),\qquad m=o(L).
$$
Indeed $M_i\le C'L$ and $M_{i+1}\ge cL$, with
$M_{i+1}/M_{i-1}\le4E(L)^{1/5}$ eventually.

Discard a whole chunk group of shifts if its contribution
$\sum h_j b^{s_j}$ is zero. At least one group survives.
Let $S$ denote the unit forward shift, and apply to the signal
$\sum h_j d_{k+s_j}$, keeping only surviving groups, the operator
$$
                \prod_{i\text{ surviving}}(S^{m_i}-1).
$$
Call the result $f_k$. For each group separately absorb the other
group's factor, if present, into its shift polynomial. After collecting
equal powers one has at most $2t$ shifts with coefficients bounded by
$2t b^{L/E(L)}$ and a polynomial nonzero at $b$. The extra shifts
are $o(L)$, hence harmless on $J$.

In chunk $i$, the word is a periodic repetition of $B_i$ with $C_i$
substituted at positions
$$
       p_j=M_i+m_i(j(j+1)/2-1),\qquad 1\le j\le t_i .
$$
For each effective shift $s$, its own difference $S^{m_i}-1$ leaves
only translates of the vector $(D,-D)$ at $p_j-s-m_i$, where
$D=C_i-B_i$ digit by digit. We call the whole interval of $2m_i$
positions its support, even if some entries vanish. Its integer
value in base $b$ is $(b^{m_i}-1)([C_i]_b-[B_i]_b)\ne0$.
In $J$, consecutive such positions have spacing comparable to
$\sqrt{Lm_i}$ because $p_j-M_i\asymp L$ there. This also applies
within $o(L)$ of $J$, by its margins.

Take the smaller surviving width $m$ (or the only one). Partition
its effective shifts in increasing order into clusters by breaking
at gaps greater than $10m$. Choose a cluster whose polynomial is
nonzero at $b$, and fix one reference shift in it. There are
$\gg\sqrt{L/m}$ candidate indices $j$ placing its reference support
in the middle half of $J$. We claim that for some candidate the
entire span of the cluster from this one marker, including its
internal gaps, enlarged by $2m$ positions on both sides, meets
no other support.

Indeed their union lies in a span of length $O_t(m)$. Other clusters
at the same marker are already distant. A conflict at a **different**
marker $j'$ of the same width forces
$$
   j'(j'+1)-j(j+1)=2(s'-s)/m+O_t(1)
$$
for some effective shifts $s',s$, with the reference shift used
for $s$. For each choice there are only $O_t(1)$ possible nonzero
integers on the left of size $O(L/m)$. Each factors as
$(j'-j)(j'+j+1)$, yielding $O_t((L/m)^{1/3})$ candidates by the
elementary divisor bound. For this bound use $a+1\le p^{a/3}$
for primes $p\ge 8$, absorbing bounded factors for smaller primes.
If the other group of width $m'>m$ is present, its
$O_t(\sqrt{L/m'})$ supports near $J$ exclude in all at most
$$
       O_t\left(\sqrt{L/m'}\left(1+\frac{m'}{\sqrt{Lm}}\right)\right)
       =o(\sqrt{L/m})
$$
candidates, by reference spacing, $m/m'\to0$ and $m'=o(L)$.
This proves isolation.

The integer value of the isolated span is nonzero. It is the
integer value of $(D,-D)$ times the chosen cluster polynomial at
$b$ divided by $b$ to its smallest exponent. This uses the full
span from the earliest support start through the latest support
end, allowing overlaps and signed entries. Take $k_0$ exactly $m$
places before this span. The series $\sum_{a\ge0}f_{k_0+a}b^{-1-a}$
has magnitude below $1/2$ by the initial zeros and
$|f_k|\ll_t b^{L/E(L)}$. Its truncation through the span has
magnitude at least $b^{-H}$ where $H=O_t(m)$ is the truncation
length. The next $m$ zeros make the remaining tail $o(b^{-H})$.
Modulo one this series is
$$
            b^{k_0} T x\prod_{i\text{ surviving}}(b^{m_i}-1).
$$
Its distance to the nearest integer is at least $b^{-o(L)}$,
whereas $\|Tx\|\le b^{-\epsilon L}$ would bound it above by
$b^{-\epsilon L/2+o(L)}$. This proves the claimed separation.

## A surviving restriction at arbitrary bounded width

For any separated word with at most $r$ types and at most $K$
children let $a_i\to\infty$ be the length of the initial level-$i$
tile. Fix $\delta>0$. In **every fixed number** $h$ of consecutive
transitions sufficiently far out, at most $r-1$ have
$a_{j+1}\ge(1+\delta)a_j$. Indeed each such transition adds on
the right of the earlier prefix a segment containing a level-$i$
tile of length at least $\delta a_{j+1}/((1+\delta)K^h)$,
where $i$ is the initial level of this group of transitions.
Its type cannot already have occurred in the earlier prefix by
separation. These types and the initial one are distinct.
In particular proportional jumps have zero upper Banach density,
and if $a_{i+1}/a_i$ stays bounded then $\log a_i=o(i)$.
