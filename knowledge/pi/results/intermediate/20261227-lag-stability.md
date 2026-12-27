# When many frequent words force an arithmetic progression of fourth pairs

**Label** — `proof sketch`. Use the
[frequent-word estimate](20261227-frequent-words.md) for the actual
digits of $\pi$ with its arithmetic input and its notation
$B\gg G(N/k)$, $1\le m\le B/2$, $A=\{1\le r<k:e(r)\ge m\}$,
$h=|A|$. The exceptional count $e(r)$ is the total outside the
three most frequent pairs at lag $r$. Each lag in $A$ has fourth
pair count at least $m/(b^2-3)$ with both indices in
$[\lceil\sqrt{Nk}\rceil,N)$. Suppose $h<k-1$.

## A finite stability bound

On the set $A$ join $r,s$ when $r\ne s$ and $|r-s|\notin A$.
Let $v$ be the maximum size of a matching. Then
$$
 P_m(k)\le 1+k2^h(3/4)^v.                                  \tag{1}
$$
If $10v<h$, there is an integer $d\ge1$ such that
$$
 d,2d,\ldots,(h-6v)d\in A,\qquad |A\setminus d\mathbb N|\le2v .
                                                               \tag{2}
$$
In particular $P_m(k)>1+3k2^{h-2}$ forces $A$ to consist of the first
$h$ positive multiples of one integer, when $h\ge1$.

Along any sequence $k\to\infty$, $k=o(N)$,
$h\ge\chi k$ for fixed $\chi>0$ and $P_m(k)\ge k2^{h-o(h)}$,
the progression has length $h-o(h)$. Its step is bounded by
$1/\chi+o(1)$. Passing to a subsequence gives one fixed $d$ such
that **every fixed multiple** has at least four recurrent pairs
at that lag. Indeed those lags eventually belong to $A$ and the
left endpoints of the counting windows tend to infinity. If
$\chi>1/2$ this includes lag one. Scales with $h=k-1$ already have
the full progression. The displayed hypotheses are not proved for
$\pi$.

### Proof

Use the common two digits and reading direction from the frequent-word
argument. After the first distinguished digit, positions at offsets in
$A$ are the only potentially free choices. For each matching edge the
two positions have a distance with a menu of three pairs. They admit
at most three of four assignments, including when reading backwards.
If one or both positions are beyond the end, they have at most two
assignments. Counting disjoint edges for each of $k$ first positions
gives (1), including one word with no distinguished digit.

Remove all matching endpoints. The remaining set together with zero
gives a set $S$ of size $q+1$, $q=h-2v$, with all positive differences
in $A$. Take $d=\gcd S$ and $L=\max S/d$. The image $C$ of $S/d$
modulo $L$ has size $q$, contains zero and generates the cyclic group.
As in the [equality-label argument](20261227-equality-labels.md),
$$
 |C-C|\le 2h+1-(q+1)=q+4v.
$$
Indeed $0,\pm L$ coincide and $x,x-L$ coincide for every interior
point $x$ of $S/d$. If $10v<h$ the bound is less than $3q/2$.
The [elementary sumset estimate](20261227-strict-comparisons.md#sumset-growth)
with step set $-C$ forces $C-C$ to be the whole group. Thus
$L\le h+2v$. For $1\le j\le2q-L$ the sets $S/d$ and $S/d+j$
intersect by counting in $[0,L+j]$. This proves (2), since
$2q-L\ge h-6v$ and $A$ contains $S\setminus\{0\}$.

## An entropy threshold for fixed lags

For any non-eventually-periodic sequence on a finite alphabet let
$F$ be the set of positive lags with at least four recurrent pairs.
Write $p(n)$ for ordinary word complexity, counting words anywhere,
and set
$$
 \sigma=\lim_{n\to\infty}\frac{\log_2 p(n)}n,\qquad
 \delta=\liminf_{n\to\infty}\frac{|F\cap[1,n]|}n.
$$
Suppose $F$ misses at least one lag. Then $\sigma\le\delta$.
If $0<\sigma=\delta$, there is an integer $d\ge2$ with
$$
 \sigma=\delta=1/d,\qquad d\mathbb N_{>0}\subseteq F.
$$
Moreover, on the eventual two digits $a,c$ described below,
**every** word with its $c$'s confined to one residue class modulo $d$
recurs. Thus the original sequence contains every binary pattern
along a progression of this fixed step, with all intervening
positions filled by $a$. The equality case is attained by placing
independent fair binary digits on a single residue class modulo $d$
and $a$ elsewhere. Almost surely all allowed words recur, only
multiples of $d$ have four pairs, and the entropy is $1/d$.

To prove this, each fixed lag outside $F$ eventually uses at most
three edges. In each residue class the infinite walk eventually
stays in one strongly connected component. Without a branching
component all these walks would be eventually periodic, hence so
would the sequence. Thus the menu consists of both crossings and
one loop on two digits. All such lags use the same alphabet, and
opposite loop choices at two lags would give an eventual period
equal to their sum, by the frequent-word argument. Let $a$ denote
the loop digit and $c$ the other.

The entropy is unchanged when counting only recurrent words.
Indeed both limits exist by subadditivity of the logarithms. For
fixed $j$, beyond a cutoff $C_j$ only recurrent length-$j$ words
occur. If $p_*(j)$ is their number, then
$p(n)\le C_j+p_*(j)^{\lceil n/j\rceil}$ by reading consecutive
blocks, extending the last if needed. Let $n$ and then $j$ grow.

In every recurrent word the positive differences of positions of
$c$ lie in $F$. Thus (1) applies to $p_*(n)$ with
$A=F\cap[1,n-1]$, by reading forward from the first $c$.
It gives $\sigma\le\delta$. Along a subsequence attaining positive
equality, (1) gives $v=o(n)$. Then (2) gives progressions of
length $\delta n-o(n)$ with bounded step. On a further subsequence
the step is fixed, so all its multiples belong to $F$. Their density
forces $\delta\ge1/d$, whereas the progression length gives the
reverse inequality. The missing lag implies $d\ge2$.

Along this subsequence only $o(n)$ elements of $F\cap[1,n-1]$
are nonmultiples of $d$. A recurrent length-$n$ word with $c$'s
in two or more residue classes has only $o(n)$ copies of $c$.
Indeed fixing one such position bounds those in all other classes
by twice the number of nonmultiples, and a second position in a
different class bounds those in the first. The number of these
words is $2^{o(n)}$ by the binomial bound.

If a fixed single-class word were missing from the recurrent
language, the other length-$n$ words would also have entropy
strictly below $1/d$. For each of the $d$ possible active residue
classes, take disjoint subintervals of fixed length $dL$ with
$L$ larger than the missing word's length. In each subinterval
choose a translate of the missing word aligned with the active
class, possible by shifting at most $d-1$ places. At least one of
the $2^L$ fillings is excluded. Thus their total number is at most
$d\,2^L(2^L-1)^{\lfloor n/(dL)\rfloor}$. This contradicts
$\sigma=1/d$ and proves the assertion.

### A quantitative version

Let $\nu$ be the greatest $1/d$ with all positive multiples of $d$
in $F$, or zero if none exists. Then
$$
 \sigma\le\delta-\log_2(4/3)\min\{\delta/10,(\delta-\nu)/2\}.
$$
Indeed, take a subsequence realizing $\delta$ and along it a limit of
$v/n$. The case $\delta=0$ follows directly. If $10v\ge h$ infinitely
often, use the matching bound. Otherwise $h-6v>2h/5$ and (2) gives
a bounded step. Pass to a fixed step $d$, so all positive multiples
of $d$ belong to $F$. Now $2v\ge h-\lfloor(n-1)/d\rfloor$ by (2).
Apply (1) to the recurrent language and take limits. In particular
$\sigma>0.9585\delta$ already forces a complete progression in $F$.
