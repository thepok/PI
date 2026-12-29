# Prime factors distinguishing long suffixes at every endpoint

**Label — proof sketch, conditional on the GLn moving binary form
theorem in [prefix radicals](20261229-prefix-radicals.md).**
Here we need its homogeneous version at coprime integer pairs.
The same [input](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/NumberFields/AllDegrees/TwoParameters/Defs.lean#L28-L33)
at degree one over $\mathbb Q$ gives, for fixed $k\ge3$ and $\rho>0$,
$$
 \log_b\operatorname{rad}G(u,v)\ge(k-2-\rho)\log_b\max(|u|,|v|)
$$
for squarefree homogeneous integral $G$ of degree $k$, $vG(u,v)\ne0$,
$\gcd(u,v)=1$, once the log height of the pair exceeds a sufficiently
large fixed multiple of one plus the log coefficient height.

Fix $x=\pi$ or $1/\pi$, a fixed integer base $b\ge2$, and $0<\eta<1$. For **every**
large right endpoint $n$ put $A_j=\lfloor b^j x\rfloor$ and
$$
 W_s=A_n-b^{n-s}A_s,\quad 0\le s\le(1-\eta)n.
$$
Take the starts $s=0$ and all $s>0$ whose $s$th fractional digit
is nonzero. These are precisely one start per distinct truncation
$A_s/b^s$ in the range. Let $S$ denote these starts.

For fixed $0<\epsilon<1$ there is some $\delta>0$ such that we may choose *any* common
terminal edit $1\le q\le b^{\delta n}$, $|p|\le b^{\delta n}$,
both integral. All but $O_{b,\eta,\epsilon}(1)$ starts satisfy
$$
       \log_b\operatorname{rad}(qW_s+p)\ge(1-\epsilon)(n-s).
                                                               \tag{1}
$$
Exceptions can depend on the edit. The unedited case holds in
particular when the final digit is zero or a long zero run ends at
$n$. No sufficiently large right endpoint is excluded. The bounded exceptions among starts may include $s=0$.

Here is a prime reuse consequence for the actual unedited words.
For any $0<c<\sqrt{2\eta}$, at each $n$ there is a bounded set of exceptional
starts, common to all intervals below. In **every** interval of
starts of length $c\sqrt n$, each nonexceptional word $W_s$ for $s\in S$ has
primes of total base-$b$ log weight $\gg_{c,\eta}n$ occurring
to the **first power**, dividing no other $W_t$ in that interval
with $t\in S$, even exceptional. In particular these nonexceptional
words in each interval have independent square classes over $\mathbb Q$. This yields
a multiquadratic field of degree at least
$$
              2^{c_0(\log n)^{3/2}/\sqrt{\log\log n}}
$$
with fixed $c_0>0$ by adjoining square roots of suffixes of **every** sufficiently long prefix of
$\pi$, using starts up to $c\sqrt n$. Indeed the number of such
starts is at least half the number of changes there, so use
[asymmetric jets](20261229-asymmetric-jets.md) with its stated
Anderson input. With just interval rank one obtains
$2^{\omega(\log n)}$ for both streams by summing the diverging
nonzero counts in dyadic bands between $n^{1/4}$ and $n^{1/3}$.
The degree statement is the usual elementary square-class criterion
for adjoining square roots. The prime weight assertion itself
requires no field theory.

## The common pair and its height

Write $U_s=qW_s+p$, $V_s=q b^{n-s}$. The [integer Subspace Theorem
for curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200) gives, uniformly,
$$
          \gcd(q A_n+p,q b^n)\le b^{3\delta n}                 \tag{2}
$$
for fixed $0<\delta<1/4$ and all large $n$. Indeed divide both entries by
their gcd $g$, getting $(a,d)$. At infinity use $d,dx-a$ and at
primes dividing $b$ use both coordinates. The product is at most
$q\cdot2 b^{\delta n}/g$, since the part of $d$ prime to $b$ divides
$q$. Failure gives an exponentially small product at height $b^{O(n)}$,
while $a/d\to x$ excludes every fixed rational line. This is the
actual-constant input that prevents a loss of height at a prescribed
endpoint. In particular $\gcd(U_s,V_s)\mid g$. Also
$U_s\ne0$ if $3\delta<\eta$.

In fact fix any finite set of distinct polynomials from
$$
        P(T)=T,\qquad P(T)=b^{\varphi(m)}\Phi_m(T/b)
                   \quad(m\ge1),
$$
where $\Phi_m$ is cyclotomic. Write $P_h$ for the homogenization,
$d_P=\deg P$. The same proof gives (1) with $qW_s+p$ replaced by
$R_{s,P}=P_h(U_s,V_s)$ and $1-\epsilon$ by $d_P-\epsilon$,
simultaneously for this list. Each polynomial is monic and separable
and its roots are $b$ times algebraic integers. The values are
nonzero because the only rational roots are integers and (2)
excludes $V_s\mid U_s$.

To prove this fix $P$ and take $r>4/\epsilon$ failing starts in a
span at most $\delta n$, the first being $l$. With
$D_s=A_s-b^{s-l}A_l$ use
$$
       G(X,Y)=Y\prod_s P_h(b^{s-l}X-D_sY,Y).
$$


At $(U_l,V_l)$ each indexed factor equals $b^{d_P(s-l)}R_{s,P}$.
The factors have pairwise disjoint roots even for different members
of the list. Otherwise for $s<t$ roots $\alpha,\beta$ of the two
polynomials would satisfy
$$
         b^{t-s}\alpha-\beta=A_t-b^{t-s}A_s.
$$
The integer on the right is nonzero modulo $b$, whereas the left
belongs to $b$ times the algebraic integers. At a single start the
claim follows by distinctness of the cyclotomic orders and zero.
Thus $G$ is squarefree. Its log coefficient height is
$O_{P,r}(1+\delta n)$. Apply the homogeneous estimate with
$\rho=1/2$ at the primitive reduction of $(U_l,V_l)$.
Reduction only removes factors. Its log height is at least
$n-l-3\delta n$ by (2). The radical upper bound charges only
the primes of $bq$ in addition to the selected values. Hence
$$
 (rd_P-3/2)(n-l-3\delta n)
       \le r(d_P-\epsilon)(n-l)+\delta n+O_b(1).
$$
For small enough $\delta$ the height hypothesis holds and this is
impossible since $n-l\ge\eta n$. Cover by boundedly many spans.

## Private primes and congruence classes

For $P=T$ and $q=1,p=0$, a prime away from $b$ shared by two
starts $s<t$ divides $A_t-b^{t-s}A_s\in[1,b^{t-s})$.
For any given start in an interval of length $L$, the log cost
of **all** shared primes there is at most
$L(L+1)/2+O_b(1)$ by summing the distances. Primes occurring to
the first power in $W_s$ have log weight at least
$2\log_b\operatorname{rad}W_s-\log_b W_s$.
Take $L=c\sqrt n$ and then $\epsilon$ small to prove the claim.
For $L=o(\sqrt n)$ this in fact leaves at least
$(1-\epsilon)(n-s)$ log weight private to each selected start,
outside a bounded set depending on $\epsilon$, by using (1) with
$\epsilon/3$. The interval between $n^{1/4}$ and $n^{1/3}$ already
contains $\omega(\log n)$ distinct starts for each large $n$.

More generally for the whole fixed list, primes outside $bq$
shared by distinct $(s,P)$ and $(t,Q)$ with $s\le t$ divide the nonzero
integer resultant of
$$
       P_h(T+A_t-b^{t-s}A_s,b^{t-s}),\qquad Q(T).
$$
Indeed $U_t/V_t$ is a common root modulo that prime and the
nonvanishing over characteristic zero was proved above. The
Sylvester determinant has log size $O(1+t-s)$ for the fixed list.
The total cost per value is thus $O(1+L^2)+\delta n$.
Also $\log_b |R_{s,P}|\le d_P(n-s+\delta n)+O(1)$.
For sufficiently small fixed $c,\epsilon,\delta$ depending on
the list and $\eta$, the private first-power conclusion therefore
holds **simultaneously across the whole list** and with the
common terminal edit. For the factor of order $m$, discard also
primes dividing $m$. Every remaining prime is $1\bmod m$,
since the residue $U_s/(bV_s)$ then has order exactly $m$.
These congruences concern the homogeneous values. They give no
prescribed congruence for the raw suffixes themselves.

## Many independent suffixes at every endpoint in a family

Take any fixed finite family of at least two nonconstant rational
fractional linear images of $\pi$ with distinct poles, counting
the pole of the identity as infinity. For example take $\pi$
and $1/\pi$. Put $T=\lfloor n^{2/3}\rfloor$. For every sufficiently
large $n$, **all but at most one** of the streams have the
following property. The possible exception can depend on $n$.

There is a set of $k=\lfloor c n^{1/3}\rfloor$ starts in $[1,T]$
with preceding digit nonzero, chosen before any edits. For every
common terminal edit $1\le q\le b^{\delta n}$, $|p|\le b^{\delta n}$,
all but boundedly many of these starts have primes of total
base-$b$ log weight $\gg n$ occurring once in $U_s=qW_s+p$
and in no other selected value of that stream. Here $c,\delta>0$
are sufficiently small constants and the discarded starts may
depend on the edit. Consequently
$$
     \log_b\operatorname{rad}\prod_{s=1}^{T}(qW_s+p)
          \gg n^{4/3}.
$$
The selected values include $\gg n^{1/3}$ independent square
classes. In particular at every large endpoint one of the two
streams $\pi,1/\pi$ supplies a multiquadratic field of degree
$2^{\Omega(n^{1/3})}$ from the unedited suffixes. These are
suffixes with a **common endpoint**, unlike the
[joint prefix bounds](20261229-joint-scales.md).

For the proof use [reciprocal markers](20261229-reciprocal-markers.md)
at scale $T$ with zero background. If zero fails to recur the
nonzero count is already linear. Otherwise the pairwise bound
there gives $\gg\sqrt T$ nonzero digits for all but at most one
stream. Select the indicated $k$ starts. The proof of (2) applies
to every image as it lies in $\mathbb Q(\pi)$ and is irrational.
Hence (1) applies with $\eta=1/2$. For a retained start the
log weight occurring once is at least
$$
       (1-2\epsilon)(n-s)-\delta n-O(1).
$$
Discarding primes of $bq$ costs at most $\delta n+O_b(1)$.
For each of the other $k-1$ selected starts, the intervening
block costs at most $T$, since
$U_s-U_t=q b^{n-t}(A_t-b^{t-s}A_s)$ for $s<t$.
Thus the shared cost outside $bq$ is at most $kT\le cn$.
Small constants give the assertion. This argument uses the
number of selected starts in place of the length of their span.

### What follows with ordinary abc

Keep the integer Subspace Theorem input. With only
[ordinary rational abc](20261229-prefix-radicals.md#what-ordinary-abc-already-gives)
in place of the moving-form estimate, the $n^{4/3}$ conclusion
still holds. One gets independent **cube classes** in
$\mathbb Q^\times/(\mathbb Q^\times)^3$ in place of square classes,
with at most one discarded start per edit.

Indeed take $\delta=1/100$. For two selected starts $s<t$ put
$D=A_t-b^{t-s}A_s$, so $1\le D<b^T$. Put $g=\gcd(U_s,U_t)$.
Since $g\mid q b^{n-t}D$ and $\gcd(U_s,q b^{n-s})\le b^{3\delta n}$
by (2), we have $g\le b^{3\delta n+T}$. The absolute difference
is at least $b^{n-T}$ with radical at most $b^{\delta n+T+O_b(1)}$.
Apply abc to the primitive triple obtained from the two values
and their difference, in the form $\operatorname{rad}(abc)\gg
\max(|a|,|b|,|c|)^{1-\delta}$. This gives
$$
   \log_b\operatorname{rad}(U_s U_t)
   \ge (1-\delta)((1-3\delta)n-2T)-\delta n-T-O_b(1)>0.90 n.
$$
At most one selected value has log radical below $0.45n$.
Primes of exponent at least three cost at most
$(1+\delta)n/3+O(1)$ of this log weight. Removing primes of
$bq$ and those shared with other selected starts as above
leaves $\gg n$ log weight of private primes of exponent one or
two for sufficiently small $c$. Their valuations modulo three
give independence. No first-power conclusion is needed here.

## Distinct square classes from the large decimal prime alone

**Label — proof sketch, using (2) but neither abc nor the GLn
moving-form input.** This does not give the full independent
square-class conclusion above.

Fix decimal base 10, $T=\lfloor n/10\rfloor$ and $\delta=1/100$.
At every sufficiently large endpoint $n$, for each of the streams
$x=\pi,1/\pi$ the positive integers $U_s=qW_s+p$ at **all**
selected distinct starts $s\in S\cap[0,T]$ have pairwise distinct
square classes, uniformly for the common edit
$1\le q\le10^{\delta n},\ |p|\le10^{\delta n}$.
The same is true for each fixed irrational rational fractional linear
image of $\pi$ for which (2) applies.

Indeed the smooth-denominator return bound for $x$ gives
$\{10^s x\}>10^{-\varepsilon s}$ for sufficiently large $s$
and any fixed $\varepsilon>0$. The finitely many earlier starts
have fixed positive fractional part. Hence all these $W_s$,
and therefore $U_s$, are positive for large $n$. Formula (2)
and $v_5(q10^{n-s})\ge n-T$ give
$$
          5^{v_5(U_s)}\le10^{3\delta n}.
$$
For $s<t\le T$ distinct in $S$, the strict positive intervening
integer $D=A_t-10^{t-s}A_s$ gives
$$
          U_s-U_t=q\,10^{n-t}D\ne0.
$$
Assume these two positive values are in the same square class:
$U_s=h a^2$, $U_t=h c^2$ for a common positive squarefree integer
$h$ and distinct positive integers $a,c$. Since $v_5(h)\le1$,
$$
 v_5(a-c)+v_5(a+c)\ge n-T-1.
$$
The smaller valuation is at most $v_5(\gcd(a,c))$ since 5 is odd,
so its power of 5 is at most $10^{3\delta n/2}$ by the above
bound for $U_s$. The larger power is bounded by the absolute
value of the corresponding nonzero factor, at most
$a+c\le3\cdot10^{(1+\delta)n/2}$ for large $n$, since
$U_s,U_t<10^{(1+\delta)n}+10^{\delta n}$. Multiplying gives
$$
              5^{n-T-1}\le3\cdot10^{(1+4\delta)n/2},
$$
impossible for large $n$. In fact $5^8>10^5$, and the exponent
$(9/10)(5/8)=9/16$ exceeds $(1+4\delta)/2=13/25$.
The reason this works in decimal is the single large prime-power
factor 5 of the base; using only base-10 divisibility without
splitting the two square-root factors would lose the comparison.

Consequently at most one of the tested suffixes can be a
perfect square at a given endpoint, even when the common edit
is chosen after seeing all the digits. By the reciprocal count
input in the preceding section, at every sufficiently large
endpoint one of $\pi,1/\pi$ (possibly changing with $n$) has
$\gg\sqrt n$ distinct such square classes. The field generated
by their square roots has degree at least the number of
distinct classes, since this number is at most $2^r$ for their
span of rank $r$ in $\mathbb Q^\times/(\mathbb Q^\times)^2$.
This is a logarithmic rank bound, not independence of the full
list; in particular it does not replace the stronger GLn
conclusion or the ordinary-abc cube-class result.

Finite check: 901 exact comparisons of the final power
inequality for $100\le n\le1000$ (rounding the exponent on the
right upward after squaring), and 8,058 pairwise square-class
tests on the T173-certified decimal prefix at endpoints
100, 200, 300, 400, 500 for edits $(1,0),(2,7),(3,-4)$.
All tested pairs were distinct, and the (2) gcd bound
also passed on all the selected values. These are arithmetic
controls, not verification of the infinite curve-period input.

The generic three-pair control with the same finite-prime
approximation estimates satisfies the single-stream gcd
and return bounds used here, so the single-stream exclusion
cannot prove a fourth pair. The two-stream count uses additional
reciprocal structure but may still switch streams, and does
not rule out the square class at a specified start.

Research funded by Marcel Richter (thepok).
