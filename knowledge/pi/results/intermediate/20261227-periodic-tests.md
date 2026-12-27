# The periodic obstruction to the 90 quadratic tests

**Label** — `proof sketch`, using the [interval rank theorem](20261227-interval-rank.md)
for the decimal digits $d_n$ of $\pi$. For distinct digits $a,b$ write
$$
 u_n=(d_n-a)(d_n-b),\qquad v_n=(d_n-a)(d_{n+1}-a),\qquad
 f^{a,b}_n=u_n+u_{n+1}+\sqrt2\,v_n .
$$
These are the [90 tests](20261227-jump-phases.md). At scale $N$
take starts $[N,2N)$ and the constant and $k_N=\lfloor\lambda N\rfloor$
consecutive shifts of each test separately, starting at offset zero.
Call a scale good if each of the 90 matrices has full column rank.

Fix $0<\lambda<1/3$. Exactly one alternative holds.

* For every $1<c<(2-\lambda)/(1+2\lambda)$ there are arbitrarily
  large $L$ for which **every** integer scale in $[L,cL]$ is good.
* There is a unique fixed $(a,b)$ for which $f^{a,b}$ is eventually
  periodic. This test has bounded rank on all sufficiently late
  windows. Each of the other 89 has full rank on every late interval
  of $N$ starts with initial index $\le CN$ through width
  $(1-\epsilon)N$, for any fixed $C,\epsilon>0$ and all large $N$.

The first alternative gives four recurrent pairs. In the second,
either the three-pair tail holds or **a digit is fixed on a whole
arithmetic progression** and recurrent-word growth is strictly
below the golden ratio. Four pairs remain possible.

## Why the exception cannot switch

At a bad scale $A$ there are a test $f$, a nonzero polynomial $P_A$
of degree below $k_A$ and a constant $b_A$ such that
$P_A(E)f=b_A$ on $[A,2A)$, where $E$ denotes forward shift.
Take two such choices at $A\le B\le cA$, including $A=B$.
Applying the other polynomial to each equation makes
$P_A(E)P_B(E)(f-g)$ constant on $[B,2A-k_B)$.
Distinct tests differ by a constant and a nonzero multiple of
$(1+E)d$, since their slopes $a+b+\sqrt2a$ are distinct. This would
give a nontrivial affine relation on at most $k_A+k_B$ digit columns
with row surplus at least
$$
 2A-B-k_A-2k_B\ge (2-\lambda-c(1+2\lambda))A>0 .
$$
Interval rank excludes it. Hence both choices use the same test.

Trim initial zeros of the polynomial and apply $E-1$ to remove
the constant. The recurrence with nonzero end coefficients extends
the test on $[A+k_A,2A)$ to a two-sided solution of order $\le k_A$.
The extensions agree on $[B+k_B,2A)$, longer than the sum of orders,
so their difference vanishes everywhere by the product recurrence.
If every sufficiently late $[L,cL]$ meets a bad scale, successive
bad scales have ratio $\le c'$ eventually for any
$c<c'<(2-\lambda)/(1+2\lambda)$ by starting just after the earlier
scale. The extensions agree along a chain covering a tail.
A finite-valued sequence obeying one fixed recurrence is eventually
periodic by repetition of a state.

Conversely a periodic test is deficient eventually. If its period
is $p$, an affine relation for any other test on $N$ late starts,
after applying $E^p-1$, gives a digit relation with nonzero polynomial
part proportional to $(E^p-1)(1+E)P(E)$ on $N-p$ starts.
Interval rank gives the asserted full range and uniqueness.

## Classification of periodic outputs

The test is eventually periodic exactly when both $u$ and $v$ are.
Indeed irrationality of $\sqrt2$ separates $v$ and $u_n+u_{n+1}$.
If the latter has period $q$, then $u_{n+q}-u_n$ alternates in sign,
so boundedness gives period $2q$ for $u$.

Fix a common period $p$ of $u,v$ and retain only digits recurring in
each phase modulo $p$, discarding a finite prefix. Each phase has
one or two digits. A two-digit phase has digits summing to $a+b$.
Every single-digit phase next to a two-digit phase has digit $a$,
by constancy of the edge product $v_n$ there.
On any run of two-digit phases the possibilities are exactly

* digits $a,b$ with $bb$ forbidden, or
* the same two digits $c,d$ outside $\{a,b\}$ with $c+d=a+b$,
  alternating along the run.

Indeed if one of two neighboring flexible phases admits $a$ then
their product is zero and both admit $a$. Otherwise the product
is nonzero and the digits determine one another. The two allowed
pairs must then be $(x,y),(a+b-x,a+b-y)$. Equating products gives
$x+y=a+b$. These rules suffice as well, since $u$ and $v$ are fixed
on each phase. They do not require all possible choices to occur.

With no single-digit phase this is the three-pair tail or a periodic
digit string, the latter impossible. Otherwise a digit is fixed on
a whole arithmetic progression. If $f$ is not identically zero on
the tail, four pairs recur. Indeed a three-pair tail would make its
own test zero, contrary to uniqueness. In that case the number $P(n)$
of recurrent length-$n$ words satisfies
$$
 \limsup_n P(n)^{1/n}\le (2F_{p-1})^{1/p}<\varphi
$$
with $F_0=0,F_1=1$. Here $p\ge2$ by irrationality. Start each period
at a fixed digit. In a block, code frozen phases by zero, $b$ in
the first type of run by one, and the larger digit of the second
type by one. This injects into binary words without adjacent ones.
If there is just one fixed phase, the only run must be of the
second type, giving two choices. Otherwise fix two zero phases
at cyclic distance $j$. Their count bound is
$F_{j+1}F_{p-j+1}=F_{p+1}-F_jF_{p-j}\le 2F_{p-1}$, using
$F_jF_{p-j}\ge F_{p-2}$ by Fibonacci addition. Also
$2F_{p-1}\le F_{p+1}<\varphi^p$. There are at most $p$ initial
phases and $\lceil n/p\rceil+1$ blocks. For sharpness as a language
bound take $(a,b)=(0,3)$, phase 1 arbitrary in $\{1,2\}$, its
neighbors zero and all other phases arbitrary in $\{0,3\}$ without
33. This gives $2F_{p-1}$ choices per period for $p\ge2$.

There is a control even under the [sparse integer Subspace Theorem
input](20261227-sparse-subspace.md). Take a control with free bits
at odd positions only and add the rational $.010101\ldots$.
This preserves its coefficient field. Its even digits are zero and
its odd digits are 1 or 2, both recurrent by irrationality.
Exactly four pairs recur but $f^{0,3}$ is identically $-2$.

Finally the local rank of the constant, $k$ digits, their squares
and adjacent products is exactly $k+1+e$ in the periodic case on
intervals beginning after the periodic cutoff with the same size assumptions, $p+1\le k\le(1-\epsilon)N$. Here $e$ is
the dimension modulo constants of all translates of $u,v$ on one
period. These translates supply precisely the residual columns
after subtracting affine functions. Their span meets the raw affine
span only in constants by applying $E^p-1$ as above. The case $e=0$
forces $u,v$ constant. A nonzero constant $v$ would make the digits
period two. Thus $v=0$, a digit $a$ occurs, and $u=0$ gives precisely
the three-pair tail.

## Exactly four recurrent pairs

In this case the periodic alternative is equivalent to one of the
following two explicit conditions.

* With two recurrent digits, the indicator of one repeated pair
  is eventually periodic. Indeed a two-digit phase next to a fixed
  phase forces the alphabet to be $a,b$. Thus $u=0$ and $v$ is
  $(b-a)^2$ times the indicator of $bb$. The converse is immediate.
* With three recurrent digits, the pairs are exactly $ac,ca,ad,da$
  where $c+d-a$ is a decimal digit different from $a$. Indeed a
  flexible run with digits $a,b$ already uses $aa,ab,ba$ at its
  two boundaries, leaving too few edges to visit and leave a third
  digit. A run with digits $c,d$ forces all four displayed edges at
  its boundaries. Its sum condition gives $b=c+d-a$. Conversely
  these four edges give the constant output $(c-a)(c-b)$.

Four recurrent digits with just four edges would make the strongly
connected recurrent graph a cycle, impossible for an irrational.
