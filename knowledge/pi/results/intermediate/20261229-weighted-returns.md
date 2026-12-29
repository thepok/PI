# Short-window factor complexity via weighted first returns

**Label** — `proof sketch`. With the hypotheses, arithmetic input and notation of
[short complexity](20261228-short-complexity.md),
the coefficient $2.004$ there can be replaced by **2.025**. In
particular, except on $O_\epsilon(h^2\log^2 h)$ dyadic bands
$[P,2P)$, every interval $I$ of $M\ge C_\epsilon n$ starts
within such a band and $P/h\le n\le P/8$ satisfies
$$
             p_I(n)\ge (2.025-\epsilon)n .
$$
More strongly, for **every** subset of $I$ obtained by deleting
$D$ arbitrary starts, the surviving classes number at least
$(2.025-\epsilon-3D/M)n$. Thus even after a third of the
starts are deleted there remain at least $(1.025-\epsilon)n$ classes.
This counts length-$n$ factors of actual π even modulo invertible
affine changes of digit values. The same gain applies to the filtered
streams in that note, in particular high differences. The argument
improves the short-scale combinatorial estimate. At fixed proportional
lengths the two-term theorem already separates all starts.

Retain $s=n-O(\eta n+1)$ and $B=M/s+s$ from the linked note.
Use its first return distances $d_t$ within $I$ but now cap at
$3s$, also for a last occurrence. Put $x_t=d_t/s-1\in[0,2]$, and
write $\sum$ for the sum over starts $t\in I$. Two weighted
inequalities suffice. First put
$$
 g_0(x)=\max(0,\min(7x/12,1-x)),\qquad
 g(x)=g_0(x)-\mathbf1_{1/2<x\le2/3}\frac{(x-1/2)^2}{2x},
$$
with $g(0)=0$. Then
$$
              \sum(x_t-1)\ \ge\ \sum g(x_t)-O(B).               \tag{1}
$$
Indeed use the short runs of first returns $d=(1+x)s<2s$
and the gap bounds preceding (5) of the linked proof. For consecutive
short runs of parameters $0\le x\le y<1$, in either order, put
$f(x)=x(1-x)$. After charging $s(f(x)+f(y))/2$ for the two
deficits, the uncapped gap estimate pays at least $s/2$ times
$$
 \begin{cases}
  3x^2-2xy+y^2,& y-x\le 1/2,\\
  x^2+x(2y-1)+y(1-y),&y-x>1/2,
 \end{cases}
$$
up to $O(1)$. We check the effect of the lower cap.

For the $R=rs$ nearest places of an adjacent gap, $r\le1/2$,
the bound $Rx-O(1)$ for their sum of $x_t-1$ now loses at
most $s(x+r-1)_+^2/4$. Indeed if the minimum is $x-a<x$
then $0<a\le r$. As in the linked proof, the nearest $as-1$
places beat this minimum by at least $\min(1-x+a,1-r)$, allowing
for the new cap 1. Subtracting $Rx$ leaves at least
$s a\min(1-x+a-r,1-2r)-O(1)$, as needed.

With $v=1+x-y$, the linked gap argument assigns fractions
$r_y=\min(1/2,v)$, $r_x=(v-1/2)_+$, up to rounding. Thus inside
the preceding cases the total loss is at most
$\big((x+r_x-1)_+^2+(y+r_y-1)_+^2\big)/2$.
The remaining expression is still at least $xg(x)+yg(y)$.

* In the first case with $y\le2/3$, the loss is paid for by
  $g_0-g$, since $3x^2-2xy+y^2\ge7(x^2+y^2)/12$.
  For $y>2/3$ the excess over $7x^2/12+y(1-y)$ is at least
  $(2-12/29)y^2-y$ by minimizing in $x$. This is at least
  $(y-1/2)^2$, covering both losses.
* In the second case the loss is at most $x^2/2$, paid by
  $x(2y-1)$ since $y>x+1/2$.

A run at $x$ has at most $sx+1$ places, so summing both
charges pays for every deficit and for $g$ at each place up
to $O(B)$ from the runs and the two ends. This proves (1).

Second, for $c=1/4,1,5/4$ and $x>0$ put
$$
 \Gamma_c(x)=\mathbf1_{|x-c|<1/2}
            \left(1+\frac{1-2|x-c|}{x}\right).
$$
Set $\Gamma_c(0)=0$. Then
$$
                  \sum\Gamma_c(x_t)\le M+O(B).                  \tag{2}
$$
For $c=1/4$ the apparent singularity at zero needs a rounding
convention. In (2) and the certificate below, replace
$\Gamma_{1/4}$ by $\min(10,\Gamma_{1/4})$ at positive $x$.
Count the runs of **all** matches with $|x-c|<1/2$, whether
first returns or not. There are $O(M/s+1)$ of them by the
spacing argument after (3) in the linked proof, since no two
distances in this open interval differ by as much as $s$.
Successive runs at $x,y$ leave a gap of length at least
$$
  s(1-|x-y|)-1
  \ge s(1/2-|x-c|)+s(1/2-|y-c|)-1 .
$$
This also holds for equal parameters by the merging property.
Charge each run its own length and $s(1-2|x-c|)$ for its
two half-gaps. This controls its length times $\Gamma_c(x)$
up to $O(1)$ by the length bound $sx+1$ and bounded weights.
The two missing ends cost $O(s)$, giving (2).
There are at most $O(M/s+1)$ starts with $x_t=0$ by that
same run bound.

The following inequality holds for $0<x\le2$.
$$
 880(x-1)+3120g(x)+181\Gamma_{1/4}(x)+205\Gamma_1(x)
                      +164\Gamma_{5/4}(x)\ \ge\ 650.             \tag{3}
$$
When the cap 10 is active the claim is immediate. For
$0<x\le1/4$ the left side is at least
$2700x-337+90.5/x$, and for $1/4\le x\le12/19$
it is at least $2700x-1061+271.5/x$ before the loss from $g_0-g$.
Both exceed 650 by AM–GM. Where that loss applies it is at most
65 and the second expression is at least 832 for $x\ge1/2$.
On $[12/19,2/3]$ the first two terms alone pay at least
$2240/3-65>650$. On $(2/3,1]$ they total $2240(1-x)$.
Retain only $\Gamma_1$ up to $3/4$, then both $\Gamma_1$
and $\Gamma_{5/4}$ beyond $3/4$. The resulting expressions
are concave on the respective intervals and at least 650 at their
ends, using one-sided limits at $3/4$. For $x\ge1$ the sum
is increasing on each interval cut out by $5/4,3/2,7/4$, by
differentiation. The values at 1 and at the downward jumps
$3/2,7/4$ are $656,\,440+164(4/3),\,660$, respectively.

Sum (3) and apply (1) and (2). The weighted cost of the three
occupancy bounds is $550M+O(B)$, so
$4000\sum(x_t-1)\ge100M-O(B)$. For a class of multiplicity $m_w$ the distances telescope
to at most $M+3s$, and are also at most $3sm_w$ in sum. Hence
$$
 \sum_w\min(M+3s,3s m_w)\ \ge\ \sum d_t\ \ge\ 2.025s M-O(s B).
$$
Dropping $D$ starts loses at most $3sD$ on the left,
which gives the claimed improvement. As before this leaves open
a fourth recurrent adjacent pair and any quantitative superlinear
rate for the short-window count. The arithmetic assumption is precisely
the [varying-cofactor estimate](20261228-mask-bases.md#exceptional-scales-with-independent-cofactors)
used for match lengths in the earlier proof. Using its alternative
Darling estimate instead gives the same combinatorial improvement
with the larger exceptional-set bound there.
