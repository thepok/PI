# Marker gaps at loops three and six

**Label** — proof sketch. Suppose the recurrent decimal digits of
$\pi$ are $a\in\{3,6\}$ and one other digit $a+t$. Use one-based
fractional positions, fix a cutoff beyond which the two digits
suffice, write $A$ for the positions of $a+t$ after this cutoff and
$F=|A\cap[1,X]|$. Let $E$ be the **third largest digit count** through
$X$ in $\pi^2$. No restriction on representations by sums, divergence
of gaps, or adjacency in either stream is imposed. Write
$H=\lfloor\log_2 X\rfloor$, $L=\lceil\log_2 H\rceil$.

With the integer Subspace Theorem input of
[change alternative](20261229-change-alternative.md), one has
$$
     \left(E+\frac{LF^2}{H}\right)(E+LF)=\omega(H^3).
                                                                \tag{1}
$$
In particular $\max(F,E)=\omega(H^{4/3}/L^{2/3})$. At
$F=O(H^{5/4}/\sqrt L)$ one has $E=\omega(H^{3/2})$.
With Anderson's Theorem 4 as in that note, let $G=H^{3/2}/L$.
Then
$$
  \left(E+\frac{LF^2}{H}\right)(E+\sqrt H\,F)\gg G^3 .            \tag{2}
$$
Thus $\max(F,E)\gg H^{5/3}/L^{4/3}$. At $F=O(G)$ one has
$E\gg G^{3/2}$.

In particular for these backgrounds **two recurrent digits in the square
are impossible** at the indicated sparse marker rates. This rules
out the matched gaps $|t|=1,2,5$ from
[two scales](20261229-two-scale-markers.md) in this range even
with unbounded multiplicities. Earlier
[frequent sums](20261229-frequent-sums.md) required many ninefold
representations under the stronger three-pair hypothesis for the
square. The new argument uses the changing phase after a marker.
It gives no such exclusion for the terminating backgrounds $0,9$ and does
not settle the three-pair question for $\pi$ alone.

## Arithmetic and selection

We prove with uniform implied constants
$$
   \left(E+\frac{LF^2}{H}\right)(E+h LF)\gg (hH)^3,               \tag{3}
$$
where $h$ is any sufficiently large fixed power of two in the first
version, or $h\asymp\sqrt H/L$ in the second. Since
$E+hLF\le h(E+LF)$, taking lower limits first at fixed $h$ gives
(1). The other assertions follow by substitution.

Use the good dyadic bands $(N,2N]$ with
$\lceil 3H/4\rceil\le\log_2 N\le H-4$ from
[change alternative](20261229-change-alternative.md#many-changes-with-a-clean-left-neighborhood).
There are $\gg H$ such bands and each interval of $4N/h$ digits
in them has a marker, by using multiplier $9$ and converting changes
to markers. In the first version this follows from just the
[one-term estimate](20261229-change-alternative.md#independent-bound-from-the-integer-subspace-theorem)
for $\pi$. The lower bound on $F$ is $\gg hH$.

We may assume $F<H^2$, $E<(hH)^{3/2}$ and $hLF<(hH)^{3/2}$,
else (3) follows directly since $LF^2/H\gg hLF$. Keep $\gg H$ good bands with
$$
            S_N=|A\cap[N/H^4,2N]|\ll LF/H.
$$
This holds on enough bands since each marker is counted in $O(L)$
bands. In each kept band choose $\asymp h$ markers $n$, each preceded
by a gap $>N/H^4$ and having its successor inside the band. Indeed
divide into tiles of length $32N/h$, taking one marker in each of
the first, second and third successive blocks of length $4N/h$,
with another block of equal length left between each two used
blocks. The first two chosen markers are at least $4N/h$ apart.
Take the right endpoint of a successive gap larger than $N/H^4$
between them, which exists by the bound on $F$.

Keep only the most frequent of the 32 colors given by the next
five indicators of $A$ following each selected marker.
Denote the retained number by $M\asymp hH$. Take the two most
frequent digits in the square through $X$ as a set $Y$. There are
at most $8E$ errors, meaning positions with digits outside $Y$.
In pairs of selected markers $m,n$ in bands $J,N$ take $J\le N/H^6$.
This loses $O(h^2 HL)$ unordered pairs. As in
[the count of interference](20261229-change-alternative.md#what-actually-interferes-at-a-sum),
put $s=n+m$ and $W=\lfloor J/(2H^4)\rfloor$ and discard
$$
 \begin{aligned}
 &v-n\in[J/H^5,4J] \quad\text{for some }v\in A,\\
 &|v+w-s|\le W\quad\text{for some } v,w\in A,\ v,w<n .
 \end{aligned}
$$
The loss is $O(h LF)$ pairs including the close scales. The
cited covering argument applies verbatim to $A$, using only the
preceding gaps, the $O(h)$ selections per band and the support
size. The remaining sums are mutually separated by
$\gg 2^{3H/4}/H^4$, by the same preceding gaps.
Discard pairs with any error of the square within $H^6$ places
of $s$, costing $O(E)$ further pairs. We call the remaining pairs
clean. The total loss is $O(hLF+E)=o(M^2)$.

## Clean pairs must have different following gaps

Write
$$
     \pi=u+t\sum_{v\in A}10^{-v},\qquad
     u=v_0/(3\cdot10^{L_0}),\qquad 3\nmid v_0
$$
with the fixed cutoff $L_0$. After the cutoff the background square
and earlier linear terms, shifted sufficiently far past their sites,
give a phase $p'/9$ with $p'\in\{1,4,7\}$. This follows from
$10\equiv1\bmod9$. For a clean pair put
$U_n=\sum_{j\ge0}\mathbf1_A(n+j)10^{-j}$ and define $U_m$ likewise.
For any integer $-16\le k\le H^5$ one has on the circle
$$
 10^{s+k}\pi^2\equiv p'/9+10^k\,2t^2 U_n U_m+O(10^{-W/2}).       \tag{4}
$$
Indeed, the first exclusion leaves no marker in $[s-W,s+W]$.
Any sum there has one summand $n+q$ with $0\le q<J/H^5$ by
the two exclusions. The other is at least $m$ by its preceding gap.
Conversely all such terms of the product with total offset at most
$W$ occur in both orders. Earlier pair sums are integral after
scaling. Later terms cost $O((X+W)10^{H^5-W})$ by counting
representations. The preceding linear terms give the same phase
for all $k$ and the later ones have exponentially small tails.

Use the [finite test](20261229-square-gaps.md#the-finite-test).
With $k=-16$ the first digit in (4) is $p'$, and at $k=-4$
the next nine digits are tested with $Z=10^5$ and
$U_n,U_m\in[z/Z,(9z+1)/(9Z)]$, where $z$ is the common six-bit
prefix interpreted in decimal. Thus the exact same bounds of
that test apply to the nine-digit integer. Since all ten
observed digits lie in $Y$, we must have
$$
 \begin{array}{c|c|c}
 |t| & d & z\\\hline
 1,2,5 & 2,8,5\ \text{respectively} &100000\\
 3,6   & 2,8\ \text{respectively} &111111
 \end{array}
 \qquad  Y=\{p,p+d\},\quad p=p'\in\{1,4,7\}.                    \tag{5}
$$
In particular $p$ is common to all clean pairs.

For the first line put $q_n$ equal to the gap to the next marker.
For the second let $q_n$ be the length of the marker run beginning
at $n$. These integers are at least six. A clean pair cannot have
$q_n=q_m=q\le H^5$. Indeed put
$$
                   \mathcal D=[0,1/90]\cup[1/10,1/9].
$$
After subtracting $p/9$ from a square tail on $Y$, or subtracting
the tail from $(p+d)/9$, the result lies in $d\mathcal D$.
This holds up to $o(1)$ for the shifts below by the clean interval.

* In the first line $U_n=1+u_n10^{-q}$ with $1\le u_n\le10/9$,
  and likewise for $m$. Put $e=1$ for $|t|=5$ and zero otherwise,
  so $2t^2=10^e d$. At $k=q-e-2$, subtracting $p/9$ in (4)
  gives, modulo one and up to $o(1)$,
  $d(u_n+u_m+u_nu_m10^{-q})/100$.
* In the second line $U_n=(10/9)(1-u_n10^{-q})$ with
  $.9\le u_n\le1$, and likewise for $m$. Here $2t^2=9d$.
  At $k=q-3$ subtract (4) from $(p+d)/9$. Since
  $10^{k+2}d/9\equiv d/9\bmod1$, the result is
  $d(u_n+u_m-u_nu_m10^{-q})/90$ up to $o(1)$ modulo one.

Both values are in $d[.019,.023]$, separated from $d\mathcal D$
on the circle. This proves the claimed exclusion.

## The local price of a following gap

In the second line of (5) we have $\sum_n q_n\le F$ by
disjointness of the runs, sufficient for (7) below. Work now in
the first line, with $3\nmid t$.

For each selected $n$ the phase in the gap **before** it is $p/9$.
Indeed choose a start well inside that gap, with no error, marker
or marker sum in a radius $H^2$. The total number of excluded
sites is polynomial in $H$, negligible against $N/H^4$.
There the shifted square is exponentially close to the phase,
since at any position $j$ the pair multiplicity is at most $j$.
Thus its leading digit is the phase numerator, and among $Y$ only
$p$ is in $\{1,4,7\}$. Immediately after including the linear
term of $n$ the phase changes by $2tv_0/3$ modulo one, nonzero
by (5). Write the new phase as $p/9+\Delta$ with
$\Delta=1/3$ or $2/3$.

Let $w$ be an integer in $[n+C,n+q_n-C]$ with a sufficiently
large fixed $C$. At this shift the terms involving the marker at
$n$ and one other marker give a translated copy of the input.
Specifically modulo one
$$
 10^w\pi^2\equiv p/9+\Delta
    +d\sum_{v>w-n+e}\mathbf1_A(v)10^{w-n+e-v}
    +t^2\!\!\!\sum_{\substack{v,v'\in A\\v,v'<n,\ v+v'>w}}
                        10^{w-v-v'}+O(10^{-C}).                 \tag{6}
$$
Indeed use the entire series for the mixed term, paying for the
overcount of the diagonal at $2n$ since $2n\ge 2N\ge n+q_n$.
All other terms containing a later marker cost $O(10^{-C})$
by the geometric series. Take $C>L_0+10$.

If the next $C$ digits in the square lie in $Y$, then the earlier
pair sum in (6), including its coefficient, is bounded below by
an absolute positive constant. To see this, subtract the displayed
copy from the digit expansion of the shifted square, after
subtracting $p/9$ from both. The result is within $10^{-C}$ of
$$
     \{0,d/10,-d/10\}+[-d/90,d/90].
$$
Both choices of $\Delta$ lie a positive circle distance from this
set for each $d=2,5,8$. The copy must be subtracted here because
the earlier small markers can be numerous.

Now sum over $w$ and all selected $n$ in a single band.
Their gap interiors are disjoint, and the total loss to square
errors over **all** bands is $O(E)$, using $C$ fixed.
Every earlier pair contributing at $w$ has both sites in
$[N/H^4,2N]$ by the gap before $n$, and at least one in
$[N/2,2N]$ since $v+v'>n$. Even counting across all selected
markers in this band, a given ordered pair costs at most
$\sum_{w<v+v'}10^{w-v-v'}=1/9$. Consequently
$$
 \sum_n q_n \ll M+E+
        \sum_N S_N |A\cap[N/2,2N]|
       \ll E+LF^2/H.                                             \tag{7}
$$
The last sum uses only kept bands. The right side is $o(H^5)$
under our size assumptions, so all following gaps are within
the range of the clean-pair test.

At least half the $M$ gaps have size at most twice their mean.
By Cauchy–Schwarz the number of ordered pairs of equal gaps,
including self-pairs, is at least a constant times
$M^3/\sum q_n$. It is also $O(M+hLF+E)$ by the clean-pair
test. Together with (7) this proves (3).


## A finite-scale alternative without an eventual alphabet

Fix any digits $a\in\{3,6\}$ and $a+t\ne a$. For arbitrary digits
of $\pi$ now let $F$ count **all** departures from $a$ through $X$.
Write $B(T)$ for the number of digits outside $\{a,a+t\}$ through
$T$, and $B_*$ for their number on $(2^{3H/4},X]$. There is an
absolute $c_0>0$ such that at every sufficiently large scale
either $B_*\ge c_0 hH$ or
$$
 \left(E+hH B(H^5)+\frac{LF^2}{H}\right)(E+h LF)\gg (hH)^3 .    \tag{8}
$$
In the fixed-$h$ version the starting scale may depend on $h$.
In particular (1) still holds if $B(T)=O(\log T)$ for all large
$T$. Under Anderson (2) still holds for
$B(T)\le c'(\log T)^{3/2}/\log\log T$ for all large $T$, with
$c'>0$ sufficiently small. In the first case $B(H^5)=O(L)$,
in the second $B(H^5)=O(L^{3/2}/\log L)=o(hL)$. In each case
$hH B(H^5)\ll LF^2/H$ since $F\gg hH$. For fixed $h$ the
absorption constant is uniform in sufficiently large $h$ once the
constant in the exceptional digit count is fixed. These versions
allow infinitely many other digits.

To verify (8), take $u=3+a/9$ and replace $t\mathbf1_A(v)$ in
the expansion by $z_v=d_v(\pi)-a$, using its full nonzero support
for $A$. If $B_*<c_0hH$, delete tiles containing any exceptional
digit, retaining $\gg hH$ selections. Each retained marker lies
at least $N/h$ before its tile ends. Thus $z_v=t\mathbf1_A(v)$
holds throughout that much of its forward neighborhood. In (4)
this suffices even for the smaller band since $W\ll J/H^4$.
Consequently (5) and the equal-gap test still apply.

In (6) use $z_v z_{v'}$ for the earlier pair coefficients and
take absolute values when charging them. The copy now has
coefficients $2t z_v$ at offset $v$ from $n$. It still agrees
modulo one with the displayed copy to $O(10^{-C})$, unless some
exceptional $v$ satisfies $w-n<v\le w-n+2C$. Earlier offsets are
integral, and later ones cost a geometric tail. This adds at most
$O(MB(X))$ to (7), already enough to give $\sum_n q_n=o(H^5)$
since $B(X)\le F<H^2$. Repeat the count with $v\le q_n+2C\le H^5$.
The cost is now $O(MB(H^5))$, proving (8).
