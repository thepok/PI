# Signed projections with independently chosen error streams

**Label — proof sketch, conditional test.** Let $N=2^k$, $H=\lfloor\sqrt k\rfloor$,
$q$ the largest power of three at most $2k$, and $X_i=10^i x\bmod 1$.
Choose a finite simple regular graph of positive degree $d$ on distinct
starts in $[N,2N)$, changing with $k$. Write $-\rho$ for the least
eigenvalue of its normalized adjacency matrix. For each undirected edge
choose one orientation $ij$ and **any** integer $a_{ij}$. A useful initial restriction
is $3\nmid a_{ij}$, but we will also allow larger common factors.
Form the circle error
$$
 E_{ij}=X_i-X_j-a_{ij}/q\pmod1.
$$
No smallness or compatibility between edges is required. Write $h_m(Y)$
for the Shannon entropy in nats of the empirical distribution of
the $m$-digit prefixes of $10^uY\bmod1$, $0\le u<H$, including leading
zeroes. Define the cost
$$
 C=\mathop{\rm avg}_{ij}\left[
 \log 10-h_m(a_{ij}/q)/m+
 (h_m(E_{ij})+\log2)/m\right].
$$
All entries are finite statistics. One may minimize the summands separately.

Along any sequence with $\rho,C\to0$ and $m=o(H)$, every fixed word occurs with
asymptotically uniform frequency on the starts shifted by $0\le u<H$,
with multiplicity. For a fixed word of width $\Delta=10^{-\ell}$,
if it is missing on the extended sample $0\le u<H+m$ and $m\ge 3\ell+4$, then
$$
 \rho\ge c\Delta^2\qquad\text{or}\qquad C\ge c\Delta^3/(\ell+1). \tag{1}
$$
In the asymptotic statement one may take $m\to\infty$ sufficiently slowly.
Then if the minimum reduced denominator tends to infinity, the
rational deficit can be made $o(1)$ uniformly in all edge choices
by the [uniform-interval estimate](20261227-signed-lifts.md#proof)
applied to each fixed frequency and a diagonal argument. The
unproved input for $\pi$ is compressibility of the error streams on
such a graph. No claim is made of an arithmetic proof of this input.

## Proof

For $D=X_i-X_j$ the rational prefix is determined by the two prefixes
of $D,E_{ij}$ and one borrow. Hence the edge average of the entropy
deficit $\log10-h_m(D)/m$ is at most $C$. For $b\le m$ take a uniform edge and a uniform offset among $0\le u<H$ plus an independent
uniform offset $0\le v<b\lfloor m/b\rfloor$ restricted to multiples of
$b$. The entropy deficit of the $b$-prefix of the shifted difference for this mixed law is at most
$m C/\lfloor m/b\rfloor\le 2 b C$ by subadditivity, discarding the
remainder (its entropy is at most its length times $\log 10$) and
concavity. For (1) require absence also over these extra shifts, i.e.
on the starts shifted by $0\le u<H+m$. For the asymptotic frequency
conclusion take $m=o(H)$ so the boundary has vanishing weight.

At each mixed offset smooth the empirical probability of the vertex
tails by a uniform interval of length $r=\Delta/2$. Its density $f$
misses an interval of length $r$ under absence, so $\int f^2\ge1/(1-r)$.
With $K(y)=r^{-1}(1-\|y\|/r)_+$ the mean edge value of $K$ on the
shifted differences is at least $(1+\rho)\int f^2-\rho/r$: apply
the spectral inequality to the vertex densities pointwise then integrate.
Average over the shifts. For $b=3\ell+4$ the cell averages of $K$
differ from $K$ by at most $10^{-b}/r^2\le .001\Delta$. Under uniform
cells these averages have mean 1, second moment at most $1/r$ and
maximum at most $1/r$. If $\rho\le\Delta^2/32$, their expectation under
the mixed law exceeds $1+\Delta/4$. The relative entropy inequality
applied to $t(K_{\rm cell}-1)$, $t=r\Delta/8$, gives divergence at
least $t\Delta/4-t^2/r\gg\Delta^3$ since $e^z\le1+z+z^2$ for $|z|\le1$.
This proves (1).

For frequencies use any fixed smoothing length $r>0$ less than $1/2$.
Taking successively $k\to\infty$ at fixed $b$ and then $b\to\infty$
gives a mean edge value tending to 1 by the same deficit bound.
Consequently the offset mean of $\int(f-1)^2$ tends to zero.
The smoothed averages approach uniform for each $r$ and then
$r\downarrow0$ gives weak convergence of the original averaged law.

In fact all but a vanishing fraction of the vertices individually
have every fixed word frequency within any prescribed tolerance
of uniform over their $H$ shifts. At a random shifted vertex
take the mean of a given word indicator over the next $T$
positions. For fixed $T$ its mean squared deviation from the
uniform frequency converges to that for independent uniform
digits by the preceding assertion on longer words. This last
variance is $O(\ell/T)$ since disjoint readings are independent.
Averaging over the $H$ shifts changes the original vertex mean
by at most $2T/H$. Apply Jensen's inequality and let $T$ grow.
In particular the hypotheses for $x=\pi$ along a subsequence
would yield every word. No estimate here supplies them for $\pi$.

## Why many individually good edges do not suffice

Use complete bipartite graphs of arbitrarily large balanced size.
In each band prescribe as many copies as needed of two $3H$-digit
prefixes, one with free odd places and zeros elsewhere, the other
with free even places and zeros elsewhere. Their difference can be
made $1/q+O(10^{-3H})$ modulo one by adding a fixed 9 on every
negative place to turn the difference alphabet into ordinary digits.
Separate by zeros. This single irrational decimal misses 11. All
cross edges oriented from the first class to the second pass with
$a_{ij}=1$ and cost tending to zero at slowly growing $m$, since every
error window uses only 0 or only 9. But $\rho=1$. The centers in the
criterion can vary arbitrarily from edge to edge, and the graph can
have no triangles. To illustrate the spectral condition **alone**, one can take a
complete graph, or for triangle-free examples take Cayley graphs on $\mathbb Z/p$ with
$\lceil(\log p)^2\rceil$ random generators and their negatives. With
probability tending to one no signed triple sums to zero by a union
bound, and all nontrivial normalized eigenvalues tend uniformly to
zero by the elementary exponential tail bound for independent bounded
mean-zero cosines and a union bound over frequencies.



## A restriction on the numerators

Suppose $m\to\infty$ sufficiently slowly for the rational entropy
estimate to be uniform for all unit numerators. With **only**
unit numerators, the two limits $\rho,C\to0$ force $d=o(n)$ where
$n$ is the number of vertices. In particular complete graphs fail.

Indeed remove $o(nd)$ edges so each remaining error stream has
$h_m(E_{ij})=o(m)$ uniformly by Markov's inequality. On any
remaining triangle the oriented sum of the three numerators
must be zero modulo three, using opposite signs on reversed
edges. Otherwise the signed sum of the three errors modulo
one is a rational with a unit numerator up to sign. Its
prefix entropy is $m\log10-o(m)$ by the uniform estimate.
But the three prefixes determine its prefix up to a bounded
carry, giving entropy $o(m)$. On a remaining four-clique all
edges would thus be differences of vertex labels modulo three,
by choosing a reference vertex. No edge can have zero difference,
which would require four different labels.

If $d\ge\delta n$ along a subsequence for some fixed $\delta>0$,
every subset of size $\alpha n$ with $\alpha$ bounded below
would still span $\gg n^2$ edges. Indeed the original number of
oriented edges inside is at least $nd(\alpha^2-\rho\alpha)$ by
the spectral inequality. This survives the deletions. Starting
with the whole graph, choose a vertex of linear degree in the
current subset and pass to its remaining neighbors there.
Three repetitions leave a nonempty common neighborhood, giving
the forbidden four-clique.

Allowing some factors of three in the numerators removes that
specific obstruction. For example take $\lfloor q^{1/4}\rfloor$
vertices in a complete graph and prescribe at them the first
$3H$ digits of $j/q$ for consecutive integers $j$ starting at zero.
Space the starts by $4H$ inside the band. These prescriptions fit
simultaneously for all sufficiently large $k$ since the bands are
disjoint. Use the differences of the labels as edge numerators.
Their reduced denominators are at least $q^{3/4}$. The errors
have circular size at most $2\cdot10^{-3H}$, so their prefixes
are constant across the tested shifts when $m=o(H)$.
Thus both limits are possible for one constructed decimal
with sufficiently slowly growing $m$. No analogous construction
of this many aligned vertices in the actual digits is known here.
