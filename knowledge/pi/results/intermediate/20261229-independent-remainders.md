# What sign and sparse tails can change in the archimedean jet bound

**Label** — `proof sketch`. This addresses the analytic half of
[jet denominators](20261229-jet-denominators.md), including cancellations
inside a full determinant. There is a distinction between restricting
each remainder separately and requiring all remainders to come from
one decimal. The latter is not covered.

Fix a row and column minor as there. Keep $e^{2\mathrm i\pi}=1$ and
the entire logarithmic frame. Write the centres as
$j(2\mathrm i\pi+\rho_i z_i)$, where $\rho_i$ are any nonzero
complex scales and $|z_i|\le1$. Let $P(z)$ be the determinant, using
the exact logarithm. Each coordinate has degree at most
$$
 D_i=\sum_{\rm cols}\alpha_i-\sum_{\rm rows}\beta_i.
$$
Assume $P$ is not identically zero, so these numbers are nonnegative.
Indeed in a matching the exponent in each entry is at most
$\alpha_i-\beta_i$. The exponential substitution of the linked
note is unipotent on the full retained rows and makes no difference.
For the full-row minor
$$
 \sum_i w_iD_i\le (1-Z)MH,\qquad
 1-Z=1-\theta+O(1/m)+o_H(1).
$$
Use the maximum over the complex unit polydisc as reference. This
reference already allows all cancellations in the determinant.

## An independent restriction at each coordinate

First restrict $z_i$ to any real interval of length $l_i>0$ inside
$[-1,1]$. The log of the reference maximum drops by at most
$$
                   \sum_i D_i \log(4e/l_i).
$$
At degree $D>0$ use the $D+1$ equidistant interpolation nodes. The
sum of absolute Lagrange basis values on the unit disc is at most
$(2D/l)^D 2^D/D!\le(4e/l)^D$. Apply one coordinate at a time.
In particular a prescribed sign costs $O((1-Z)MH/\min w_i)$,
even when the bound is on the full determinant and uses the phase
of every term.

The same conclusion in scale holds on certain very thin sets.
For each coordinate let the allowed normalized values include
$$
 E_i=\left\{a_i+\sum_{j\ge1}\xi_j t_{ij}:\xi_j\in\{0,1\}\right\}
 \subseteq\{|z|\le1\}, \qquad
 0<|t_{i,j+1}|\le |t_{ij}|/10 .
$$
Put
$$
 L_i=\sum_{j\ge1}2^{-j}\log(10/|t_{ij}|).
$$
If the sums are finite, the drop on $\prod_i E_i$ is at most
$\sum_i D_iL_i$. In fact the log of the reference maximum minus
the expected log modulus under independent fair choices is at most
this same quantity.

To see this in one variable, fix a root $r$ with $|r|\le2$. Choose
a closest branch to $r$. A random branch first differs from it at
$j$ with probability $2^{-j}$. Its distance to that branch is at
least $8|t_j|/9$, so its distance to $r$ is at least $4|t_j|/9$
by minimality and the triangle inequality. Compare with
$|z-r|\le3$ on the disc. For $|r|>2$ the ratio is at most 3
and $|t_j|\le2$ by the diameter assumption. Sum over roots with
multiplicity. Successive integration proves the multivariable
assertion by replacing the coordinates of a maximizer one at a time.
At each step the log deficit from the global maximum is nonnegative
and integrable by the preceding estimate.

This argument also gives one fixed choice for an unbounded sequence
of degrees. For any predetermined sequence of nonzero polynomials
use Fatou's lemma on the deficits divided by $\sum_i D_iL_i$,
omitting constants. Some choice has liminf at most one. For example
it incurs at most twice the bound along an infinite subsequence.

## Powers with a one-position choice

As a concrete test take a signed marker of fixed amplitude at each
position $r^k$ or $r^k+1$, for a fixed integer $k\ge2$ and all
sufficiently large $r$. These are singleton clusters with diverging
gaps as in [fixed rectangles](20261229-fixed-rectangles.md).
At a cut $n=r^k+1$, normalize the remainder by twice the signed
amplitude times $10^{-(r+1)^k}$, absorbing $2\mathrm i$ into
the scale. One can even prescribe the next $J$ choices for fixed
$J$. The remaining independent choices give the set above, with
$$
 |t_j|=\tfrac9{20}\,
       10^{-((r+J+j)^k-(r+1)^k)},\qquad
 L_i=O_{k,J}((r+1)^{k-1}).
$$
The estimate follows by binomial expansion and convergence of
$\sum 2^{-j}j^k$. For cuts of this form with $w_i\asymp n_i$,
the normalized loss in the full determinant is therefore
$$
 O_{k,J}\big((1-Z)(\min n_i)^{-1/k}\big).
$$
This is $o_d(1/m)$ at the cutoff of the jet note. The size of
the loss for a thin alphabet cannot in general be replaced by
a constant per degree. On a set of diameter comparable to $|t_1|$
the polynomial $(z-a)^D$ with $a$ one of its points loses at
least $D\log(1/(2|t_1|))$ in log maximum.

This example tests the analytic norm only. Its ordinary relative
gaps are too small to supply the exceptional tuples in the linked
note. Also the choices after two cuts of a single decimal overlap.
After fixing all digits between the cuts, the two unnormalized remainders differ
by a fixed rational, and more generally at any two fixed cuts this
difference has finitely many possible values. Even a nonzero
polynomial can vanish on the resulting joint set, by taking a product
of the corresponding affine factors. The product-set estimate does
not apply to that restriction or to a unique prescribed continuation.
It gives no exclusion of power positions for $\pi$. The specific
information that could still improve an analytic estimate is the
shared continuation or additional algebraic structure of the actual
minor, beyond individual signs and sparse tail alphabets.
