# The last jump-eight case forces all 49 possible pairs in the square

**Label** — proof sketch with an exact finite check. Assume the
jump-eight exception of [fixed phases](20261229-fixed-phases.md).
Thus the decimal of $\pi$ has three recurrent adjacent pairs, the
marker positions A have distinct positive differences on a tail,
h is 8 or -8, and 3, 6, 9 all disappear from the square. Use that
tail as A and put J(X)=|A intersect [1,X]|. Write B_w(X) for the
number of copies of w contained in the first X fractional digits
of the square.

Every ordered pair over **0,1,2,4,5,7,8** recurs in $\pi^2$.
For every sufficiently large X one has

* B_00(X)=X-o(X).
* B_128(X) >= (1/4-1/76) J(X)^2 - O(J(X)).
* B_w(X) >= J(X)/16-O(1) for the 46 pairs other than 00, 27 and 28.
* 2 B_27(X) >= J(X)-J(X/2)-O(1). In particular
  B_27(X) >= J(X)/(2 ceil(log_2 X))-O(1), and it tends to infinity.

These are restrictions on a remaining exception. They do not exclude
that exception or supply an eighth digit by themselves.

## A finite count of isolated sums and isolated holes

Use an arbitrary finite Sidon set B with J elements. Write z_s for
the indicator of sums of two distinct elements of B and
U_l=sum_s z_s z_{s+l}, U=U_0=J(J-1)/2.
Counting binary triples centered at s gives the identity

    #(010) + #(101) = U - 2U_1 + U_2,

where z is extended by zero to every integer. For example subtract
the number of 111 from U_2 to count 101, and add the number of 111
to U-2U_1 to count 010. The right side is at least U/2-O(J).

Indeed put P(Z)=sum_{a in B} Z^a. For l=1,2 the coefficient C_l of
Z^l in P(Z)^2 P(Z^{-1})^2 is 4U_l+O(J), since P^2 has coefficients
2z_s plus J diagonal corrections of size one. Equally, setting E
equal to the nonzero signed differences of B, one has

    P(Z)P(Z^{-1}) = J + sum_{d in E} Z^d,
    C_l = |E intersect (E+l)| + O(J).

For any finite set the lag-two overlap is at least twice the
lag-one overlap minus the size, by intersecting the two consecutive
overlaps in their common middle translate. As |E|=2U, the result
follows. In fact C_2-2C_1 >= -2U-4J.

Take B=A intersect [1,X]. Through X the sums agree with the full
ones. Discard triples whose centers exceed X-5. Put $H=J(X)-J(X/2)$.
The discarded 010 centers cost at most $HJ+O(1)$ as every occupied
position beyond $X$ uses a summand above $X/2$. For a discarded 101
with both occupied endpoints above $X$, designate a summand
$a,a'>X/2$ at each endpoint. Then the remaining summands satisfy
$b'-b=2+a-a'\ne0$ for large $X$ since marker gaps diverge.
The difference determines $b,b'$ uniquely, so there are at most
$H^2$ such triples. End effects at $X$ cost $O(1)$.
By the shifted-double inequality of the fixed-phase note,
$76H\le J(X/4)+O(1)\le J-H+O(1)$. Thus
$$
      HJ+H^2\le (78/77^2)J^2+O(J)\le J^2/76+O(J).
$$

Away from fixed neighborhoods of linear terms and diagonals, losing
another O(J) positions, the uncarried coefficient at s is 128 z_s
with incoming carry e_s between -1 and 15 and
10 e_{s-1}+y_s=128 z_s+e_s, for square digits y_s. Use this at
the center and all offsets up to four either way. A pattern
101 starting at s forces e_{s+1} between 12 and 14, hence e_s=1
and y_s=9, impossible sufficiently late. At any remaining isolated
one s we therefore also have z_{s-2}=z_{s+2}=0. Consequently
e_s is -1 or 0. If -1 then e_{s+1}=-1 and y_{s+1}=9. Thus
e_s=0, giving 128 ending at s. This proves the second bound.

For 00 use J(X)=O(X^{0.019}) from the fixed phases result.
All but O(J(X)^2) sites are away from coefficients and have the
next two coefficients zero as well. A sufficiently late negative
carry there would give a 9 at a following position. Otherwise the
carry is zero by the same two-step contraction, giving density one
of 00.

## Forcing 46 pairs near markers

Fix the desired pair ab. Use the carry test of the fixed phases note
at a late marker n with reference digits d_i of $2h\pi$ and ordered
counts s_i from strictly earlier markers. Within a block assume
first that no diagonal occurs, so s_i=2z_i with z_i in {0,1}.
Read the block backwards. A state (x,t) has incoming carry x in
[0,15] and t indicating whether the digit already output immediately
to the right equals b. For v=x+d_i+128z_i, output y=v mod 10 and
pass to (floor(v/10),1_{y=b}). Forbid y in {3,6,9} and forbid
y=a when t=1. At the right boundary allow every carry with t=0,
so no restriction is imposed across blocks.

For each sign, using the first 80000 digits in disjoint blocks of
50, the companion script finds five blocks for each of the 46
pairs claimed above. In each block a singleton offset is forced
occupied or three offsets force at least two occupied, as long as
the pair is absent inside the block. The test computes extendible
carry states through earlier digits, then intersects occupied-bit
masks over valid continuations to the right for each state. If
requiring z_i=0 leaves no paths, i alone works. Otherwise record
each j>i always occupied given this vacancy. Three indices joined
in all three ways form the required triple. The latest fifth block
ends at position 30350 for h=8 (target 70) and 76600 for h=-8 (target 40).
These implications hold at actual late markers by the same fixed
offset compactness argument as in the fixed phases note.

Let W<=15 be the number of selected offsets. At each late marker
without ab in any of its five blocks, every selected block gains
at least one ordered unit above its number of offsets except for
at most one containing a diagonal. This exceptional block loses
at most three. Thus the demand is at least W+1. Through X there
are only W J(X) slots by distinct positive differences. At most
B_ab(X)+O(1) markers can be exempted, since the windows become
disjoint and the final truncation costs O(1). Hence
B_ab(X) >= J(X)/(W+1)-O(1), proving the claim.

## The pair 27

At an occurrence of 9851 in the reference starting at i, use the
five-place block beginning there. The first occurrence is i=45712
for h=8 and i=1491 for h=-8. For every fifth reference digit,
initial carry 0 through 15 and ordered counts in {0,1,2} with at
most one 1, absence of the forbidden three digits and of 27 forces

    s_i+s_{i+4} >= 2.

This is the small integer check in the script. Through the marker
cutoff X/2 the two selected slots per marker can leave at most
2E+O(1) unused, where E is the number of markers up to X/2
with 27 inside the tested block. For every marker between X/2
and X-i-4, excluding E' further markers witnessing 27 there,
some selected representation has a smaller summand at most X/2.
That slot was still unused at the cutoff. Thus
J(X)-J(X/2) <= 2E+E'+O(1) <= 2 B_27(X)+O(1). Sum over the
dyadic cutoffs descending from X for the logarithmic variant.
Recurrence also follows directly from unbounded marker counts in
proportional intervals.

## Reproduction

Run `python workflows/experiments/pi_square_49.py` with assertions enabled. It certifies the
reference digits by Machin's formula and the alternating series,
with integer rounding enclosures at 80020 decimal places.
