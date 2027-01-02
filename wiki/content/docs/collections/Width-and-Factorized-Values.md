+++
title = "Width and factorized values"
weight = 1
+++

Over one ordered input every joint question costs time linear in the input
([Joint readings are automata](../../several-bases/joint-readings-are-automata/)). Over relations
with no order of their own it does not: the worst case grows as a power of the input whose exponent
depends on the question. This chapter introduces the two tools the rest of the part uses: the
**width** of a relation, which measures how much order a collection still has, and **factorized
values**, which represent a large answer set compactly.

## Cycles of relations

Take \(k\) domains \(X_0, \dots, X_{k-1}\), each totally ordered, and relations
\(R_i \subseteq X_i \times X_{i+1}\), indices taken mod \(k\). A **\(k\)-cycle** is a choice of one
value in each domain, \((x_0, \dots, x_{k-1})\), with every \((x_i, x_{i+1})\) in \(R_i\). Write \(N\)
for the total number of tuples. Triangles are 3-cycles, squares 4-cycles, hexagons 6-cycles.

As a joint question this is a conjunctive query over the cycle of shared values. Without order, its
worst case reaches the fractional edge cover bound of Atserias, Grohe and Marx: a \(k\)-cycle can have
about \((N/k)^{k/2}\) answers, when every relation is a complete bipartite block on about
\(\sqrt{N/k}\) values per side.

## Chains and width

Order the pairs of a relation by the product order: \((x, y) \le (x', y')\) when \(x \le x'\) and
\(y \le y'\). A **chain** is a set of pairs that are pairwise comparable, a monotone path through the
relation. The **width** \(w(R)\) of a relation is the least number of chains that cover it.

- A relation of width 1 is monotone: as \(x\) grows, \(y\) never falls. The relations between the
  tracks of one ordered input are of this kind.
- By Dilworth's theorem the width equals the largest set of pairwise incomparable pairs, pairs
  \((x, y)\) and \((x', y')\) with \(x < x'\) but \(y > y'\). It is computed by patience sorting.
- A complete bipartite block is as wide as its smaller side, in any order of the domains.

For example, \(\{(1,1), (2,3), (3,2), (4,4)\}\) has width 2. The pairs \((2,3)\) and \((3,2)\) cross,
so no single chain holds both, and the chains \(\{(1,1), (2,3), (4,4)\}\) and \(\{(3,2)\}\) cover it.

Width interpolates between the two extremes. It is 1 for the relations of one ordered input, and
about \(\tfrac{4}{3}\sqrt{N}\) for a uniformly random relation: draw \(N\) pairs uniformly on
\(2\lfloor\sqrt{N}\rfloor\) values per side, and the width over \(\sqrt{N}\) tends to \(4/3\) in
probability. At density \(s^2\) the limit is \(2s/(1+s)\).

## The width fact

One inequality carries most of the proofs that follow.

**Lemma A.** For sets \(P \subseteq X_i\) and \(Q \subseteq X_{i+1}\), a relation of width \(w\) has
at most \(w(|P| + |Q| - 1)\) tuples in \(P \times Q\).

The proof is one picture. One chain's tuples in \(P \times Q\) are pairwise comparable, so they form a
monotone staircase in the \(|P|\) by \(|Q|\) grid, which visits at most \(|P| + |Q| - 1\) cells.

So a width-\(w\) relation contains no complete bipartite block with \(w + 1\) values on each side.
Bounded width is a stronger condition than bounded degeneracy, and it is what the cost bounds of this
part rest on.

## Factorized values

A large answer set can be stored as a formula of unions and products over its tuples, instead of as a
list. A **factorized value** is a term built from:

- A leaf: one tuple.
- \(0\), the empty union, and \(1\), the empty product.
- A union \(s + t\) of two values.
- A product \(s \times t\) of two values.

Its **expansion** is a set of tuple sets: a leaf stands for the set holding it, a union for both
children's sets, a product for every union of one set from each child. A value is **valid** when
every union is disjoint and every product joins tuple sets from different relations, so that its sets
number exactly the sum, or the product, of its children's. Its **size** is its number of distinct
subterms: stored hash-consed, each shared subterm counts once.

A path shows why this helps. Take a value \(y\) with three tuples in, \(r_1, r_2, r_3\), and three
tuples out, \(s_1, s_2, s_3\). The nine paths through \(y\) listed one by one cost nine products.
Factorized they are one product of two unions,

$$
(r_1 + r_2 + r_3) \times (s_1 + s_2 + s_3),
$$

and the cost grows as the sum of the degrees, not their product.

A cycle resists this. Its last tuple must close back to its first value, so the two ends of a path
cannot be chosen independently. How much of the saving survives the closing constraint is the
question the next chapters answer, and the answer is governed by width.

## Width does not bound the number of cycles

Bounded width does not make the answer set small. For every \(k \ge 4\), width-1 relations through
one hub have \(m^2\) \(k\)-cycles over at most \(k m\) tuples, more than \(C N\) once
\(m = C k + 1\), for any constant \(C\). What width bounds is the factorized value of the cycles, not their number. On structured
families the number grows as \(N w^{k-2}\):

- On bands of width exactly \(w\), once \(w \ge k - 1\) and the band is long enough, the number of
  \(k\)-cycles lies between \(N w^{k-2} / (4k (2(k-1))^{k-1})\) and \(2^k N w^{k-2} / k\).
- On uniformly drawn relations of \(s\) pairs on \(m\) values per side, the mean number is exactly
  \(m^k (s/m^2)^k\). Almost every draw, all but a share \(4k/(m^2 \rho^k)\) with \(\rho = s/m^2\), has
  between half and one and a half times the mean, so it tracks \(N W^{k-2}\) in its width \(W\).

## Results and their Lean theorems

| Result | Lean |
|---|---|
| Lemma A: a width-\(w\) relation has at most \(w(\lvert P \rvert + \lvert Q \rvert - 1)\) tuples in \(P \times Q\). | `LemmaA.lean`, `lemmaA`, `chain_card_le`. |
| A complete bipartite block is as wide as its smaller side, in any order. | `BipartiteWidth.lean`, `width_product`, `width_product_relabel`. |
| The width of a uniform random relation over \(\sqrt{N}\) tends to \(4/3\), and to \(2s/(1+s)\) at density \(s^2\). | `RandomWidthUniform.lean`, `tendsto_width_sqrt`, `tendsto_width`. |
| A factorized value's union and product sets number the sum and the product of its children's. | `FVal.lean`, `card_exp_add`, `card_exp_mul`. |
| Width does not bound the number of \(k\)-cycles for any \(k \ge 4\). | `FlatCycles.lean`, `width_not_bound`. |
| On bands the number of \(k\)-cycles is between the two bounds above. | `BandCycles.lean`, `width_band`, `band_tracks`. |
| On uniform relations the mean is \(m^k (s/m^2)^k\), and almost every draw tracks \(N W^{k-2}\). | `UniformCycles.lean`, `mean_eq`, `card_bad_le`, `good_tracks`. |

## Relation to known work

The worst-case bound is the fractional edge cover bound of Atserias, Grohe and Marx, met by worst-case
optimal joins. Minesweeper (Ngo, Nguyen, Ré and Rudra) also prices joins on ordered, indexed data by
their structure, through the size of a certificate rather than through width. Factorized values are the d-representations of Olteanu and Závodný. Width is Dilworth's
width of a relation under the product order. Its limit on random relations, \(2\sqrt{\rho}/(1+\sqrt{\rho})\)
at density \(\rho\), is Seppäläinen's law for increasing sequences of independent points on the planar
lattice (Ann. Appl. Probab. 1997), a last-passage percolation result that the Lean library proves.
Width is also a problem of graph drawing. Dujmović, Pór and Wood's track layouts show how to color
the edges of a drawing on fixed-order tracks so that no two edges of one color cross. Drawn on two
tracks in the domains' given orders, two tuples cross exactly when they are incomparable, so a color
class is a monotone chain and the fewest colors is the width. Their 2-track thickness lets the layout
choose the track orders, so it is at most the width. Lower bounds on factorized representations of
joins, such as those of Berkholz and Vinall-Smeeth, concern the exponent of \(N\) over worst-case
data. This part instead fixes the width of the relations and asks for the exact dependence on \(N\)
and \(w\). Full entries for every work named here are on the [References](../../references/) page.
