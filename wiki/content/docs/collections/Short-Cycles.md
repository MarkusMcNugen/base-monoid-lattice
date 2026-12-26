+++
title = "Short cycles"
weight = 2
+++

Triangles, squares and pentagons are where the cost of cycles of relations first shows its shape.
This chapter prices each of them in \(N\) and \(w\), with one idea doing most of the work, the
**degree order**, and shows why it stops being enough at the hexagon.

## The degree order

Process the values in order of non-increasing degree, ties broken once and for all. Each value takes
every cycle still passing through it, and is then deleted. A cycle is taken exactly once, at the
first of its values in the order, since until then none of its values has been deleted. Each value
processed late has few live neighbors left, and each value processed early is charged to its own
large degree. The rest is bookkeeping with the width fact
([Lemma A](../width-and-factorized-values/#the-width-fact)).

A second fact helps throughout. A chain is a forest: in a cycle of a chain's pairs, both ends of the
earliest pair have later pairs, which forces the next pair of the chain to equal it. So a width-\(w\)
relation is a union of \(w\) forests, and the sum over its edges of the smaller end degree is at most
twice the forest count times \(N\), as in Chiba and Nishizeki's bound for listing 4-cycles.

## Triangles

The generic join lists triangles by intersecting, for each tuple \((b, c)\) of the middle relation
\(R_1\), the values before \(b\) in \(R_0\) with the values after \(c\) in \(R_2\), paying the smaller
side. Its cost is at most

$$
\lvert R_1 \rvert + w(R_1)\,\bigl(2 \lvert R_0 \rvert + \lvert R_2 \rvert\bigr).
$$

The join is order-oblivious, so the bound holds with \(w\) minimized over every order of the domains.
Bands give \(\Theta(N w)\) triangles, so it is tight. Measured on 17 instances, the work over \(N w\)
is constant per family, with slope 1.02.

In the degree order, a triangle through \(v\) closes by a tuple between \(v\)'s live forward and
backward neighbors. By Lemma A those tuples are at most \(w\) times the neighbors, so the triangles
number at most \(w N\).

## Squares

At width 1 the square has a shared DAG of size \(O(N \log N)\). After a pass that drops values no
neighboring relation uses, root the square at its first domain. The cycles through one root value
\(\alpha\) are paths \(\beta, \gamma, \delta\) whose ends lie in \(\alpha\)'s partner intervals. The
values \(\gamma\) whose \(\beta\) and \(\delta\) lists both lie inside those intervals form one
contiguous run, covered by \(O(\log N)\) nodes of a Pyramid of unions. At most four values straddle an
interval end, and each is cut to contiguous pieces. The value is that Pyramid, shared across every
root, with at most \(1 + 70 N + 18 N \lceil \log_2 N \rceil\) nodes and edges.

At width \(w\), the degree order gives a value with no logarithm. A value \(v\) takes every cycle still
through it, keyed by the value \(u\) opposite it on the cycle. The cycles keyed by \((v, u)\) are the
product of \(v\)'s live neighbors on its two paths of length two to \(u\). Deletion restricts every
later key to a box of live values, so each key has a product and each cycle lands under exactly one
key. The work at \(v\), over each live neighbor \(x\), is at most \(\min(\deg x, \deg v)\), and the
forest bound sums that to a value of size at most \(4 w N\), so at most \(16 N w\).

The same value stored along one variable is a reading of that variable's order: a span contains the
cycles whose root value lies in it, and the cut law is disjoint union. A Pyramid over the root values
reads any span, and every consistent cut, in at most \(2 \log_2 n\) pieces, at most four times the
static size plus four per root value. Measured on 17 instances, the width-\(w\) value is at most
\(1.23 N w\), and stored along one variable at most \(2.15 N w\).

## Pentagons

A pentagon through \(v\) closes by a tuple of the opposite relation between \(v\)'s two two-step
frontiers. Keyed by that tuple, with the two-step sides as shared nodes, the value has size at most
\(4 w N + 4 w^2 N\), so \(O(w^2 N)\).

## Where the degree order stops

For the hexagon the degree order alone is \(O(w^{1.5} N^{1.5})\), and that rate is met: on a width-2
hub instance, \(d\) values share one middle, and private hexagons lift them above it, so in every order
non-increasing in degree each of them lists the \(d^2\) middle values. That is \(d^3\) meeting values
against \(N = 8 d^2 + 4 d\). The same instance's best value is one product of about \(1.1 N\). So the
order is the problem, not the instance, and the hexagon needs the finer order of
[the next chapter](../the-hexagon/).

## Results and their Lean theorems

| Result | Lean |
|---|---|
| The generic triangle join costs at most \(\lvert R_1 \rvert + w(R_1)(2 \lvert R_0 \rvert + \lvert R_2 \rvert)\). | `Triangle.lean`, `triangle_join`. |
| Grouping the square's cycles by \((\alpha, \gamma)\) costs at most \(2p + \lvert R_1 \rvert + \lvert R_0 \rvert + w(2p + \lvert R_2 \rvert) + w(2p + \lvert R_3 \rvert)\), with \(p\) the pairs that have a cycle. | `Triangle.lean`, `pair_lemma`. |
| In the degree order the triangles number at most \(w N\). | `Triangles.lean`, `triangles_le`. |
| The width-1 square's construction and its shared DAG of at most \(1 + 70 N + 18 N \lceil \log_2 N \rceil\). | `SquareWidth1.lean`, `cycles_through_alpha`; `SquareDag.lean`, `square_dag_size`. |
| The square's degree-ordered value has size at most \(16 N w\). | `Square.lean`, `squareSize_le`, `squareSize_le_16`. |
| The square stored along one variable reads every span in at most \(2 \lceil \log_2 n \rceil\) pieces. | `Pyramid.lean`, `pyramid_span_log`, `consistent_cut`, `kept_le`. |
| The pentagon's value has size at most \(4 w N + 4 w^2 N\). | `Pentagon.lean`, `pentagonSize_le`. |
| The hexagon's degree order meets \(N^{1.5}\) at width 2, while one product of about \(1.1 N\) suffices. | `HubDegree.lean`, `hub_meets_rate`; `HubProduct.lean`, `productCost_le`. |

## Relation to known work

The degree order is the elimination order of Chiba and Nishizeki's listing algorithms, and the forest
bound is theirs, with arboricity replaced by the chain cover. Worst-case optimal joins reach the
fractional edge cover bound in \(N\). What the width adds is a bound in \(N\) and \(w\) together: linear
in \(N\) at every fixed width, with an explicit polynomial in \(w\).
