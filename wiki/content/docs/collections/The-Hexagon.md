+++
title = "The hexagon"
weight = 3
aliases = ["/docs/the-hexagon-appendix/"]
+++

The hexagon is the cycle of six relations, and it is where the cost of cycles changes character. On
graphs of bounded degeneracy every pattern below six vertices is counted in linear time, and 6-cycles
are not counted in near-linear time unless triangle detection is. The degree order of [Short cycles](../short-cycles/) also fails
here. This chapter shows that bounded width escapes both: the hexagons have a factorized value of size
\(O(w^2 N)\), and they are counted in \(O(w^2 N)\) time, with explicit constants.

## The results

| Result | Bound | Lean |
|---|---|---|
| Theorem V: the per-pair keyed value. | At most \(59 w^2 N + 18 w N\) on each of its two sides. | `TheoremV.lean`, `theoremV`, `theoremV_reverse`; `ValueSetsV.lean`, `keyedRoots_bijOn`. |
| Theorem W: counting the hexagons. | At most \(6 N + 22 w N + 56 w^2 N\) steps, with lookups by hashing. | `CountW2.lean`, `countW2_le`; `CountW2Exact.lean`, `prodCount_eq_counted`; `CountW2Total.lean`, `card_hexagons_eq_w2count`. |
| Corollary W1: the counter's numbers made nodes. | A value of at most \(18 N + 66 w N + 168 w^2 N\), built in \(O(w^2 N)\) time. | `ValueSizeW1.lean`, `corollaryW1`; `ValueSets.lean`, `roots_bijOn`. |

Each value is proved in two parts. One theorem bounds the counts of its nodes and entries. The other
shows, at the level of sets, that the same construction's roots stand for exactly the hexagons, each
once, with every union disjoint. The rest of this chapter explains the ideas behind them.

## The setting

There are six totally ordered domains \(X_0, \dots, X_5\) and relations \(R_i\) between \(X_i\) and
\(X_{i+1}\), indices mod 6. Each relation is covered by \(w\) chains, so each tuple belongs to one
chain. Any cover works, so every bound holds for a minimum cover too. Write \(d(x)\) for a value's
degree.

In a chain \(c\), the **out-run** of a value \(x\) is the set of \(y\) with \((x, y)\) in \(c\), and the
**in-run** of \(y\) is defined the same way. A tuple \((x, y)\) of \(c\) is **fat at** \(x\) when
\(x\)'s out-run in \(c\) has two or more values, and **thin at** \(x\) otherwise. It is fat or thin at
\(y\) by \(y\)'s in-run.

For example, take the chain \(\{(1,1), (1,2), (2,2), (3,3)\}\). The out-run of 1 is \(\{1, 2\}\), so
\((1,1)\) and \((1,2)\) are fat at their first value. The out-run of 2 is \(\{2\}\), so \((2,2)\) is
thin at its first value. The in-run of 2 is \(\{1, 2\}\), so \((1,2)\) and \((2,2)\) are fat at their
second value, while \((3,3)\) is thin at both ends.

Two facts about runs carry many proofs.

- **Lemma B.** In one chain, the out-runs of distinct values are intervals that share at most one
  value, and in-runs likewise. A value strictly inside \(y\)'s in-run has \(y\) as its only
  out-neighbor in that chain.
- **Lemma A**, from [Width and factorized values](../width-and-factorized-values/#the-width-fact):
  within \(P \times Q\) a width-\(w\) relation has at most \(w(|P| + |Q| - 1)\) tuples.

## The fat-thin order

Process the values in non-increasing degree. Processing \(v\) takes the live hexagons through \(v\)
that use a tuple fat at \(v\), as two products: fat forward with any backward, and thin forward with
fat backward. Then it deletes \(v\)'s fat tuples. A tuple is live until deleted.

- Every hexagon that uses a fat tuple is taken exactly once: at the first of its values in the order
  at which it uses one, in exactly one of the two products, with all six of its tuples still live. A
  tuple dies only at a value where it is fat, so before that value none of the hexagon's tuples has
  died.
- The other hexagons have every tuple thin at both ends. They form the all-thin remainder, whose
  3-paths number at most \(w^2 N\).

A processed value keeps at most one live tuple per chain on each side (Lemma C), since processing
deleted its fat tuples. That is what makes late values cheap. Early values are charged to their own
degree.

| Step | Bound | Lean |
|---|---|---|
| Lemma C: a processed value has at most \(w\) live in-tuples and \(w\) live out-tuples. | Exact. | `FatThin.lean`, `lemmaC_out`, `lemmaC_in`. |
| Lemma D: the two-step frontiers. | Sum at most \(5 w N\) each way. | `FatThin.lean`, `lemmaD`, `lemmaD_forward`. |
| Lemma E: the fat forward starts' meeting values and edges. | At most \(4 w^2 N\). | `LemmaE.lean`, `lemmaE`. |
| Lemma F: the mirror, for fat backward starts. | At most \(4 w^2 N\). | `Reverse.lean`, `lemmaF`. |
| Theorem G: thin starts, with \(D\) the largest in-degree of a value starting one. | At most \(5 w^2 N + 2 w D N\). | `TheoremG.lean`, `theoremG`, `theoremG_bound`. |
| Corollary H: the fat-thin value. | \(O(w^2 N + w D N)\), so \(O(w^2 N)\) at degree \(O(w)\). | `CorollaryH.lean`, `corollaryH`, `corollaryH_degree`. |
| Theorem I: the fat-thin value in general. | \(O(w^3 N)\). | `TheoremG.lean`, `theoremI`. |
| Proposition J: the tight family attains it. | Size \((2/11) w^3 N\) as \(w\) grows. | `Tight.lean`, `propositionJ`. |
| Every hexagon using a fat tuple is taken exactly once. | Exact. | `TakenOnce.lean`, `taken_once`, `card_hexagons_eq`. |

The proof of Lemma E shows the style of all of them. Witness each pair \((v, y_2)\), where a path
\(v, y_1, y_2\) starts with a tuple fat at \(v\), by a chain \(c\) holding \(v\)'s fat out-run
\(A(v)\) and a chain \(c'\) whose in-run \(P\) of \(y_2\) meets \(A(v)\). Fix \(y_2\), \(c\) and \(c'\)
and order the values \(v\) whose runs meet \(P\). The least and the greatest pay \(y_2\)'s out-degree:
\(2 w^2\) per \(y_2\). Any other \(v\) has runs below and above it meeting \(P\), by Lemma B, so \(P\)
has two values and the tuples into \(y_2\) are fat at \(y_2\). Being live, \(y_2\) is unprocessed, so
its degree is at most \(d(v)\), and \(v\) is such a middle value for at most one \(y_2\) per chain.

## Where the excess over \(w^2\) lives

The fat-thin value is \(O(w^3 N)\), and the tight family shows that it is no better. Theorem M locates
the excess exactly. Split the backward meeting edges at \(v\) by the value \(x_4\) they enter: behind a
start fat at \(v\); light, receiving at most \(w\); heavy and joined fat at \(x_4\) to a thin start;
heavy behind a start joined to \(v\) thin at both ends; and the rest. Every class but the last is
\(O(w^2 N)\). The last, the **rest class**, is heavy \(x_4\) joined thin at \(x_4\) to a start \(x_5\)
joined fat at \(x_5\).

So the task is to store the rest class compactly, and that takes sharing. The values of this route
differ in how they key what they share:

- The **start-keyed value** (Theorem N) groups the rest entries by meeting value and rest start. It is
  \(O(w^2 N)\) except for the rest entries beyond the first in its distinct contents.
- The **opposite-rest value** (Theorem Q) groups them by forward two-step value and rest start. Its
  parts other than its stored contents are at most \(31 w^2 N + 16 w N\).
- Each grouping alone is refuted: a family exists on which each one's excess grows beyond every
  \(C w^2 N\) ([What fails](../what-fails/), R8 and R9).

## Theorem V: keying each pair

The per-pair keyed value chooses, for each rest pair, the cheaper of the two keyings.

A **rest pair** \((z, x_5)\) is a meeting value \(z\) joined to a rest start \(x_5\) through some
\(x_4\) joined thin at \(x_4\). Let \(H\) be the values holding \(x_5\) as a rest start that reach
\(z\), \(Y\) the two-step values through which they reach it, and \(S\) the joining \(x_4\) whose tuple
from \(z\) is fat at \(x_4\). Key the pair opposite-wise when \(|Y|(1 + |S|) < |H|\), and start-wise
otherwise.

The opposite-wise nodes change as the order deletes tuples, so they are stored as **death-ordered
lists**. A tuple is live at time \(t\) unless an end at which it is fat was processed before \(t\), so
each entry is present over a window of time that the order fixes in advance. In a list ordered by
death, the entries present at time \(t\) are those whose bound is at least \(t\): a suffix. In a stack
ordered by birth they are those born before \(t\): its top. So every version of a node is one node
over at most four list heads, and each entry is stored once.

The bound then comes from charging each pair the smaller side:

- An opposite-wise pair pays at most \(2 \min(|H|, |Y|)\), and a start-wise pair at most
  \(\min(|H|, |Y|) + |Y||S|\).
- Through one chain of \(R_3\) and the thin tuples of one chain of \(R_4\), the pairs reached form a
  chain (Lemma P, composite chains), so \(w^2\) chains cover them. Lemma A weighted by layers bounds
  the sum of \(\min(|H|, |Y|)\) by \(2 w^2 N\).
- A value \(z\) has at most \(2w\) such \(x_4\), each joined thin to at most \(w\) rest starts, so the
  sum of \(|Y||S|\) is at most \(2 w^2 N\).
- So the rest class costs at most \(8 w^2 N\). With the bounded parts of Theorem N and the uses of the
  stored nodes, the value is at most \(59 w^2 N + 18 w N\) on each side, the backward rest starts and
  their mirror.

## Theorem W: counting in \(O(w^2 N)\) time

The same order counts the hexagons. At \(v\), let \(g(y_2)\) count \(v\)'s live paths
\(v, y_1, y_2\) whose first tuple is fat at \(v\), and \(f(z)\) the paths on to each meeting value
\(z\). The fat-forward product is a sum, over \(v\)'s live backward 2-paths
\(x_4 \to x_5 \to v\), of \(f\) over the live in-tuples of \(x_4\) that the 2-path reads.

- Outside the rest class every live in-tuple of \(x_4\) is read, and Lemma F and Theorem L's charges
  bound the reads by \(O(w^2 N)\).
- A rest 2-path reads only the at most \(w\) in-tuples of \(x_4\) that are thin at \(x_4\), at most
  \(w\) times Lemma D's \(5 w N\) backward 2-paths.
- The in-tuples fat at \(x_4\) are summed once for all values. Their paths die at turns the order
  fixes, so at \(v\)'s turn the live ones are a suffix of a list ordered by death, and a pointer that
  only moves forward reads the suffix's length.

So one product costs at most \(2 N + 10 w N + 27 w^2 N\), and the whole count at most
\(6 N + 22 w N + 56 w^2 N\) steps. Measured, the count equals the closed walks on all 36 families run.

## Corollary W1: the counter as a value

Make the counter's numbers nodes: a node \(G(y_2)\) of the first steps into each forward two-step
value, a node \(F(z)\) of the \(G(y_2)\) behind each meeting value, a node \(X(x_4)\) of the \(F(z)\)
behind the in-tuples a backward 2-path reads, and a root of the products. Each entry is one step of
the counter and each node has an entry, so the value is at most three times Theorem W's work:
\(18 N + 66 w N + 168 w^2 N\), built in \(O(w^2 N)\) time, with no keying at all. Each node stands for a
set of partial paths built by disjoint unions and products, so the roots over all values, with the
all-thin remainder, are the hexagons, each once.

## Measured values

Beside the proofs, the checkers measure each value against \(W^2 N\) on structured and random families
([Checkers](../../checking/checkers/)). Theorem V's value is at most \(3.80\, W^2 N\) on every family
run, its largest on bands at \(w = 2\). The counter's work on the tight family is \(0.62\), \(0.42\),
\(0.33\) and \(0.28\, W^2 N\) for \(w = 2\) to \(5\). These are measurements; the bounds above are the
proofs.

## Relation to known work

Bera, Pashanasangi and Seshadhri find the break at six in time on graphs of bounded degeneracy:
every pattern under six vertices is counted in linear time, and 6-cycles are not counted in
near-linear time unless triangle detection is. The same authors later made the barrier exact: on
bounded-degeneracy graphs, homomorphisms of a pattern are counted in near-linear time exactly when
its longest induced cycle has at most five vertices, under standard fine-grained conjectures
(SODA 2021). Bera, Gishboliner, Levanzov, Seshadhri and Shapira characterize the patterns whose
copies are counted in linear time there (J. ACM 2022). Paul-Pena and Seshadhri extend the
dichotomy to an infinite hierarchy of graph classes between bounded degeneracy and bounded
expansion, where the deeper classes allow linear-time counting of patterns with longer induced
cycles. Width is a stronger condition than degeneracy, and it escapes that barrier.

Linear time at fixed width also follows from general theory, with no control of the constant. Read in
its two domains' orders, a width-\(w\) relation's matrix is covered by \(w\) monotone paths, so the six
relations have no mixed minor of order \(24 w\) and bounded twin-width (Bonnet, Kim, Thomassé and
Watrigant, after Guillemot and Marx). Within one relation the anti-diagonal of a biclique is an
antichain, so its smaller side has at most \(w\) values. A biclique of the six relations splits into
at most two such bicliques, so the six relations contain no \(K_{2w+1, 2w+1}\) and have bounded
expansion (Twin-width II: Bonnet, Geniet, Kim, Thomassé and Watrigant). A shorter route reaches bounded
expansion without twin-width. Drawn on six tracks in the domains' orders, with a color for each
chain, the six relations form a track layout with \(w\) edge colors, so they have a queue layout
with at most \(5 w\) queues (Dujmović, Pór and Wood, Lemma 14). Bounded queue number implies
bounded expansion (Nešetřil, Ossona de Mendez and Wood). On classes of bounded expansion the
answers to first-order queries are counted in linear time (Kazana and Segoufin). No result found
makes those constants polynomial in \(w\) for hexagons or longer cycles. The nearest is for
triangles: Kratsch, Nelles and Simon count them in \(O(d^2 n + m)\) time given a contraction sequence
of twin-width \(d\). The bounds here are polynomial: \(w^2\) for the value and for counting time. Full
entries for every work named here are on the [References](../../references/) page.

| Width fact behind that route | Lean |
|---|---|
| The six relations have no mixed minor of order \(24 w\). | `WidthFacts.lean`, `no_mixed_minor_six`. |
| One relation covered by \(w\) chains holds no biclique \(K_{t,t}\) with \(t \ge 2 w\). | `WidthFacts.lean`, `card_biclique_lt`. |
