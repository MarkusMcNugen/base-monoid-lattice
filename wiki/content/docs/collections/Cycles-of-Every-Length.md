+++
title = "Cycles of every length"
weight = 4
+++

The previous chapters priced cycles of three to six relations. This chapter asks the general
question: for a cycle of \(k\) relations of width \(w\) with \(N\) tuples in all, how small can a
factorized value of all its \(k\)-cycles be? The claim, which this chapter follows from statement to
proof, is

$$
\Theta_k\!\left(N\, w^{\lceil (k-2)/2 \rceil}\right).
$$

Three parts of it are proved for every \(k\): the size is linear in \(N\) at each fixed width, the
exponent of \(w\) cannot be lowered, and the upper bound holds on every cycle whose hard spots, called
valleys below, are few or balanced. The full upper bound is proved through \(k = 9\), for \(k = 10\)
outside two classes, and not yet beyond.

## Where the proof stands

| \(k\) | Exponent \(\lceil (k-2)/2 \rceil\) | Upper bound | Lean |
|---|---|---|---|
| 3 | 1 | Proved: at most \(w N\) triangles. | `Triangles.lean`, `triangles_le`. |
| 4 | 1 | Proved: a value of at most \(16 N w\). | `Square.lean`, `squareSize_le_16`. |
| 5 | 2 | Proved: a value of at most \(4 w N + 4 w^2 N\). | `Pentagon.lean`, `pentagonSize_le`. |
| 6 | 2 | Proved: a value of \(O(w^2 N)\). | `TheoremV.lean`, `ValueSizeW1.lean` ([The hexagon](../the-hexagon/)). |
| 7 | 3 | Proved: \(O(w^3 N)\). | `SevenCycles.lean`, `exists_seven_cycles_value`. |
| 8 | 3 | Proved: \(O(w^3 N)\). | `Shape233Value.lean`, `exists_eight_cycles_value`. |
| 9 | 4 | Proved: \(O(w^4 N)\). | `NineCyclesValue.lean`, `exists_nine_cycles_value`. |
| 10 | 4 | Proved outside the classes with valley windows 2, 2, 2, 4 and 2, 2, 2, 2, 2. | `TenCyclesRuns.lean`, `exists_ten_cycles_value_of_long_runs`. |
| 11 and up | \(\lceil (k-2)/2 \rceil\) | Proved for cycles with at most one valley or two balanced ones; open for three or more valleys. | `AloneClasses.lean`, `exists_atMostTwo_cycles_value`. |
| Every \(k \ge 2\) | Lower bound | Proved: a family of width \(2w\) needs \(N w^{\lceil (k-2)/2 \rceil} / (4k)\) nodes in every value. | `DigitBound.lean`, `size_ge`. |
| Every \(k \ge 2\) | Linear in \(N\) | Proved: some \(C(k, w)\) bounds a value by \(C(k, w)(N + 1)\). | `LinearValue.lean`, `exists_linBound`. |

## The setting

The relations form a **chain graph**: values in one total order, each tuple labeled with its relation
and with one of \(w\) chains, every relation and chain together forming a chain in the product order.
A \(k\)-cycle is a tuple of \(k\) values, one per position mod \(k\), with each consecutive pair a tuple
of the graph. A factorized value of the cycles is valid when its expansion is exactly the set of
cycles, each as its set of \(k\) tuples, with every union disjoint
([Width and factorized values](../width-and-factorized-values/#factorized-values)).

## The lower bound: why the exponent cannot be lowered

The lower bound is the most self-contained proof in the library, and it shows where the exponent comes
from.

**The digit family.** A value is a pair: a position \(i\) mod \(k\) and a number. A tuple goes from
position \(i\) to \(i + 1\) and adds to the number one coefficient times a fixed unit of position
\(i\), with about \(2w\) coefficients per position. The shifts by one coefficient form a chain, so the
family has width \(2w\). The units are powers of a base \(4w\), so the number at the end of a run of
positions determines the coefficients inside it, like the digits of a number.

**Many cycles.** Choose \(\lceil k/2 \rceil\) free coefficients below \(w\). The positions of the
first half take them, and the positions of the second half take coefficients fixed by them so that
the shifts sum to zero and the cycle closes. Every start number at least a margin \(R\) from both
ends gives a cycle for every choice, and distinct starts or choices give distinct cycles. So with
\(Q\) numbers per position there are at least \((Q - 2R)\, w^{\lceil k/2 \rceil}\) cycles, against
at most \(2 k w Q\) tuples.

**Cycles are rigid.** Two cycles that agree on their tuples at all but at most \(k/2\) positions are
equal. A position where they differ lies inside a run of differing positions at most \(k/2\) long,
between two positions where they agree, and the digits there are determined by the numbers at the
run's two ends.

**Values must spend a node per cycle.** In any valid value, every cycle passes through a product
subterm that splits it into two factor parts and a context, each of at most \(k/2\) tuples. If a
second cycle split at the same subterm, swapping parts would give, in three swaps that each keep all
but \(k/2\) positions, a chain of cycles from one to the other, so the two would be equal. So each
product subterm serves at most one cycle, and the cycles number at most the subterms. Together:

$$
N \cdot w^{\lceil (k-2)/2 \rceil} \;\le\; 4 k \cdot \mathrm{size}.
$$

## Linear in \(N\) for every \(k\)

The linear bound is an induction on \(k\).

- A tuple is an **entry** when it enters a heavy value, of degree at least \(4w\), thin at its first
  value and fat at its second. An **exit** is the mirror. Marking each position by whether its tuple
  in is an entry and its tuple out an exit splits the cycles into \(4^k\) disjoint classes.
- Each class is cut at its entries. Between cuts, an arc can be counted from its cut with at most
  \(4w\) choices per step, so the arcs between cuts number at most \(k (4w + 1)^k N\).
- With two cuts the cycles are listed directly from their arcs. With three or more, the cycles over the
  cut positions form a shorter cycle family, in a chain graph whose width depends only on \(k\) and
  \(w\), which is valued by induction on \(k\).

This proves linearity in \(N\), but the constant \(C(k, w)\) it produces is far from polynomial in
\(w\). The exponent needs a finer argument.

## Matching the exponent: valleys

The finer argument looks at where cycles are expensive. A **valley** is a value entered by an entry
and left by an exit. Between valleys a cycle runs through **windows**, and within a window its arcs
are cheap to extend in at least one direction. The argument cuts each cycle at its valleys and prices
the pieces.

- With at most one valley, cut at the valley and at its antipode, and split each window at its first
  entry. Arcs are counted at most \(4w\) choices a step either way from the split, and the exponent
  is met for every \(k\).
- With two valleys \(d\) apart whose two mountains are at most \(k - \lfloor k/2 \rfloor\) long, cut at
  both valleys. The exponent is \(\max(d, k - d) - 1\), within the target.
- With the marks taken with no degree condition at all, every class with at most two valleys meets
  the exponent, at most \((8k + 60)\, 4^k (4w)^{\lfloor (k-1)/2 \rfloor} N + 2\) per class.

With three or more valleys the cycles no longer split evenly, and the proofs use **tops**.

- Rank the valley values by degree, then by value. A cycle's **top** is its highest-ranked valley.
  Every cycle has exactly one, so values built for each choice of top sum to a value of the class.
- At the top, the cycle is cut and joined to the opposite cut by a **diagonal**: center paths on
  either side, kept below the top in rank. Each half of the diagonal is **charged** to the top, by
  Lemma A over the window next to the top: the half's pairs through that window are bounded by the
  width times the values at the window's ends, and a middle value ranked below the top pays at most
  the top's own weight. Where a half meets a middle tuple fat at the wrong end, the charge goes to the
  half's far end instead, by Lemma A over the window next to that end.
- What neither end can pay for is a **residue**. The proofs for \(k = 8\) and \(9\) first value every
  class up to its residues, then remove the residues by changing the rank: a value's degree plus its
  center pairs into the windows of the plans that cut its class, a rank whose total is still
  \(O(N)\). Under that **plan rank**, every cut of the class can serve as the top with both halves
  charged there.

## The case-by-case record

- \(k = 7\). Every class has at most three valleys, and the three-valley classes have windows two,
  two and three. Each is valued by peeling from the top.
- \(k = 8\). The four-valley classes, valleys two apart, are valued by the diagonal from the top. The
  three-valley classes are valued outside their corners, the corners up to residues, the classes with
  windows two, two and four through charges along composite chains, and those with windows two, three
  and three by a rank mixing degree and two-tuple paths.
- \(k = 9\). The plan rank values every class with no residue: every corner class over nine positions
  has free windows two, two, two and three long, read from one of its valleys, so each of its four
  cuts in turn is the top.
- \(k = 10\). The plan rank values every class outside the runs of three or more valleys two apart.
  Of the run classes, those with windows two, two and six, or two, two, three and three, are valued
  through two-sided product hubs and a window glued from the run's two windows. The classes with
  windows two, two, two and four, and two, two, two, two and two, are not yet valued.
- \(k \ge 11\). The classes with three or more valleys are not yet valued, beyond the cycles with at
  most one valley or two balanced ones.

## Results and their Lean theorems

| Result | Lean |
|---|---|
| The digit family attains the exponent for every \(k \ge 2\). | `DigitBound.lean`, `size_ge`; `DigitFamily.lean`; `BalancedSplit.lean`, `exists_split`. |
| The \(k\)-cycles have a value linear in \(N\) at each fixed width. | `LinearValue.lean`, `exists_linBound`. |
| Classes with at most one valley meet the exponent. | `NoExitClasses.lean`, `exists_noExit_value`, `exists_noEntry_value`, `exists_oneValley_value`; `OneValleyClasses.lean`, `exists_oneValley_cycles_value`. |
| Two balanced valleys meet the exponent, and two unbalanced ones under a condition on the short peak. | `TwoValleyPeel.lean`, `exists_twoValley_peel_value`. |
| Every class with at most two valleys of the degree-free marks meets the exponent. | `AloneClasses.lean`, `exists_twoValleys_alone_value`, `exists_atMostTwo_cycles_value`. |
| Three valleys peeled from the top, and the tops' values sum. | `TopPeel.lean`; `ThreeValleys.lean`, `exists_topThree_value`. |
| The 7-cycles: at most three valleys, valued by the top peel. | `ValleyCuts.lean`, `exists_three_valleys`; `SevenCycles.lean`, `exists_seven_cycles_value`. |
| The 8-cycles. | `FourValleys.lean`, `exists_fourValley8_value`; `Shape224Value.lean`, `exists_shape224_skel_value`; `Shape233Value.lean`, `exists_shape233_skel_value`, `exists_eight_cycles_value`. |
| The 9-cycles. | `PlanRank.lean`, `exists_planTop_value`; `NineCyclesValue.lean`, `exists_nine_cycles_value`. |
| The 10-cycles outside the run classes. | `TenCyclesPlan.lean`, `exists_free10_value`, `exists_ten_cycles_value_of_runs`. |
| The run classes with windows 2, 2, 6 and 2, 2, 3, 3. | `RunTypeOne.lean`, `exists_typeOne_value`; `RunCompound.lean`, `exists_compTop_value`; `RunShape2233.lean`, `exists_shape2233_class_value`. |
| The 10-cycles given values of the two remaining classes. | `TenCyclesRuns.lean`, `exists_ten_cycles_value_of_long_runs`. |

## Relation to known work

Lower bounds on factorized representations of joins, the d-representations of Olteanu and Závodný,
concern the exponent of \(N\) over worst-case data: Berkholz and Vinall-Smeeth show circuits of size
\(N^{\Theta(\mathrm{tw})}\) for bounded arity. The bounds here fix the width of the relations instead,
and find the size linear in \(N\) with the exponent of \(w\) exactly \(\lceil (k-2)/2 \rceil\), proved
from below for every \(k\) and from above through \(k = 9\). The lower bound uses the rectangle method
of knowledge compilation: the cycles split at one product subterm can exchange their parts, so they
form a rectangle, as the satisfying assignments through one gate of a decomposable circuit do, and a
circuit of size \(s\) gives a balanced cover by at most \(s\) rectangles (Bova, Capelli, Mengel and
Slivovsky, IJCAI 2016, Theorems 1 and 6). Rigidity leaves one cycle in each rectangle, so the value
has a subterm per cycle. On bounded-degeneracy graphs, counting
the homomorphisms of a pattern with an induced cycle of six or more vertices takes more than
near-linear time under standard fine-grained conjectures (Bera, Pashanasangi and Seshadhri, SODA
2021), so counting the homomorphisms of a \(k\)-cycle with \(k \ge 6\) is hard there. At each fixed
width the value here is linear in \(N\) for every \(k\), and the number of cycles is read off it by
adding and multiplying over its nodes. No source found prices a join by
the Dilworth width of its relations. Full entries for every work named here are on the
[References](../../references/) page.
