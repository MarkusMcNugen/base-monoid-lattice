# The base monoid lattice over several bases

This document extends the base monoid lattice of [MONOID_LATTICE.md](MONOID_LATTICE.md)
from one base monoid to several synchronized ones. The Cut law, readings,
the Pyramid and the router are as defined there.

The base need not be one free monoid. Several true monoids can be kept in
step, read together and processed in an equivalent way. Each has its own
lattice, and all of them lie inside one larger lattice.

## Tracks and the combined base

A track is a free monoid over its own alphabet. A letter carried by more
than one track is a shared letter, and shared letters are where the tracks
synchronize; a clock tick carried by every track is the simplest case. The
combined base is the trace monoid over the union of the alphabets: two
letters commute exactly when no track carries both. An input is determined
by its tuple of tracks, so the combined base embeds in the product of the
tracks' free monoids (Lean `ProjectionLemma.lean`: `swap_proj`,
`equiv_iff_proj`; `Containment.lean`: `toProduct_injective`).

A cut of a combined input is a consistent cut: one cut in every track, with
every shared letter on the same side in each. The consistent cuts of an
input form a distributive lattice that embeds in N^k for k tracks (Lean
`ConsistentCuts.lean`: `Consistent.inf`, `Consistent.sup`, `cuts`,
`cuts_distrib`). Cuts are no longer a line.

The results for several tracks:

- Containment. Each track's lattice is the filter above its projection's
  kernel (the correspondence theorem). Every reading of a track, with all
  its rungs, is a reading of the combined base. (Lean `Containment.lean`:
  `containment`, `track_containment`, `ker_le_lift`, `lift_comp`, over the
  combined base as words up to equal projections, `base`,
  `toProduct_injective`.)
- Shared readings. For two tracks, the readings in both filters are
  exactly the readings of the shared letters. The synchronization is what
  the tracks have in common. (Lean `SharedReadings.lean`: `merge`,
  `sup_ker`, `both_filters_iff`, `factors_iff`.)
- Joint readings. These are readings of the combined base that factor
  through no track. They can be finer than the pair of the tracks'
  readings. Take the count of pairs of letters of two tracks in one
  interval of their clock, extended by the open interval at each edge. It
  reads `t a t b t` and `t a b t t` alike on each track, but tells them
  apart jointly. Still, every reading is a function of the pair of the
  tracks' projections. (Lean `JointReadings.lean`: `J_trace`,
  `J_not_track0`, `J_not_track1`, `J_finer`.)
- Synchronized Cut law. `of(u . v) == join(of(u), of(v))` at every
  consistent cut. The consistent cuts are exactly the factorizations of
  the combined input. (Lean `SynchronizedCuts.lean`: `cut_factor`,
  `factor_cut`, `consistent_iff`, `cut_law`.) Some joint readings obey the
  Cut law only at cuts on shared letters, those that every track of the
  reading's face has. Such a reading is extended by the open interval at
  each edge, and then obeys the law at every consistent cut. (Lean
  `EdgeExtension.lean`: `joint_eq`, `joint_fails`, `read_ext`,
  `ext_cut_law`, `ext_consistent`.)
- Global consistency. With three or more tracks, agreement on every pair
  of tracks does not imply one global order: take tracks with the words
  `ab`, `bc` and `ca`. So synchronization is checked globally. (Lean
  `TrackConsistency.lean`: `pairwise_ok`, `no_global`, `pairwise_more`,
  `no_global_more`.)
- Coupled tracks. A track that acts on another combines with it by
  semidirect product, not by pair. A reading of the acted-on track lifts
  only when it respects the action. (Lean `CoupledTracks.lean`:
  `inr_mul_inl`, `lifts_iff`.) The affine transitions above are the
  smallest case.
- Two dimensions. Suppose there is no shared order at all. A value that
  composes in two directions then has two joins, and Eckmann-Hilton forces
  them to coincide and commute. Commutative readings extend freely. An
  order-sensitive reading needs values typed by their boundaries: a
  category, which is a monoid with many objects. (Lean
  `TwoDimensions.lean`: `joins_eq`, `ids_eq`, `join_comm`,
  `comm_two_directions`, `extend_comm`, `no_second_direction`.)

## Geometry of tracks

- Suppose only a clock is shared, and each track has a letter of its own.
  Then the kernels of the projections onto sets of tracks form an exact
  Boolean k-cube. Meet is union of the sets, and join is intersection. The
  vertex of the empty set is the clock's kernel. Two disjoint sets of
  tracks still have the tick count in common, so their kernels join to the
  clock's, not to everything. Each vertex has that subsystem's whole
  lattice, and each face is a subsystem. A new track doubles the cube and
  leaves every measured face valid (Lean `ClockCube.lean`: `K_union`, `K_inter`,
  `K_le_iff`, `K_injective`, `K_of_nonempty`, `vertex_base`,
  `vertex_lattice`, `face_le`, `card_double`, `new_track`).
- With general sharing, the geometry is the hypergraph of shared letters.
  Pairwise agreement implies one global synchronization for every input
  exactly when the hypergraph has no track cycle (Lean `TrackCycles.lean`:
  `no_global_of_cycle`, `global_of_no_cycle`, `agree_global_iff`). A track
  cycle is three or more letters in a cyclic order, with each two
  consecutive ones in a common track. No track may contain more than two of
  them, or two that are not consecutive. An acyclic hypergraph (GYO
  reduction) has no track cycle, so its agreeing tracks always
  synchronize. But it is not the only such hypergraph: the four
  three-letter tracks on four letters are cyclic, yet have no track cycle
  (Lean `GYOCycles.lean`: `acyclic_no_cycle`, `acyclic_global`,
  `k4_not_acyclic`, `k4_no_cycle`, `k4_global`). A letter shared by all
  three tracks of a triangle does not remove the triangle's track cycle.
  So it does not make the hypergraph acyclic, and agreement still does not
  synchronize it (`tri_cycle`, `tri_not_acyclic`, `tri_no_global`).
- A cut has two types: the tracks cut just after the shared letter below
  it, and the tracks cut just before the one above it. It is aligned on S
  when one of them contains S, and then on every subset of S. A joint
  reading over the tracks S obeys the Cut law at every cut aligned on S.
  At every other cut some joint reading over S fails: the count of pairs
  of letters of two of its tracks in one interval. So these are exactly
  the cuts where every joint reading over S obeys the law (Lean
  `CutTypes.lean`: `aligned_iff`, `Aligned.mono`, `cut_law_aligned`,
  `not_aligned_fails`, `read_mul_iff`). Readings and cut types lie on the
  same cube.
- The edges of a face are readings of its vertices: cutting a joint reading
  at any cut needs only the single tracks' readings of the partial
  intervals at that cut (Lean `EdgeExtension.lean`: `ext_left`,
  `ext_right`, `trackContent_prod`, `trackContent_comm`, `joint_map`).

## Storing and routing across tracks

- A k-track Pyramid stores, for each face that has joint readings, a
  spine of joint values over the cuts aligned on that face. It also stores
  each track's own Pyramid for the edge data. A span costs O(log n) joins
  on the spine plus the edge queries. That is at most 2 ceil(log2 n)
  stored spine values, and at each edge the single tracks' readings of the
  partial interval (Lean `TrackPyramid.lean`: `spine_cut`, `spine_route`,
  `span_ext`, `span_cost`).
- Every tiling of a span gives the same value (Lean
  `TilingInvariance.lean`: `value_tiling`, `tilings_agree`). So any stored
  span is a reusable piece, whatever its extent, and planning a query is a
  shortest path through the stored pieces. The one-base Pyramid query is
  the case with only power-of-two pieces.

## Joint readings are automata

In one ordered input, take a pattern of k relations. Each relation is a
track's letter with some shared channels. A joint tuple gives every
channel an interval, so that each relation has an event of its letter in
the cell its channels' intervals cut out. The distinct joint tuples are
the accepting runs of a weighted automaton. Its state is the set of placed
relations:

- a relation is placed only at the first event of its cell, so each joint
  tuple has exactly one run. Whether a cell has already seen its letter is
  a function of the input, the same in every run (Lean
  `AutomatonStates.lean`: `reach_flags`);
- a tick of channel c kills a state in which some but not all of the
  relations with c are placed, because their events would fall in
  different intervals of c.

With every channel used by some relation, the accepting runs from the
empty state are exactly as many as the joint tuples (Lean
`AutomatonRuns.lean`: `runs_eq`, `one_run_per_tuple`).

Consequences:

- Counts and existence are readings. A span's value is its transfer matrix,
  the Cut law is matrix multiplication, and the Pyramid stores the matrices
  (Lean `AutomatonMatrices.lean`: `runs_eq_T`, `T_append`,
  `T_append_ne_zero`, `runs_ne_zero_iff`, `pyramid_matrices`).
  The cost is linear in the input for every pattern, cyclic or not. The
  pattern enters only through at most 2^k states. That bound is attained
  for every pattern, by the input with each relation's letter once (Lean `AutomatonStates.lean`: `card_states_le`, `states_attained`,
  `states_snoc`, `work_le`).
- Over unions and products of event atoms, the same automaton builds the
  factorized joint value. At any cut the value is the disjoint union, over
  the automaton states there, of the left partial matches times the right
  completions. These are the closed blocks and the open edge data of a joint reading
  (Lean `AutomatonFactor.lean`: `fam_cons`, `card_fam_joint`, `fam_cut`,
  `fam_cut_disjoint`).
- Matrices of symbols on tracks that share nothing commute. So the
  automaton is a reading of the trace monoid itself (the step from
  commuting values to a trace reading: Lean `ReadsTrace.lean`,
  `reads_trace`, `reads_combined_base`). The k-track Pyramid can store it
  at every consistent cut (Lean `AutomatonMatrices.lean`: `step_comm`, `M_comm`,
  `T_trace`, `T_cut`).

## Cost of joint readings

A joint question over separately stored relations is a conjunctive query
over the hypergraph of shared channels. Two cases differ in kind.

- One ordered input: linear for every pattern, by the automaton above.
- Orderless relations (identities across a collection, with no order of
  their own): the exponent of N is set by the pattern. Worst-case instances
  reach the fractional edge cover bound, N^(k/2) for a k-cycle.

The width w of a relation is the least number of monotone chains that cover
it in its domains' orders. It is the relation's Dilworth width, computable
by patience sorting. It measures how much order a collection supplies: 1
for the relations of one ordered input, and about 1.3 sqrt(N) for
uniformly random ones. Draw N pairs uniformly on 2 floor(sqrt(N)) values.
Then the width over sqrt(N) tends to 4/3 in probability. On m values with
N/m^2 -> rho in (0, 1), the width over m tends to
2 sqrt(rho)/(1 + sqrt(rho)) (Lean `RandomWidthUniform.lean`:
`tendsto_width_sqrt`, `tendsto_width`). The width is the last-passage
value of the reflected relation's rows (`width_eq_lastL`). Its limit at
density s^2 is 2 s/(1 + s) (`tendsto_prob`). This is Seppalainen's law
for increasing sequences of independent points on the planar lattice
(Ann. Appl. Probab. 7, 1997).

| Result | Status |
|---|---|
| Triangle: the generic join with outer relation R1 costs at most `\|R1\| + w(R1) (2\|R0\| + \|R2\|)` | proved; tight on bands |
| The generic join is order-oblivious | proved; exact on every plan tried |
| Flat k-cycle output tracks N w^(k-2) on bands and uniform data | proved |
| For k >= 4, width does not bound flat k-cycle output | proved |
| Factorized k-cycle values track N w^ceil((k-2)/2) | linear in N at each fixed width; the exponent is attained; the upper bound is proved for k <= 9 (below) |
| Square of width-1 relations: a shared DAG of disjoint unions and products of size O(N log N) | proved and implemented (below) |
| Square of width-w relations: O(w^3 N log N), by the w^4 chain combinations, which partition the cycles | proved; loose in practice |
| Pair lemma: grouping the square's cycles by (alpha, gamma) | proved, by the triangle theorem applied twice |
| Square of width-w relations: a disjoint factorized value of size at most 16 N w, by degree-ordered elimination | proved (below); at most 1.23 N w on 17 instances, with each cycle stored once |
| The same value stored along one variable | proved (below); at most 2.15 N w |

Notes on the rows:

- Triangle. Bands give Theta(N w) output, so the bound is tight. The work
  over N w (work/(N w)) is constant per family, with slope 1.02 over 17
  instances.
- Generic join. It is order-oblivious, so the bound applies with w
  minimized over all domain orders. Each plan's work is the sum, over
  outer tuples, of the smaller intersected degree. This is exact, and
  computable in O(N) before any plan runs.
- Flat output on bands (Lean `BandCycles.lean`). The band's width is
  exactly w (`width_band`). Once w >= k - 1 and m >= 2 k w, its output
  lies between N w^(k-2) / (4 k (2 (k - 1))^(k-1)) and 2^k N w^(k-2) / k
  (`band_tracks`).
- Flat output on uniform data (Lean `UniformCycles.lean`). Each relation
  is a uniformly drawn set of s of the m^2 pairs. The mean output is
  m^k (s/m^2)^k exactly (`mean_eq`). Every draw's width W has
  s <= W (2 m - 1) and W <= m (`card_le_famWidth`, `famWidth_le`). Let
  rho = s/m^2. All but a 4 k / (m^2 rho^k) share of the draws have output
  strictly between half and one and a half times the mean (`card_bad_le`,
  Chebyshev on a second-moment bound). On those draws,
  rho^(k-1) N W^(k-2) / (2 k) < output < 3 * 2^(k-2) N W^(k-2) / (2 k)
  (`good_tracks`).
- Width does not bound flat output, for every k >= 4 (Lean
  `FlatCycles.lean`, `width_not_bound`). Runs inside chains form
  rectangles. Width-1 relations through one hub have m^2 k-cycles over at
  most k m tuples. That is more than C N once m = C k + 1.
- Pair lemma. Grouping the square's cycles by (alpha, gamma) costs at most
  `2p + |R1| + |R0| + w(2p + |R2|) + w(2p + |R3|)`. Here p counts the
  (alpha, gamma) pairs that have a cycle. Grouping by (beta, delta) is
  symmetric.
- The same value stored along one variable. Every span of it, and so
  every consistent cut, is read in at most 2 log2 n pieces. The size is at
  most four times the static value, plus four per value. It is exact at
  every alpha prefix, suffix and consistent cut on 11 instances.

### Factorized k-cycle values

Factorized k-cycle values track N w^ceil((k-2)/2). They are linear in N
for every k >= 2 at each fixed width, proved and machine-checked (Lean
`LinearValue.lean`, `exists_linBound`). Some C(k, w) bounds a factorized
value of the k-cycles of every width-w chain graph by C(k, w) (N + 1).
The proof:

- The cycles split into 4^k disjoint classes, by their entry and exit
  events at values of degree at least 4 w.
- Each class is cut at its entries. The arcs between cuts number at most
  k (4 w + 1)^k N.
- With three or more cuts, the cycles over the cut positions form a
  shorter cycle family. It is in a chain graph whose width depends only
  on k and w, and is valued by induction on k.

The exponent ceil((k-2)/2) of w is attained for every k >= 2, proved and
machine-checked (Lean `DigitBound.lean`, `size_ge`). The family has width
2w. Its values are numbers, and each position adds one of about w
multiples of a digit in base 4w. Every factorized value has at least
N w^ceil((k-2)/2) / (4k) nodes. This is because any k/2 consecutive
positions read independent digits. So two cycles sharing all but k/2
tuples are equal, and no two cycles split at one product subterm
(`BalancedSplit.lean`, `exists_split`).

As an upper bound, the exponent is proved for these k:

- k <= 6.
- k = 7 (Lean `SevenCycles.lean`, `exists_seven_cycles_value`). The
  7-cycles of every width-w chain graph have a value of size at most
  4^7 + 1 plus 4^7 per-class bounds, each O(w^3 N). Over seven positions,
  every class of tuples fat at one end alone has at most three valleys
  (`ValleyCuts.lean`, `exists_three_valleys`). The three-valley classes
  have windows of lengths two, two and three. They are valued by the top
  peel at each valley.
- k = 8 (Lean `Shape233Value.lean`, `exists_eight_cycles_value`). The
  8-cycles of every width-w chain graph have a value of size at most
  4^8 + 1 plus 4^8 per-class bounds, each O(w^3 N). The corner classes are
  valued as described below.
- k = 9 (Lean `NineCyclesValue.lean`, `exists_nine_cycles_value`). The
  9-cycles of every width-w chain graph have a value of size at most
  4^9 + 1 plus 4^9 per-class bounds, each O(w^4 N).

For every k, it is also proved on several kinds of cycles. An entry is a
tuple thin at its first value into a value of degree at least 4 w, fat
there. An exit is its mirror. A valley is a value entered by an entry and
left by an exit.

- Cycles with at most one valley (Lean `NoExitClasses.lean`:
  `exists_noExit_value`, `exists_noEntry_value` and
  `exists_oneValley_value`). `exists_oneValley_value` cuts at the valley
  and its antipode, and splits each window at its first entry. It counts
  its arc sets at most 4 w choices a step, either way from the split.
  `OneValleyClasses.lean` gives `exists_oneValley_class_value` and
  `exists_oneValley_cycles_value` for the event classes of
  `LinearValue.lean`.
- Cycles with two valleys whose two mountains are at most
  k - floor(k/2) long, cut at the two valleys (`exists_twoCut_value`,
  `exists_twoValley_class_value`). The exponent is max(d, k - d) - 1 for
  valleys d apart.
- Two valleys with a longer mountain, when no tuple of the short peak
  before a split is fat at its second value alone, and none after it at
  its first value alone (Lean `TwoValleyPeel.lean`,
  `exists_twoValley_peel_value`). The size is at most
  (8 k + 60) 4^d (4 w)^floor((k-1)/2) N + 2 for a short peak of length d.
  The long window is cut again at depth k - d - 1 - floor((k-1)/2) from
  both ends. Each center pair peels its closing paths at the end with
  fewer pairs. The minima are charged by Lemma A weighted over the short
  window's (16 w)^d classes of chains and run labels. This uses that a
  tuple fat at one end is the first or the last of its chain's run at the
  other (`PeakChains.lean` and `PeelValue.lean`). On the event classes,
  this covers every short peak of exits then entries around one split
  (`exists_twoValley_peel_class_value`).

With no degree condition, mark each position by two facts: whether its
tuple in is fat there and thin at its first value, and whether its tuple
out is fat there and thin at its second. Every entry and exit is such a
tuple. Then every class with at most two valleys of these marks meets the
exponent for every k (Lean `AloneClasses.lean`,
`exists_twoValleys_alone_value` and `exists_atMostTwo_cycles_value`). The
size is at most (8 k + 60) 4^k (4 w)^floor((k-1)/2) N + 2 per class. The
two-valley windows split at their last and first marked tuples. This
works because order between two arcs sharing chains and run labels passes
forward through a tuple thin at its first value, and backward through one
thin at its second (`PeakChains.lean`).

For three valleys, rank the valley values by degree, then by value. Take
the cycles whose top valley has opposite it a middle window with no tuple
fat at its second value alone before its last, or none fat at its first
value alone after its first. They have a value of size
O(k U + U w + (16 w)^a N + (4 w)^(b - 2) (16 w)^c N) (Lean
`TopPeel.lean`, `ThreeValleys.lean`: `exists_topThree_value`,
`exists_topThree1_value`). Here U = 4 (4 w)^M N, a, b, c are the window
lengths from the top, and M + 1 is the longest. The top is expanded at
the lower-ranked neighboring valley, and charged by Lemma A over the
window between them. The three tops' values sum to the class's
(`exists_sum_tops`).

For k = 8:

- The four-valley classes, valleys two apart, have values of size
  O(w^3 N), proved and machine-checked (Lean `DiagValue.lean`,
  `FourValleys.lean`, `exists_fourValley8_value`). The diagonal value
  joins the top valley to the opposite one, through the two-step center
  paths on either side, kept below the top. Each side is charged by
  Lemma A over the window next to the top, and the four tops' values sum.
- So do the three-valley classes outside the corners (Lean
  `DiagAlone.lean`, `ThreeValleys8.lean`: `exists_threeValley8_value`,
  `NonCorner8`). At a corner, a top is flanked by windows two and three
  long, or by two windows two long opposite one four long. It has
  opposite it a middle tuple fat at the end that would make its half too
  long. The diagonal cuts the window opposite each top once more. The
  four-long window is cut at its middle, with the four cut values' tops
  summed.
- So the 8-cycles of every width-w chain graph have a value of size
  O(w^3 N), given O(w^3 N) values for those corner classes (Lean
  `EightCycles.lean`, `exists_eight_cycles_value_of_corners`).
- At a corner, the failing half of the top's diagonal is charged at its
  far end instead, by Lemma A over the window next to that end. This
  covers the corner cycles whose value two into the failing window ranks
  below its far cut. So they need values only for the residues (Lean
  `DiagAloneMixed.lean`, `exists_diagAloneMixed_value`; `Corners8.lean`,
  `exists_eight_cycles_value_of_residues`). Read from a valley p, the
  residues are:
  - with windows two, three and three, the cycles with top p whose value
    at p + 4 ranks below the valley at p + 2, when the tuple at offset 3
    is fat at its first value alone;
  - with windows two, three and three, those with top p + 2 whose value
    at p + 6 ranks below the valley at p, when the tuple at offset 6 is
    fat at its second value alone;
  - with windows two, two and four, the cycles with top p + 2 among the
    even offsets whose value at p + 6 ranks below the one at p + 4 or at
    p, across the failing half.
- The classes with windows two, two and four need no residue (Lean
  `SkeletonCharge.lean`; `Shape224Value.lean`,
  `exists_shape224_skel_value`). Cut them at their four even offsets, and
  rank by their pairs among the center pairs of the cut. Every window
  splits. The windows on either side of each top have covers of at most
  w (16 w) chains. Each half of every top's diagonal is charged at its
  lighter end over them. The tuple at offset 5 is free to be fat at its
  first value alone. So the four tops sum to a value of the class of size
  O(w^3 N). The 8-cycles of every width-w chain graph then have a value
  of size O(w^3 N), given values of the two residues with windows two,
  three and three alone (`exists_eight_cycles_value_of_res233`).
- The classes with windows two, three and three need no residue either
  (Lean `Shape233Value.lean`, `exists_shape233_skel_value`). Rank by a
  value's degree, plus its two-tuple paths out from offset 2 and in from
  offset 6 divided by w. The rank's sum is O(N), because those paths
  number at most 4 w N each. Every valley as top has a diagonal plan with
  both halves charged at the top:
  - over a three-long window, covered by (w w)(16 w) chains, the middle
    pays at most its degree;
  - over the two-long window at p, covered by w w chains, the middle pays
    its two-tuple paths, fewer than w times one plus the top's rank.

  So the 8-cycles of every width-w chain graph have a value of size
  O(w^3 N) (`exists_eight_cycles_value`).

For k = 9:

- The four-valley classes, windows two, two, two and three long, have
  values of size O(w^4 N), given values for the residues at their one
  corner (Lean `FourValleys9.lean`, `exists_fourValley9_res_value`). The
  corner is the top whose half meets the three-long window's middle tuple
  fat at the wrong end. There, the value at the valley after that window
  ranks the wrong way against the one before it.
- The three-valley classes with windows three, three and three have
  values with no residue (Lean `ThreeValleys9.lean`,
  `exists_threeValley9_333_value`). Each top's opposite window has a
  middle tuple that is not fat at both values alone. So cutting that
  window one or two places in charges both halves at the top.
- The three-valley classes with windows two, three and four, in either
  order, have values of size O(w^4 N), given values for the residues at
  their two possible corners (Lean `ThreeValleys9b.lean`,
  `exists_threeValley9_res_value`). One corner is the top at the valley
  before the two-long window, when the middle tuple of the next window is
  fat at its first value alone. The other is the top after it, when the
  tuple two before the wrap is fat at its second value alone.
- A class with windows two, two and five, read from the valley after its
  two two-long windows, has a value given values for its residues (Lean
  `ThreeValleys9c.lean`, `exists_shape225_res_value`). It is cut at its
  valleys and two places into the five-long window. It is charged at the
  far end where a half meets a middle tuple fat at the wrong end.
- So the 9-cycles of every width-w chain graph have a value of size
  O(w^4 N), given O(w^4 N) values for those residues (Lean
  `NineCycles.lean`, `exists_nine_cycles_value_of_residues`).
- They need no residue (Lean `PlanRank.lean`, `exists_planTop_value`,
  `exists_rot4_value`; `NineCyclesValue.lean`,
  `exists_nine_cycles_value`). Rank by a value's degree plus, over every
  window of the plans that cut a class at four offsets, its center pairs
  out and in divided by w to the window's length less one. A cut as top
  then has both halves charged at the top, whenever every window is free
  and at most three long and each half's two windows run at most five
  positions. The middle value pays its pairs into the next window, fewer
  than w to that window's length less one, times one plus the top's rank.
  Every corner class over nine positions has free windows two, two, two
  and three long, read from one of its valleys. So each of its four cuts
  in turn is the top.

For k = 10:

- The four-valley classes with windows two, three, two and three long
  have values of size O(w^4 N), given values for the residues at their
  corners (Lean `FourValleys10.lean`, `exists_fourValley10_2323_res_value`).
  Each top's diagonal to the cut five offsets on has both halves five
  long. The half meeting the middle tuples of a three-long window fat at
  the wrong end is charged at its far end. Read from a valley p, this
  leaves:
  - the cycles with top p whose value at p + 5 ranks below the one at
    p + 2, when the tuple at offset 3 is fat at its first value alone;
  - those with top p + 7 whose value at p + 2 ranks below the one at
    p + 5, when it is fat at its second value alone;
  - the same, read from p + 5.
- So do the three-valley classes with windows two, four and four long, in
  any order (Lean `ThreeValleys10.lean`,
  `exists_threeValley10_244_res_value`). Read from the valley p that
  starts the two-long window:
  - the top at p + 6 is charged at the top;
  - the top at p is charged at its far end when a tuple at offset 3 or 4
    is fat at its first value alone. This leaves the cycles whose value
    at p + 5 ranks below the one at p + 2;
  - the top at p + 2 is charged at its far end when a tuple at offset 7
    or 8 is fat at its second value alone. This leaves the cycles whose
    value at p + 7 ranks below the one at p.
- So do the three-valley classes with windows three, three and four long,
  in any order, given values for what their tops leave (Lean
  `ThreeValleys10b.lean`, `exists_threeValley10_334_res_value`). Read
  from the valley p after the four-long window:
  - the top at p leaves nothing unless the tuple at offset 4 is fat at
    its first value alone. Then it leaves all its cycles when the one at
    offset 1 is fat at its second value alone, and otherwise those whose
    value at p + 5 ranks below the one at p + 3;
  - the top at p + 6 mirrors it, through the same two tuples;
  - the top at p + 3 leaves cycles through a half whose tuple at offset 7
    or 8 is fat at the wrong end. It leaves all of them when the tuple at
    offset 4 or 1 also blocks that half's far end.
- So do the three-valley classes with windows two, three and five long,
  in either cyclic order, given values for what their tops leave (Lean
  `ThreeValleys10c.lean`, `exists_threeValley10_235_res_value`;
  `ThreeValleys10d.lean`, `exists_threeValley10_253_res_value`). Read
  from the valley p that starts the two-long window. Cut once more inside
  the five-long window, at p + 7 or at p + 5. The four cuts then lie two,
  three, two and three apart, and every top's halves are five long. Two
  tops leave only far-end residues. The other two have no plan exactly
  when the tuple at offset 3 is fat at its second value alone and the one
  at offset 6 at its first. For the mirror, the tuples are at offsets 5
  and 8.
- Some classes have a run of three valleys two apart, with windows two,
  two and six long, or two, two, three and three long. They have values,
  given values of their cycles whose top among the cuts p, p + 2, p + 4
  and p + 7 is at an end of the run (Lean `RunValleys10.lean`,
  `exists_threeValley10_226_value`, `exists_fourValley10_2233_value`).
  Those tops have no balanced diagonal: the half from either end to the
  offset five on has two valley exits. The top at p + 7 is charged at the
  top, and the top at the run's middle leaves only far-end residues.
- So the 10-cycles of every width-w chain graph have a value of size
  O(w^4 N), given O(w^4 N) values for three things (Lean
  `TenCyclesValue.lean`, `exists_ten_cycles_value_of_cores`). The first is
  what those tops leave. The second is the cycles whose top is at an end
  of a run of three valleys. The third is the classes whose valleys lie
  two, two, two and four apart, or five two apart, where no top has a
  balanced diagonal.
- Ranked by the plan rank, no residue is needed outside the runs. Every
  class with windows two, three, two and three long, two, three and five,
  or two, five and three has free windows two, three, two and three long,
  read from one of its valleys. So each of its four cuts in turn is the
  top, with both halves five long (Lean `TenCyclesPlan.lean`,
  `exists_free10_value`). Every class with windows two, four and four, or
  three, three and four long, has each valley's offset five on strictly
  inside the window after its own. So, ranked over the three plans cut at
  its valleys and those offsets, every valley as top has both halves five
  long, with its windows at most four long (Lean `PlanRank.lean`,
  `exists_planTop_valueL`, `exists_tops3_value`; `TenCyclesPlan.lean`,
  `exists_shape244_plan_value`, `exists_shape334_plan_value`).
- So the 10-cycles of every width-w chain graph have a value of size
  O(w^4 N), given O(w^4 N) values of the classes with a run of three or
  more valleys two apart (Lean `TenCyclesPlan.lean`,
  `exists_ten_cycles_value_of_runs`). Their windows are two, two and six;
  two, two, three and three; two, two, two and four; or two, two, two,
  two and two long.
- The classes with windows two, two and six, or two, two, three and three
  long, have values of size O(w^4 N), proved and machine-checked (Lean
  `RunTypeOne.lean`, `exists_typeOne_value`; `RunCompound.lean`,
  `exists_compTop_value`; `RunShape2233.lean`,
  `exists_shape2233_class_value`). Read from the valley a that starts the
  run, and let b, s and m be the valleys two, four and seven on.
  - Take a cycle whose arc set from a to b is left-fat, and from b to s
    right-fat. Then b is a two-sided product hub, and there are at most
    two per class of chains and run labels on either side. The cycle is
    valued with no rank, by a diagonal from b through s and m, and back
    through m and a.
  - Every other cycle joins its pair (a, s) through b in one chain per
    pair of classes. It is valued by its top among a, s and m, under a
    rank summing to O(N). The top at m is charged by the plan-top charge.
    The tops at s and a use a plan whose window through b is glued from
    the run's two windows. The plan sums, over the middles b, the product
    of the two run fibers, which every glued value shares. The middles
    number at most one per class per arc set on their thin side. The half
    across the glued window is charged by Lemma A over the thin
    compositions.
- So the 10-cycles of every width-w chain graph have a value of size
  O(w^4 N), given O(w^4 N) values of the classes with windows two, two,
  two and four, or two, two, two, two and two long (Lean
  `TenCyclesRuns.lean`, `exists_ten_cycles_value_of_long_runs`). Those
  classes remain open.

For k >= 11, the classes with three or more valleys of these marks remain
open. The exception is the cycles whose entries and exits form at most
one valley, or two balanced ones.

The upper bound is proved for k = 3, 4 and 5 by the degree order (below).
For k = 6 it is O(w^2 N):

- The per-pair keyed value is at most 59 w^2 N + 18 w N on each side
  (Theorem V, proved and machine-checked).
- The same order counts the 6-cycles in O(w^2 N) time (Theorem W, proved
  and machine-checked).
- Fat-thin alone is O(w^3 N), a rate the tight family attains.
- Beside them, the two-phase value is 3 N on the tight family, and 1.67
  to 1.83 w^2 N on random chains. It is at most 3.44 W^2 N in searches at
  w = 2 to 7, where fat-thin is cheaper. The joint value is 2.5 N on the
  tight family, and level on random chains.
- Fat-thin is O(w^2 N) at degree O(w), and the split value's fat-thin
  pass is O(w^2 N) (both proved). But its split-off products are not
  O(w^2 N) in either order (R6, R7).
- Fat-thin's excess over w^2 lies in one class of heavy predecessors
  (Theorem M). The wedge phase's excess lies in two sums (Proposition O).
- The start-keyed value leaves only the R entries beyond the first in its
  distinct U contents (Theorem N).
- The cheapest value per instance is at most 3.38 W^2 N on every family
  run.
- The degree order alone is O(w^1.5 N^1.5), and meets N^1.5 at width 2
  (Lean `HubDegree.lean`). Fixed nestings grow as N^1.4. One hash-consed
  DAG is linear on every instance tried.

The width-1 construction. After a semijoin pass that drops values no
neighboring relation uses, root the square at alpha. The cycles through one
alpha are paths beta-gamma-delta whose ends lie in alpha's partner
intervals. The gammas whose beta and delta lists both lie inside those
intervals form one contiguous run, covered by O(log N) nodes of a Pyramid of
unions over the blocks `R2^-1[gamma] x {gamma} x R3[gamma]`. At most four
gammas straddle an interval end, and each is cut to contiguous sub-lists
through small per-gamma Pyramids. The factorized value is the Pyramid,
shared across every root.

The width-w construction. Treat each value of each variable as a vertex and
the tuples of the four relations as edges, and take the values in
non-increasing degree. A value v takes every cycle still through it, keyed
by the value u opposite v on the cycle. The cycles keyed by (v, u) are the
product of v's live neighbors on its two paths of length two to u. Then v
is deleted. Deletion restricts every later key to a box of live values. So
each key has a product, and each cycle lands under exactly one key, that
of its first value.

The bound. At v the work, over each live neighbor x, is at most the degree
of x, and x comes later, so it is at most min(deg x, deg v). The value
costs at most twice the work. Summed over edges, min(deg x, deg v) is at
most 2 a N for a graph of arboricity a (the bound by which Chiba and
Nishizeki list 4-cycles). A chain is a forest: in a cycle of a chain's
pairs, both ends of the earliest pair have later pairs, which forces the
next pair of the chain to equal it. So a width-w relation is at most w
forests, the four relations at most 4w, and the value has size at most
16 N w.

Stored along alpha. Each cycle has one alpha, so the value keyed along
alpha is a reading of alpha's order. A span of alpha contains the cycles
whose alpha lies in it, and the Cut law is disjoint union. An
(alpha, gamma) key is under its alpha. A (beta, delta) key stores its
gammas as one shared node, referenced once under each of its alphas. A
Pyramid of unions over the alpha leaves reads any span in at most
2 log2 n pieces. The size is at most four times the static value plus
four per alpha. At a consistent cut no tuple crosses. So a cycle whose
alpha is below has its beta, gamma and delta below too: the cycles below
are those of the alpha prefix, and the same Pyramid reads every
consistent cut. Crossing chains leave few such
cuts: ordered runs have 3,611 among 8,909 alpha prefixes, and bands and the
other instances only the two ends.

Longer cycles. A width-w relation restricted to any P x Q has at most
w (|P| + |Q|) tuples, since each chain climbs at most |P| + |Q| - 1 steps
there. So it contains no complete bipartite block with w + 1 values on
each side. With the degree order this settles k = 3, 4 and 5. A triangle
through v closes by an edge between v's live forward and backward
neighbors, so the triangles number at most w N. A pentagon through v
closes by an edge of the opposite relation between v's two-step
frontiers. Keyed by that edge, with the two-step sides as shared nodes,
the value has size at most (1 + 4w) 2 a N, which is O(N w^2).

The hexagon, proved (full proofs in the appendix):

- The degree order is O(w^1.5 N^1.5). Split v at degree T: the meeting
  values number at most 2 a N T below T, and 4 N^2 / T above. A width-2
  hub instance meets that rate. There, d alphas share one middle, and
  private hexagons lift them above it. So in every order non-increasing in
  degree, each of them lists the d^2 middle values. That is d^3 meeting
  values against N = 8 d^2 + 4 d, and N^3 <= 1728 times their square
  (Lean `HubDegree.lean`, `hub_meets_rate`; measured slope 1.46). The
  instance's best value, one product, is about 1.1 N (Lean
  `HubProduct.lean`). Its hexagons are exactly the d alphas times the d^2
  middle paths, plus the d^2 private ones. So one product with the private
  hexagons listed costs 9 d^2 + d + 4, at most 1.125 N + 4. Every tuple
  lies on a hexagon, so a value that contains them all contains all N
  tuples.
- At width 1 the degree order is linear. Runs are intervals that share at
  most an endpoint. Take the alphas whose forward run has two or more
  values. A value x2 reached by at most two of them is charged to its own
  out-degree. When three or more reach it, all but the first and last lie
  inside x2's preimage run, each alpha inside at most two. And x2 comes
  later, so its out-degree is at most the alpha's. The three-step
  frontiers sum to at most 6N per side.
- The w^6 choices of one chain per relation are width-1 instances that
  partition the hexagons, so the value over these colorings is O(w^5 N).
- With fat and thin tuples, one order does better. A tuple is fat at an
  endpoint whose run in the tuple's chain has two or more values. Each
  value takes the hexagons through its fat tuples as two products, and
  deletes them. So a processed value has at most one tuple per chain left
  on each side. The chain-by-chain charge bounds the meeting values by
  O(w^2 N), and the value by O(w^3 N). The all-thin remainder has at most
  w^2 N 3-paths. The same order counts 6-cycles in O(w^3 N log N) time,
  reading each meeting value's runs as range sums in one Fenwick tree per
  chain. By joining at x4 instead, it counts them in O(w^2 N) time
  (Theorem W).
- Take the backward meeting edges at v that start with one of v's fat
  backward tuples. They sum to at most 4 w^2 N. The chain-by-chain charge,
  run backward from v, charges each backward two-step value's in-degree to
  its first and last sharers in each chain pair. It charges each middle
  sharer, whose run lies inside the value's out-run, its own degree. Only
  thin backward tuples, at most w per value, can have more. The fat-thin
  order's O(w^3 N) is its true rate. On the tight family below, its size
  is 2 w^8 (w + 7) plus lower terms, against N = 11 w^6 plus lower terms.
- The thin-start backward meeting edges at v are R3 tuples. They run
  between the meeting values that thin backward starts reach and v's
  backward two-step frontier. So by the width fact they number at most w
  times the sum of the two sets. The frontiers sum to O(w N). So the
  backward meeting edges are at most w times the thin-start meeting
  values, plus O(w^2 N). The w^2 law for fat-thin follows wherever those
  meeting values are O(w N).
- The opposite-pair value takes v's hexagons in three parts:
  - fat forward with fat backward;
  - fat forward with each thin backward start x5, joined at v's forward
    two-step values through one hash-consed node per live path set from a
    two-step value to x5;
  - the mirror for thin forward starts.

  All of it but the shared nodes is O(w^2 N): the fat-fat products by the
  two meeting-edge bounds, the joins at most w per two-step frontier
  value, and the all-thin remainder.
- The joint value uses the fat-thin order's two products, and hash-conses
  both halves of each by content. G(y2) lists the z after a forward
  two-step value. U(z) lists the x4 after z on the backward starts'
  two-step frontier. P(x4) lists the backward starts x4 reaches. The
  mirror covers thin forward starts. Its joins and P nodes are O(w N). Its
  G nodes are bounded by the forward and fat-start backward meeting edges.
  Each U node contains one value's backward meeting edges at one meeting
  value. So the U nodes cost O(w^2 N), plus the thin-start edges of their
  distinct contents.
- A heavy thin-start predecessor at v is unprocessed, so it receives at
  most d(v) of v's meeting values. These predecessors number at most the
  summed in-degrees of v's thin backward starts. So the thin-start
  backward meeting edges are at most O(w^2 N) + 2 w D N, where D is the
  largest in-degree of a thin backward start. The mirror is true for thin
  forward starts. The fat-thin order is therefore O(w^2 N + w D N), where
  D is the largest degree of a thin start. It is O(w^2 N) on every
  instance of degree O(w), bands and random chains among them. The tight
  family's closing value, of degree w^3, is where the second term
  matters.
- Only one kind of heavy predecessor needs that second term. One joined
  fat at its own end is the first or last of its start's in-run, at most
  2w per start. One behind a start joined thin at both ends charges each
  of its in-tuples at most w^2 times. Both are O(w^2 N). The rest, joined
  thin at its own end to a start joined fat at its own end, is the tight
  family's shape. D need only range over such starts (Theorem M).
  Measured by class (`multi_base_hexagon_probe.py classes`), it is the
  only part that grows: 0.12 to 0.60 W^2 N on the tight family for w = 2
  to 5. Every other class on every family is at most 0.25 W^2 N. A
  hill-climb over staircase unions with short runs, aimed at the rest
  (`multi_base_hexagon_probe.py rsearch`), reaches at most 0.006 W^2 N for
  w = 2 to 5. That falls when the best instance is regrown at 2m and 4m.
- The first two steps of the wedge phase's walks cost O(w^2 N). A high
  wedge (x, a, b) walks from x along chain b to u. It walks on along any
  chain c whose wedge at u is not done, so u's run in c is at most the
  wedge's local degree. Of the walkers in u's run in b, the first and last
  pay u's out-degree once per chain a, 2 w^2 N in all. Every other walker
  has u as its only value in b. So its local degree is its run in a plus
  one, and it pays at most w times that run for each of its chains b,
  w^2 N in all.
- The split value first lets each value u of in-degree at least 4W take
  the hexagons through its out-tuples that are thin at their far end, as
  one product at u. The mirror does the same for out-degree. The fat-thin
  order then runs on the rest with the original runs. Every thin start
  that order meets has degree below 4W. So by the bound above its pass is
  O(w^2 N), and only the split-off products are unbounded.
- A wedge is a value with one incoming and one outgoing chain. Its local
  degree is its run lengths in those two. The wedge order is every
  coloring's degree order at once, so its value is at most the colorings'
  sum, O(w^5 N). The two-phase value is O(w^5 N). It uses the wedge order
  above local degree 4w and the fat-thin order below, splitting by chain
  pair only at values with a high wedge.

Refuted: every fixed keying, each superlinear on a width-2 instance whose
best value is linear. The keyings are by the opposite value, by the
content of the middle, or the cheaper of the two at each value (Lean
`NestedKeying.lean`). The hub fan is the hexagon hub's shared middle with
one fan per alpha. On it, every order non-increasing in degree makes each
keying cost at least d^3 against N = 7 d^2 + 5 d, so N^3 <= 1728 times
its square. Theorem V's value of the same graph is at most 272 N.
Measured, the keyings grow as N^1.5 on the hub and N^1.4 on the combined
instance.

Also refuted: the lemma that the meeting values are O(w N). A hub grid at
width w + 1 breaks it, with 0.06 to 0.08 w^2 N meeting values (Lean
`Grid.lean`: between W^2 N / 18 and W^2 N / 10). Its best value is
linear, one product per hub (Lean `GridProduct.lean`). Its hexagons are
exactly one product per hub, of the hub's 4 w^2 alpha sides with its
2 w^2 block values, beside each alpha's private ones. So stored, the value
costs at most 9 N / 4, and every tuple lies on a hexagon.

The fat-thin order does not reach w^2. Its backward meeting edges exceed
w^2 N only through heavy predecessors. These are values of v's backward
two-step frontier that receive more than w of v's meeting values, and so
have not been processed. A value can have many: on the hub instance one
has d. Weighting each by its value's degree overcounts, even at width 1.
There, a spike family's weighted sum grows as N^1.5 (4.0 to 31.9 N for
d = 16 to 128). The meeting values those predecessors receive stay at
0.125 N. Counted by what they receive, they still exceed w^2 N. On the
tight family, M = w^3 alphas share w^2 forward hubs. Each hub feeds a
block of L = 2 w^3 values, which feeds the w backward hubs of its block.
Every backward hub closes through one value back to every alpha. Each
alpha lists w^2 L meeting values, with w backward meeting edges apiece,
all from its one thin backward tuple. Those edges grow from 0.12 to
0.60 W^2 N for w = 2 to 5, at measured width W = w + 1 (slope 3.05 in w
up to w = 6). The fat-thin size stays at 0.25 to 0.28 W^3 N. It is the
equality case of the thin-start bound: its thin-start meeting values grow
from 0.18 to 0.72 W N for w = 2 to 5, with exactly w backward meeting
edges each.

Measured, with every hexagon count checked against closed walks: the
two-phase value is within 16 percent of the better of the wedge and
fat-thin orders on every case. It is 3.0 N on the hub grid, where
fat-thin reaches 55 N at w = 8. It is 22.4 N on bands at w = 4, where the
wedge order reaches 276 N. It grows as w^0.77 on bands and as w^2 on
random chains (size/(w^2 N) between 1.67 and 1.83 for w = 3 to 8). So w^2
is attained, not only a target (Lean `ShiftLattice.lean`,
`fatPass_attains_sq`). On R16's shift lattice, its fat pass alone, at its
own threshold 4 W, pays for at least W^2 N / 32 meeting values at every
w >= 2. Every adversarial family stays linear when grown. Searches over
random staircase unions, and over bands laid onto hub grids, scored on
growth across sizes, find no growth. Their best rises are the onset of
cycles, or a transient that stops (20.6 N at N = 117,480, slope 1.01). On
the tight family the two-phase value is 2.7 to 3.0 N for w = 2 to 6,
since every hub there has a high wedge. The shared DAG is 1.0 W^2 N.
Grown at fixed width, the hub, grid, fan and tight families leave both
heavy sums linear in N (slopes 0.98 to 1.08). Hill-climbs over random
staircase unions at w = 2 and 3 are scored on the degree-weighted sum's
growth across three sizes. They find only rises that fall back at the
next doubling.

Short runs. The short family is the tight family with every degree at
most 2w per side. So every wedge is low, and the two-phase value takes
all its hexagons in the fat-thin phase. The value falls from 0.61 to
0.44 W^2 N for w = 2 to 6, its thin-start edges flat at 0.06 to
0.07 W^2 N. Hill-climbs over random staircase unions on the two-phase
size reach 2.0, 2.85, 2.76 and 2.69 W^2 N for w = 2 to 5 at m = 128, flat
in w. Each falls when regrown to 4m (0.87, 1.22, 1.38, 1.74). A second
climb at m = 200 (`multi_base_hexagon_probe.py wtrend`) reaches 1.88,
1.93, 2.81, 2.94, 3.44 and 2.69 W^2 N for w = 2 to 7, and 0.86 to 2.57 at
2m. On every one of those instances fat-thin is the cheapest value, at
most 1.57 W^2 N and 1.17 at w = 7, with the joint value next. On every
family but the tight one, the thin-start meeting values stay at or below
0.25 W N, with at most 2.7 backward meeting edges each.

Opposite pairs. The opposite-pair value is 3.55 to 3.82 N on the tight
family for w = 2 to 5, where fat-thin grows to 1.51 W^2 N. It is 5.4 and
7.8 N on the short family, against 9.2 and 17.3 N. It equals fat-thin
where no backward start is thin (grid, fan). It costs more where its
nodes are not shared: 4.1 down to 1.3 W^2 N on bands for w = 2 to 6,
against 3.4 down to 0.85. On random chains its shared nodes rise from
0.06 to 1.12 W^2 N for w = 2 to 6, while fat-thin levels at 1.8 to
2.0 W^2 N. This is because v's forward meeting edges are listed once for
each thin start that reaches them, and again in the fat-fat product.
Taking all thin starts in one product removes the first listing and
leaves the growth. Using the fat-thin order's single product, as the
joint value does, removes both.

Both sides. The joint value is 2.46 to 2.54 N on the tight family for
w = 2 to 5, below the two-phase value's 2.7 to 3.0 N there. It is 3.2 and
3.5 N on the short family against 9.2 and 17.3 N, and 2.5 N on the
spike. On random chains it levels at 2.07 to 2.23 W^2 N for w = 4 to 6,
against fat-thin's 1.83 to 1.90. On bands it costs 1.12 to 1.39 times
fat-thin, the price of hash-consed entries where nothing is shared. The
two-phase value stays cheaper on the hub grids. The values coexist. Route
each instance to the cheapest of fat-thin, two-phase, opposite-pair and
joint. Then the value is at most 3.38 W^2 N on every family run (bands at
w = 2), and falls or levels with w. Fat-thin is chosen on bands and
random chains, the joint value on the tight, short and spike families,
and the two-phase value on the hub grids. Add the two-phase value at
wedge threshold 16W as a further option. The routed value is unchanged
on every family: that option wins only on the fan at w = 4, by
0.001 W^2 N, and its gain is on random small instances (O1). A
hill-climb on the cheapest value itself, over staircase unions with hubs
(`multi_base_hexagon_probe.py csearch`, m = 200), reaches 1.31, 2.03,
1.61, 1.60 and 1.37 W^2 N for w = 2 to 6. It is fat-thin each time, and
0.67 to 1.16 W^2 N when regrown at 2m: no rise with w. At m = 400 the
same climb reaches 0.80, 1.50, 1.39 and 1.20 W^2 N for w = 2 to 5,
fat-thin each time, and 0.45 to 1.03 at 2m. A longer one at m = 300 (60
rounds) reaches 1.19, 1.88, 1.95, 1.78 and 1.46 W^2 N for w = 2 to 6,
fat-thin each time, and 0.75 to 1.35 at 2m. A scan of 49 tight and short
instances covers the tight family's alphas, block length and private
hexagons, and the short family's groups (`multi_base_hexagon_probe.py
tscan`). On it, the cheapest of the five values below stays within
0.224 W^2 N.

Start-keyed. The start-keyed value is the joint value with Theorem M's
rest class shared by its start (`multi_base_hexagon_startkey.py`). The
predecessors joined thin at x4 of each rest start x5 go into a node
R(z, x5) per meeting value z, hash-consed by content. So every value with
x5 as a rest start shares it. U(z) has one entry per rest start it
reaches, beside the value's other entries. It is O(w^2 N) plus the R
entries beyond the first in its distinct U contents (Theorem N). The
closers family is built for those extra entries. It is the tight family
with w closers, each fed by every backward hub and feeding every alpha.
There, every meeting value reaches its alpha through all w rest starts.
Counted per value and meeting value, the extra entries grow from 0.049 to
0.466 W^2 N for w = 2 to 5. But the alphas share their U contents, and
the value pays 0.010. Staggered closers (`multi_base_hexagon_startkey.py
stagger`) put K closers in each chain. Their hub and alpha windows are
shifted by 1/w of their width from chain to chain, so that nearby alphas
see different closers. From one closer per chain to windows of w, the
extra entries in distinct U contents are 0.012 to 0.029 W^2 N for w = 3
to 5. The largest is at windows of w, where nothing is shared, rising
slowly (0.023, 0.027, 0.029). There the two-phase value is the cheapest,
at 0.068 to 0.171 W^2 N. Fat-thin grows as w^3 at one closer per chain
(1.02, 1.25, 1.48). The R nodes stay within 0.19 W^2 N on every family,
their 2-paths within 0.14 W N. The value is 0.98 to 1.51 times the joint
value's. The extra node per rest start costs more than it saves, where
content sharing already covers the family.

Opposite-rest. Subset closers (`multi_base_hexagon_startkey.py subsets`)
let closer j feed alpha v only when bit j of (v mod (2^w - 1)) + 1 is
set. With at least 2^w - 1 alphas, their rest-start sets then run through
every nonempty subset and share no U content. So the start-keyed extra
entries are exactly |Z| (w 2^(w-1) - 2^w + 1). That is 0.0066 to
0.045 W^2 N for w = 2 to 5, and (w/11) W^2 N with half-size subsets
(R8). The opposite-rest value keys the rest starts per forward two-step
value instead. G(y2) has one entry per rest start, pointing at a node
B(y2, x5) of the pairs (z, R(z, x5)), hash-consed by content. It is O(w^2 N) plus its distinct
B contents (Theorem Q). It is below the start-keyed value on every
structured family with a rest class, and the cheapest value of all on
staggered closers at w = 4 and K = 4. On random instances its B nodes
leave it slightly above. Both values are in the route.

The wedge phase. On bands, and on random chains from w = 4, the two-phase
value has almost no high wedge. So its w^2 there is the fat-thin phase.
Among the families built before R10, the wedge phase dominates only on
hub families. There it falls with w (tight 0.34 to 0.11, grid 0.32 to
0.06, fan 0.44 to 0.18 W^2 N), and stays within 0.67 W^2 N at W of 2 or
more. It grows on the walker families of R10 and R11, whose walkers share
one y1. One high wedge can cost far more than W times its local degree:
42.8 W L on the hub instance, where its product lists the whole hub. So a
bound for the phase has to amortize across wedges. It does in every case
run. The high wedges pay for each tuple 1.1 to 2.1 times on average, and
at most 17 times (tight family, w = 4). Only random chains at w = 2 and 3
have tuples paid more than W^2 times (787 and 9 of them). The third steps
alone, the tuples into meeting values, are paid for 0.18 to 0.73 times
per tuple of N, at most 16 times on one tuple. Their bound
(Proposition O) needs the high wedges' useful two-step states and
meeting states to be O(w N). Sum them over the high wedges
(`multi_base_hexagon_probe.py wmeet`). On every family built before R10,
the useful two-step states stay within 0.26 W N, and the products, which
bound the meeting states, within 0.25 W N. The largest is at width 1
(spike). Per tuple they do not grow with w:

- 0.28 N useful states and 0.16 to 0.13 N meeting values on the tight
  family for w = 2 to 5;
- 0.23 to 0.24 N and 0.18 to 0.20 N on the grid for w = 2 to 6;
- both falling on the walker family.

Closed (R10), the walker family's useful states grow as w W N / 4, while
its third steps stay near W^2 N / 4. Fanned (R11), its third steps grow
too, toward (w + 1/w) W^2 N / 2. All two-step states grow there, 0.75 to
1.61 W N for w = 2 to 5, with the two-phase value at 1.35 to
0.85 W^2 N. The third steps stay within 0.50 W^2 N on every family.
Hill-climbs aimed at the two sums, over small staircase unions with hubs
(`usearch`, m = 200), push them up and rising with w. Useful states
reach 0.17, 0.37, 0.44 and 0.59 W N, and products 0.12, 0.33, 0.50 and
0.91 W N, for w = 2 to 5. The third steps reach 0.19 to 0.52 W^2 N, and
the two-phase value 1.55 to 3.26 W^2 N. Each falls when regrown, to 0.28
and 0.23 W N at w = 5 and 4m. Whether the sums are O(w N) on small
instances is open.

Split. Splitting in increasing degree, the split value is 2.9 to 3.0 N on
the tight family for w = 3 to 5, level with the two-phase value there. It
follows the two-phase value on the hub grids (grid 0.14 and 0.07, fan
0.12, hub 0.66 W^2 N). It follows fat-thin on bands and random chains,
where little splits off. Splitting in decreasing degree lets values
lifted by private hexagons split first, and take the costly products
themselves. Then the tight family goes back to fat-thin's 1.08 to
1.51 W^2 N. At w = 2 the tight family's hubs fall below 4W and nothing
useful splits, so it stays at fat-thin's 0.84 W^2 N. Where anything
splits off, the split-off products stay within 0.88 W^2 N for W of 2 or
more on these families, but not in general. On a fan-in hub, K values
lifted to the threshold by private in-neighbors share one in-neighbor of
in-degree D. In increasing order each lists those D values. The split
value grows from 6.5 to 36 N for K = D = 32 to 256, while fat-thin and
the two-phase value stay at 2.1 N, and decreasing order at 2.2 N. So
neither order alone is safe: increasing is quadratic on the fan-in hub,
and decreasing returns the tight family to fat-thin's w^3.

The near-end rule splits, in increasing degree, only tuples that are
also fat at their near end. It handles both cases. The fan-in hub stays
at fat-thin's 0.52 W^2 N, since its lifted values have runs of one and do
not split. The tight family is 0.19 to 0.08 W^2 N for w = 3 to 5. Every
other family matches the split value or fat-thin, within 3.38 W^2 N. A
further family is built for the case the rule leaves. In it, each alpha
has its own closer, joined by a tuple thin at both ends, and fed by a
window of w^2 backward hubs. Each hub is shared by about w closers, as
R4's width allows. This family stays small. The safe split value falls
from 0.18 to 0.024 W^2 N for w = 5 to 7, fat-thin from 0.18 to 0.13, and
the two-phase value from 0.054 to 0.029 (`multi_base_hexagon_split.py
thinthin`). The near-end rule fails once the lifted values have fat runs
of their own. Give each fan-in value two targets in one run. In
increasing order each splits before the hub and lists its in-neighbors:
1.5 to 8.1 W^2 N for K = 32 to 256, quadratic in N. Decreasing order
stays at 0.53, and fat-thin and the two-phase value at 0.50. Cut the
tight family's private hexagons to 4 (w + 1) per alpha. This leaves the
alphas below x5 = 0 in in-degree, but above the threshold. Increasing
order splits them first: 1.8 to 5.7 W^2 N for w = 3 to 6, against
fat-thin's 0.14 to 0.035 and the two-phase value's 0.17 to 0.076
(`multi_base_hexagon_split.py refute`). With the default private
hexagons, decreasing order is fat-thin's 1.08 to 1.51 W^2 N. So no
in-degree order makes the split value safe (R6, R7).

Short runs, high degree. The greedy chain cover lets a value reach
in-degree about w R with every run R. Take w copies of a staircase with
vertical runs R, shifted by R - 1. They use all w chains (139 in-tuples
in runs of 24 at w = 6). In Lean, `ShortRuns.lean` proves that the copies
are a minimum cover, with width exactly w once R >= w. Every in-run has R
values, and every out-run at most two. Every value has in-degree
w (R - 1) + 1, which is 139 there. So run lengths alone do not close the
factor w left in the two-phase value's fat-thin phase. The split value's
pass closes it by construction (Theorem L), but no order bounds its
split-off products (R6, R7).

Sharing. The thin-start backward meeting edges are the sum, over R3
tuples, of the number of values that list each tuple as one (Lean
`TightSharing.lean`). Take the tight family under any chain cover that
puts each run, and each alpha's private tuples, in one chain. A core R3
tuple is listed by exactly the alphas whose tuple from x5 = 0 shares its
chain with none of their private tuples. A private R3 tuple is listed by
no value. So that number is w^3 under the stated cover, and w^3 - 1 under
the checker's greedy cover (7, 26 and 63 for w = 2 to 4). The greedy
cover also puts runs and private tuples together, but puts the last
alpha's private tuples in the chain of x5 = 0. In Lean,
`GreedyCover.lean` and `TightGreedy.lean` prove that chain_partition on
any relation in sorted order is a chain cover, and that on the tight
family it does exactly this. The number is at most 3w on every other
family run. It is 3, 7 and 11 on the short family for w = 2, 4 and 6, and
3, 6, 9 and 12 on random chains for w = 2 to 5. On bands it is exactly 2w - 1
(Lean `BandSharing.lean`, `GreedyCover.lean`, `GreedyBand.lean`).
`chain_partition` builds the checker's greedy cover of the band as
(i, j) -> min(i, (i + w - 1 - j) / 2, m - 1 - j). It leaves a tuple
(x, a) thin at a only on the lowest diagonal x = a + w - 1, or in the
corner x + a <= w - 2. So in every order, the values listing one tuple
lie in one run of at most 2w - 1 consecutive values. In the checker's
order, degree then domain then value, each R3 tuple (x4, x4) with
3w - 3 <= x4 <= m - w is listed by exactly the 2w - 1 values
x4 - 2w + 2, ..., x4. Hill-climbs over random staircase unions with short
runs, scored on the largest count against W^2, reach 1.0, 0.67, 0.56 and
0.52 W^2 for w = 2 to 5. These fall with w and when regrown, with the
thin-start edges staying below 0.05 W^2 N.

The w^2 law holds: the per-pair keyed value is O(w^2 N) (Theorem V). It
is the last of a line of values, each of which fails on some family:

- The split value's pass is O(w^2 N) (Theorem L). But its split-off
  products are quadratic or w^3 in each order (R6, R7).
- The two-phase value has two weak points. One is its fat-thin phase,
  whose thin starts can reach in-degree near w (4W - 1) with every run
  short. The other is the third steps of its wedge phase, which
  Proposition O bounds by w per useful two-step state. R10 makes the
  useful states grow as w W N / 4, while the third steps stay near
  W^2 N / 4. R11 makes the third steps grow toward
  (w + 1/w) W^2 N / 2. So the two-phase value as built is not a w^2
  value. Joint or start-keyed is cheapest on both families.
- For fat-thin, and so for the joint value's distinct U contents, the
  weak point is only the rest of Theorem M. These are heavy predecessors
  joined thin at their own end, behind starts joined fat at theirs, which
  the tight family's alphas share.
- The start-keyed value narrows it to the R entries beyond the first in
  its distinct U contents (Theorem N). But on the subset family those
  grow as (w/11) W^2 N (R8).
- The opposite-rest value moves the rest starts to its two-step values.
  Its rest class costs O(w^2 N) plus its distinct B contents (Theorem Q).
  In first contents, those reached through one chain of R2 are O(w^2 N)
  (Corollary R). Those reached through two or more chains are at most
  w^3 d(v) per value, and the cluster family reaches that order (R9). So
  the opposite-rest value is not O(w^2 N) either.

R8 and R9 mirror each other: each family is costly for one keyed value
and cheap for the other, and fat-thin or two-phase is cheapest on both.
Keying each value by the cheapest of the three keyings does not close
them. On R8's subset closers stacked on copies of R9's clusters, every
holder pays one family's excess (R18). Keying each rest start apart does
not close them either. Opposite-rest pays off only once its B contents
exist, and no choice that never costs more than joint keying builds them.
So every alpha pays R8's excess (R19). Keying each rest pair the cheaper
way closes both (Theorem V). That value stores the opposite-wise B nodes
as death-ordered lists.

Measured, the two-phase value stays within 3.4 W^2 N on every family
built before R11. R11's fanned walkers take it to 4.2, and their third
steps grow with w. Before that, the largest is at small width (bands at
w = 2), falling or leveling as w grows. It is within 3.44 W^2 N in every
search up to w = 6, with no steady rise in w. Fat-thin is cheaper on
every searched instance. Regrown fat-thin search instances at w = 8 and
10 raise the two-phase value to 3.23 and 3.81 W^2 N (O4).

Bera, Pashanasangi and Seshadhri (arXiv 1911.05896) find the same break
in time on graphs of bounded degeneracy. Every pattern under six vertices
is counted in linear time. But 6-cycles are not counted in near-linear
time unless triangle detection is. Width is a stronger condition than
degeneracy, and it escapes that barrier. At bounded width the hexagon's
value is linear in N, and 6-cycles are counted in O(w^2 N) time
(Theorem W). The same authors later made the barrier exact. On bounded-
degeneracy graphs, homomorphisms of a pattern are counted in near-linear
time exactly when its longest induced cycle has at most five vertices,
under standard fine-grained conjectures (SODA 2021, arXiv 2010.08083).
Bera, Gishboliner, Levanzov, Seshadhri and Shapira characterize the
patterns whose copies are counted in linear time there (J. ACM 69(3),
2022). Paul-Pena and Seshadhri extend the dichotomy to an infinite
hierarchy of graph classes between bounded degeneracy and bounded
expansion, where the deeper classes allow linear-time counting of
patterns with longer induced cycles (arXiv 2311.09584).

Linear time at fixed width also follows from general theory, though with
no control of the constant:
- Read in its two domains' orders, a width-w relation's matrix is
  covered by w monotone paths. Each path meets at most 2k - 1 cells of a
  k by k division, so the matrix has no mixed minor of order 2w. The six
  relations together, read in one order of the six domains, have none of
  order 24w.
- Matrices without large mixed minors have bounded twin-width (Bonnet,
  Kim, Thomassé and Watrigant, Twin-width I, arXiv 2004.14789, after
  Guillemot and Marx).
- Within one relation the anti-diagonal of a biclique is an antichain,
  so its smaller side has at most w values, and a biclique of the six
  relations splits into at most two such bicliques. So the six relations
  contain no K_{2w+1, 2w+1}, and K_{t,t}-free classes of bounded
  twin-width have bounded expansion (Twin-width II, arXiv 2006.09877).
- A shorter route reaches bounded expansion without twin-width. Drawn on
  six tracks in the domains' orders, with a color for each chain, the six
  relations form a track layout with w edge colors, so they have a queue
  layout with at most 5w queues (Dujmović, Pór and Wood, arXiv
  cs/0407033, Lemma 14). Bounded queue number implies bounded expansion
  (Nešetřil, Ossona de Mendez and Wood, arXiv 0902.3265).
- On classes of bounded expansion, the answers to any first-order query,
  the hexagons among them, are counted in linear time and enumerated with
  constant delay after linear preprocessing (Kazana and Segoufin, arXiv
  1802.04613).

No result found makes those constants polynomial in w for hexagons or
longer cycles: polynomial centered colorings are known for proper
minor-closed classes (Pilipczuk and Siebertz, arXiv 1807.03683), not for
these. The nearest is for triangles, counted
in O(d^2 n + m) time given a contraction sequence of twin-width d (Kratsch,
Nelles and Simon, arXiv 2202.06708). The bounds here are polynomial: w^2 for the value (Theorem V)
and for counting time (Theorem W). Lower
bounds on factorized representations of joins concern the exponent of N
(Berkholz and Vinall-Smeeth, arXiv 2503.20438), not a width of the
relations, and no work found prices a join by the Dilworth width of its
relations. The lower bound on the digit family (Lean `DigitBound.lean`)
uses the rectangle method of knowledge compilation: the cycles split at
one product subterm exchange their parts and so form a rectangle, as the
satisfying assignments through one gate of a decomposable circuit do, and
a circuit of size s gives a balanced cover by at most s rectangles (Bova,
Capelli, Mengel and Slivovsky, IJCAI 2016, Theorems 1 and 6). Rigidity
leaves one cycle in each rectangle.

Partitions decided by thresholds are coarse versions of this order. Each
one in `tools/multi_base/` fails on a width-2 instance (Lean
`SquarePartitions.lean`):

- hubs of one variable, by degree on the cycles or raw, where an alpha
  hub and a gamma hub join m heavy betas to m deltas;
- alpha hubs before beta hubs, on the cross instance, where every alpha
  is a hub;
- whole big blocks of one grouping before the other. This turns quadratic
  where a block meets the other grouping's big blocks on a diagonal, as
  the diagonal blocks' private values grow.

Each is at least N^2 over a constant on its family (`betaOnly_quadratic`,
`rawHubs_quadratic`, `twoLevel_quadratic`, `bigBlocksFirst_quadratic`).
The order has to interleave the four variables value by value.

Three levels of choice are made by measurement here. At two of them the
fixed choice is quadratic where the measured one is linear:

- The side a join expands from at each pair. Take four width-1 relations
  where beta idles while alpha and gamma advance, and then alpha idles
  while beta and delta advance. Each fixed side and each fixed variable
  order costs at least N^2 / 64. The smaller side at each pair costs at
  most N / 2 (Lean `JoinSide.lean`).
- The key of each cycle in a factorized value. Keying every cycle by
  (alpha, gamma) is at least N^2 / 648 on the cross instance. So is keying
  by (beta, delta) on the alpha-gamma hub instance (Lean
  `SquarePartitions.lean`, `fixedKey_quadratic`). Keys set by degree stay
  within 16 N w on every square (Lean `Square.lean`, `squareSize_le_16`).
- The route of a query through stored pieces. This one is logarithmic
  rather than quadratic. By the Cut law every route gives the same value.
  The shortest is never longer than the Pyramid's dyadic route of at most
  2 ceil(log2 n) pieces. Storing more spans never lengthens it, and a
  stored span is one piece (Lean `QueryRoute.lean`). Over 600 queries
  near 12 hot ranges at n = 4096, the dyadic query took 12.4 joins on
  average. The shortest route took 6.2 pieces over the first 100 queries,
  and 1.8 over the last 100.

The checks behind every figure in this document are Python models in
`tools/multi_base/`.

## What must be proved

| Thing | Obligation | Check |
|---|---|---|
| a track | its projection from the combined base is onto | every word of the track is the projection of some input |
| a synchronization | the tracks' words glue into one order | acyclicity of the precedence of shared letters, never agreement pair by pair |
| a joint reading | the Cut law at every consistent cut | split inputs at random consistent cuts and compare |
| a coupling of tracks | the semidirect join, not the pair | random cuts against the state the coupled tracks produce |
| a factorized value | its expansion is the joint set, with every union disjoint | expand and compare on small inputs; counts from the blocks on large ones |

## Relation to known work

The several-base part is classical, as the one-base lattice is. The
combined base is a trace monoid (Mazurkiewicz; Cartier and Foata),
determined by its projections. Consistent cuts are the consistent global
states of distributed computing (Chandy and Lamport), which form a lattice
(Mattern). Local agreement implying global
agreement on acyclic hypergraphs is the acyclic-schema theorem of Beeri,
Fagin, Maier and Yannakakis, and Vorob'ev's theorem for marginals. A
track cycle is a cycle in Brault-Baron's survey of hypergraph acyclicity
(arXiv 1403.7076), and having none is his cycle-freedom. The sets of
tracks holding its letters form a pure cycle in Fagin's sense (J. ACM 30,
1983, page 520), sets each meeting exactly their two neighbors, so track
cycles are the pure cycles of the dual hypergraph; the tracks themselves
need not form one, as the triangle with a letter in all three tracks
shows. Alpha acyclicity is
cycle-freedom together with conformality, so the four three-letter tracks
on four letters, cycle-free but not conformal, are that survey's
tetrahedron. Coupled tracks are the semidirect products of Krohn and Rhodes. Zielonka's
asynchronous automata compute finite-state joint questions with local
states. Joint readings as automata are weighted automata and transfer
matrices. Weighted automata over trace monoids, where independent
letters' values must agree in either order, are due to Droste and
Gastin. Building an automaton's answers as a circuit of unions and
products, and keeping them under updates with balanced decompositions,
is the work of Amarilli, Bourhis, Jachiet and Mengel, of Losemann and
Martens, and of Niewerth, which overlaps the Pyramid of joint readings.
The orderless costs are the fractional edge cover bound of Atserias,
Grohe and Marx, with Yannakakis's algorithm in the acyclic case.
Minesweeper (Ngo, Nguyen, Ré and Rudra) also prices joins on ordered,
indexed data by their structure, through the size of a certificate
rather than through width. Factorized values are the d-representations of Olteanu and
Zavodny. Width is Dilworth's. In graph drawing it is the fixed-order
case of the 2-track thickness of track layouts (Dujmovic, Por and Wood),
whose layouts choose the track orders. The cube of subsystems is the data
cube.
What is new is their combination under the Cut law, the duality of
readings and cut types on one cube, and the cost law split between
ordered inputs and orderless collections.

## Vocabulary

| Term | Meaning |
|---|---|
| track | one free monoid among several bases, over its own alphabet |
| shared letter | a letter that more than one track has; tracks synchronize on it |
| combined base | the trace monoid of the tracks |
| consistent cut | a cut in every track with each shared letter on one side in all of them |
| joint reading | a reading of the combined base that factors through no single track |
| cut type | the set of tracks aligned at a cut |
| width | the least number of monotone chains covering a relation |

## Appendix: hexagon proofs

Machine-checked. `formal/` has Lean 4 proofs, over Mathlib, of the
results below (`cd formal; lake build`). The proofs work in the setting
below, with the chain covers arbitrary, so every width bound is true for
a minimum cover too.

Lemmas, theorems and corollaries:

- Lemmas A, B, C, D, E, F, G (with Erdős and Szekeres, and its
  tightness), P, S and T.
- Corollaries G1 and H.
- Theorems G, I, K, L and M: G and M with their mirrors, and I for the
  whole fat-thin value.
- Proposition O.
- Theorem N: its R nodes, and its bound up to the R entries beyond the
  first.
- Theorem Q. The opposite-rest value's parts other than its B contents
  are at most 31 w^2 N + 16 w N. Its contents of one entry are at most
  4 w N. The file also has its chain-pair count.
- O5's coarser bounds. Z(x5) totals w N. Per x5 there are at most
  w (|Y(x5)| + |Z(x5)|) entries, by Lemma A. The first contents are at
  most 5 w^3 N + w^2 N, and counted per occurrence at most 4 w^3 N. Its
  open entries, those fat at z, are at most 2 w^3 N + 2 w^2 N, through
  Lemma P's composite chains and Lemma B.
- The width facts behind the general-theory route: no mixed minor of
  order 24 w for the six relations, and no K_{2w,2w} inside one relation.
- Corollary R, with O5's three bounded classes and its entries in cuts of
  two or more values. There are at most 2 |Z_b(x5)| per rest start and
  chain, so at most |Z_b(x5)| open contents with such a cut. Its single
  cuts at the ends of an in-run are at most two per rest start, chain and
  meeting value. Its count of contents over several chains is at most
  2^w (1 + 3 sum_b |Z_b(x5)|) distinct contents per rest start, so
  O(2^w w^3 N) in all.
- O1's keyed wedge phase, apart from its stored contents. Over the high
  wedges, one each, their two heads and one reference per backward
  two-step state cost at most w N + 5 (w N + 4 w^2 N). This is by
  Theorem K, and Theorem K read backward.
- O2's counts by position:
  - each chain's rest start is a monotone step function of v with
    disjoint spans, so a run begins inside at most w - 1 spans of other
    chains;
  - along X0, there are at most 2 |A| nonempty patterns from |A| spans,
    and 2 w (w N) over the meeting values;
  - the start-set node as a persistent tree of depth k has at most
    (k + 1) 2^k nodes for its first version, and 2 (k + 1) per run after.
    That is |V| (k + 1) 2^k + 2 (k + 1) w (w N) over the meeting values.
    This is O4's start-keyed tree, O(w^2 N log w) apart from O2's time
    part;
  - F1 has at most 2 w values z per x4, and 2 w^2 |X4| entries over all
    R nodes;
  - F2 has at most w values x4 per z;
  - the Q contents are at most 2 w |X4|, plus 4 w times the sum over
    starts of their runs times their thin predecessors.
- O1's popularity split. With at most C W L popular meeting values per
  high wedge, the meeting values summed are at most (2 + 2 C) W^2 N for
  w <= W.
- A wedge's products are at most w times its backward third steps.
- A hub whose wedges stay below 4W has out-degree below 4 w W.
- The light pairs of O3 and O4: at most 2 W w |R3| counted per x4
  joining them, and 2 W (w N) counted per holder.
- O4's results:
  - its multiplicity split, W (w N);
  - its case (c) by Lemma A: at most W (|Y(x5)| + |Z(x5)|), with the
    Y(x5) totaling at most w times the holders' two-step frontiers;
  - its heavy reduction: the start-keyed R part on heavy pairs is at most
    2W times the (holder, meeting value) pairs in them;
  - its bound on fat-thin's heavy rest class: W times those pairs, plus
    W w times the holders' degrees;
  - its case (c) pairs: at most W times the sum over meeting values of
    their R2 in-degree times their R3 out-degree. Per rest start, there
    are at most 2W |Y(x5)| tuples into its heavy meeting values;
  - its case (c) triples, split by a vertex cover of the joins from
    (holder, meeting value) to (two-step value, rest start): at most
    2W |P_c| plus W times the cover's size;
  - its triples off the double hubs: at most c W^2 (|R2| + |R3|);
  - Fact A, with the first steps feeding a double hub;
  - its case (c) R part: at most W^2 (|R2| + |R5|). The thin reachability
    through W chains of R3 and W of R4 is covered by W^2 chains. Lemma A
    weighted by layers bounds the sum of min(indeg(z), holders(x5)) over
    it.
- Theorem V. There are at most two out-tuples per chain fat at their
  second value. The death-ordered B lists contain exactly the live paths,
  every version a suffix or a stack top. The per-pair keyed value's rest
  class is at most 8 w^2 N, and the whole value at most
  59 w^2 N + 18 w N. Both are also proved read backward.
- The value property. In the fat-thin order, a hexagon using a fat tuple
  is taken at exactly one value, the first at which it uses one, in one
  product. The others form the all-thin remainder. So the hexagons number
  the values taking them plus the remainder's. In the per-pair keyed
  value, each taken hexagon follows exactly one route, and B(y2, x5)
  contains exactly those keyed opposite-wise.
- Theorem W's work. The reads at endpoint values are at most 4 w^2 N, and
  behind starts thin at both ends at most w^2 N. The S lists are at most
  2 w^2 N. One product is at most 2 N + 10 w N + 27 w^2 N, and the whole
  count at most 6 N + 22 w N + 56 w^2 N.
- Theorem W's exactness. Over any tuples and any filter on the backward
  starts, the counter's sum at v equals the product's hexagons there. The
  hexagons taken at a value in each product are its paths there. The
  all-thin remainder counts each of its hexagons once, at its first
  value. So the counter's total is the number of hexagons.
- Corollary W1's size. Its entries are at most Theorem W's steps, and
  every node has one. So its price is at most three times Theorem W's
  work, 18 N + 66 w N + 168 w^2 N.
- Corollary W1's value at the set level. Each node of the x4-joined value
  stands for a set of partial paths, built from its children's by
  disjoint unions and products. So its size is the counter's number
  there. The root stands for exactly the product's paths, and the S cells
  for a suffix of one list ordered by death. Over every value, the roots
  of both products and the all-thin remainder's are exactly the hexagons,
  each once.
- Theorem V's value at the set level. Take any keying of the rest pairs.
  Each node of the keyed value, P(x4), U(z), B(y2, x5) and the keyed join
  G(y2), stands for a set of partial paths built by disjoint unions and
  products. The root stands for exactly the product's paths. At each
  turn, B(y2, x5) stands for what its death-ordered lists contain, each
  path once. Keyed per pair, its roots over every value are exactly the
  hexagons, each once.
- From Cost of joint readings: the triangle bound, the pair lemma, and
  the square's value of size at most 16 N w (in fact 4 w N).
- From Longer cycles:
  - the w N bound on triangles, and the O(N w^2) pentagon value;
  - the degree order's split at degree T, behind its O(w^1.5 N^1.5);
  - the colorings' partition of the cycles with their w^(k-1) N tuples:
    w^5 N for the hexagon, w^3 N for the square's O(w^3 N log N);
  - the width-1 bound on the expanded three-step frontiers: 4 w^2 N in
    general, 4 N at width 1.

Refutations:

- R1. In every fat-thin order, the hub grid's meeting values total
  exactly w^2 (2 w^4 + 2 w^2 - 2 w + 2), between W^2 N / 18 and
  W^2 N / 10.
- R2. In every fat-thin order, the spike's weighted sum is exactly
  d (2 d^2 + 3). Its square is between N^3 / 1000 and N^3.
- R3. This is Proposition J for every w. In every fat-thin order, with
  the remainder in any order, the size as the checker counts it is at
  least (2/11) w^3 N.
- R4 and R6. In increasing in-degree, at threshold 4W = 8 with W = 2, the
  fan-in hub's split value is at least 2 K^2 against N = 15 K and
  N = 17 K. R6 includes the near-end rule.
- R7. The near-end split value on the tight family is at least 2 w^9.
  This is in increasing in-degree with 4 (w + 1) private hexagons per
  alpha, and in decreasing in-degree with the default ones.
- R5. On the hexagon hub, the hub and private tuples of R0 and R5 are in
  two chains. In any order of the high wedges non-increasing in local
  degree, the first hub wedge processed walks all d^2 middle values. Its
  product costs at least 2 d^2 against W L = 4 d.
- R10. On the closed walker family, with its chain cover stated directly,
  every walker wedge has local degree 2 w^2 + 4 w + 1. Every other wedge
  has at most 2 w^2 + 4 w. So in any order non-increasing in local
  degree, the walker wedges' useful two-step states number at least
  4 w^3 (w (w^2 + 4 w) + 1). That is against N = 16 w^4 + 52 w^3 + 8 w^2,
  and more than C w N from w = 20 C + 20.
- R11. Take the fanned walker family with r_z = w^2 and
  k = r_u = n = m w^2. The walker wedges come first in any such order.
  Each pays w^2 third steps into each of its w^2 m meeting states. That
  is at least w^3 n^2 against N = 2 n^2 + n (w^3 + w^2 + 3 w + 1), and
  more than C w^2 N once w >= 3 C + 4 and m >= w + 2.
- R12. On the merged walker family with k = r_u = n >= w, each walker
  wedge meets all w n meeting values. That is at least w^2 n^2 summed
  against N = 2 n^2 + n (2 w^2 + 3 w + 1). It is more than C w N once
  w >= 3 C + 1 and n >= 2 w^2 + 3 w + 1.
- R13. Take the entered walker family with its chain cover stated
  directly. It has s = n / w times in each chain of R1, and the meeting
  values in blocks of B = ceil((2 w - 1) s / w), one per x4. Once
  k >= w^2, every wedge off the walkers' domain has local degree at most
  r = k + B + 1, below the walker wedges' r + 1. So in any order
  non-increasing in local degree, the wedges done before a walker wedge
  are off its walks. The shared-states storage (share_halves 'state')
  pays it at least one for each of its (w - 1) s w forward meeting
  states. This is true whatever it stored before, and whichever states it
  builds fresh. That is k w^2 (w - 1) s summed against
  N <= 3 k^2 + k (w^3 + w^2 + 4 w + 1) for s = k. It is more than
  C w^2 N once w >= 4 C + 2 and k >= w^3 + w^2 + 4 w + 1.
- R14. On the conveyor family, hub j takes the blocks p w + j, p + j < w,
  one per chain. This leaves the construction's counts unchanged. The
  walker wedges come first in any such order, and each meets all T r
  hub-bound values, T = w (w + 1) / 2. That is
  k w T r = k w^2 (w + 1) r / 2 summed against
  N = k (r + k + w) + (w^2 + T) r + 2 w k + w^2. It is more than C w^2 N
  for r = k once w >= 8 C + 8 and k >= 2 w^2 + 3 w.
- R15. The backward-keyed phase is a fold over the order, with a store of
  keys coarser than the checker's. So a lower bound on it binds the
  checker's. On the conveyor family with private first steps, no two
  walker wedges share a node G. In any order of distinct wedges
  non-increasing in local degree, the walker wedges' nodes G alone cost
  at least k w^2 (w + 1) r. That is more than C w^2 N for r = k w once
  w >= 3 C + 1 and k >= 2 w^3 + w^2 + 3 w + 1.
- R16. The fat pass of the two-phase value's fat-thin phase is a fold
  over an order of the values. Each value pays one per meeting value that
  its pieces' walks reach through values with no high wedge. At a mixed
  value the pieces are split by chain pair. The value then loses its fat
  tuples. So a lower bound on it binds the checker's. The shift lattice
  has its chain cover stated directly in w + 1 chains, with the padding
  runs in a chain of their own, and w meeting values per base and chain.
  Each holder's padding lifts its degree past every other value's. Take
  any threshold T from max(w + 3, 2 w + 1) to the padding plus one;
  4 (w + 1) is among them. Each holder's padding wedge is high, and every
  wedge outside the holders is low. So in any order non-increasing in
  degree the holders come first, each mixed. Each of a holder's w^2
  pieces pays for at least w (w - 1) w meeting values. That is
  n w^4 (w - 1) summed against N <= 8 w^2 n, and more than
  C (w + 1)^2 N once w >= 16 C + 8 and n >= w^3.
- O3's fat-thin order on that lattice. Take the fat-thin value as the
  checker counts it. In any order non-increasing in degree, the holders
  come first. Each holder's fat piece pays one per backward meeting edge.
  Every meeting value of its w^2 (w - 1) bases enters its backward walk
  through all w of its x4. So there are w^3 (w - 1) w edges per holder,
  n w^4 (w - 1) summed against N <= 8 w^2 n. That is more than
  C (w + 1)^2 N once w >= 16 C + 8 and n >= w^3.
- O3's grouped fat pass there. A mixed value's in-chains that allow the
  same out-chains share one fat piece, which pays one per backward
  meeting edge. At every threshold in R16's range, each holder's
  in-chains allow exactly the first-step chains. So it has one group, and
  pays the same w^3 (w - 1) w edges. That is more than C (w + 1)^2 N at
  4 (w + 1) once w >= 16 C + 8 and n >= w^3.
- R8. This is the start-keyed value's R entries beyond the first in its
  distinct U contents. Each content is keyed by its meeting value and its
  set of rest starts, a key the checker's contents refine. The subset
  closers family has w = 2 k closers in pairs, 2^k alphas each taking one
  closer of each pair by its bits, a dummy on every closer, and 2^k
  meeting values per hub. Its chain cover is stated directly in 2 k + 1
  chains. In any order non-increasing in degree, the alphas come first.
  Each has its k closers as its rest starts, and keys every meeting value
  with that set. That gives (2 k)^2 4^k (k - 1) entries against
  N <= 5 4^k, more than C (2 k + 1)^2 N once k >= 12 C + 25.
- R9. This is the opposite-rest value's entries in distinct B contents,
  B(y2, x5) containing the pairs (z, R(z, x5)) over the meeting values
  after y2. The cluster family has:
  - 2 k chains of R2, and segments;
  - (2 k)^2 holders, each reaching every two-step value through a band of
    2 k shared values y1;
  - two-step values (s, p) for p < 2^k, meeting, in segment s, the chains
    picked one from each pair by the bits of p;
  - 2 k private rest starts per holder, each with one x4 per chain joined
    thin there;
  - its chain cover stated directly in 2 k + 1 chains.

  In any order non-increasing in degree, the holders come first. Each has
  a B content of its own with k entries, at every rest start, segment and
  set. That gives (2 k)^4 2^k k entries against N <= 13 k^2 2^k, more
  than C (2 k + 1)^2 N once k >= 8 C + 22.
- R17. On R8's family, the joint value's distinct U contents pair each
  alpha's x4 with its closer set. They have at least 2 k (2 k)^2 r M
  entries, more than C (2 k + 1)^2 N once k >= 12 C + 25.
- R18. This is the value keyed per value. At each value it counts the
  contents each keying makes that no value before it can have made, one
  plus two per entry:
  - start-keyed U contents under their key;
  - B contents;
  - joint U contents naming starts that feed no earlier value.

  The family is R8's subset closers stacked on k^2 copies of R9's cluster
  family, its cover stated directly in 4 k + 1 chains. In any order
  non-increasing in degree, every holder makes (2 k)^2 2^k such contents
  of k entries under start-keying. It makes as many of 2 k entries under
  joint keying, and (2 k)^2 2^k of k entries under opposite-rest. That is
  more than C (4 k + 1)^2 N in all once k >= 24 C + 30.
- R19. These are the values keyed per value and per rest start. The proof
  uses a transcription of the checker's join on a value's backward side,
  under any keying of its rest starts, and of the price its choices
  compare. The family is R8's subset closers, with each meeting value
  reached from three hubs and each value of the fourth domain feeding one
  closer. Its cover is stated directly in 2 k + 1 chains. In any order
  non-increasing in degree, the join's nodes at each alpha's turn are a
  model's, one to one with their entries. Take any run in which each
  alpha's keying costs at most joint keying's. Then no alpha keys a closer
  opposite-wise, and each adds (2 k)^2 2^k (2 k + 1). That is more than
  C (2 k + 1)^2 N once k >= 6 C + 25.
- The value keyed by multiplicity. An opposite-rest pass records each
  rest start's holders. Then the value start-keys where no more values
  hold it than the largest antichain of a relation, and uses opposite-rest
  elsewhere. The family is R9's with 2 k + 1 idle values after each
  holder, its cover stated directly in 2 k + 1 chains. Every rest start
  is held by 2 k + 2 values, more than any antichain of the cover has. So
  the value adds R9's B contents, more than C (2 k + 1)^2 N once
  k >= 8 C + 22.

Constructions: the proofs also cover the square
stored along one variable. They show the Pyramid reading
every span in at most 2 ceil(log2 n) disjoint nodes, the consistent cuts
as alpha prefixes, and its size at most four times the static value plus
four per alpha. They cover the fat-thin count's work, at most
4 N + 17 w N + 10 w^2 N + L w (10 w N + 8 w^2 N) with each Fenwick
operation costing L, so O(w^3 N log N) time. They cover the width-1
square's construction: the partner intervals, the ordered gamma blocks, the cycles
through each alpha as the paths inside its two intervals, at most one
gamma straddling each interval end. They cover the shared DAG itself: each
alpha's full gammas at one contiguous run of positions, read once by at
most 2 ceil(log2 n) + 1 Pyramid nodes. At most four gammas are read
through their own lists. The DAG has at most 1 + 70 N + 18 N ceil(log2 N)
nodes and edges.

In the proofs, Lemma D's sum of the smaller end degree is bounded
directly. Each tuple of a chain is the first of its out-run or of its
in-run, so a value is charged once per chain on each side. This replaces
the forest cover and Chiba and Nishizeki.

Setting. There are six totally ordered domains X0 to X5, and relations Ri
between Xi and X(i+1), indices mod 6. N is the number of tuples. Each Ri
is covered once by w chains, a minimum cover, so each tuple has one
chain. In a chain c, the out-run of x is the set of y with (x, y) in c,
and the in-run of y likewise. A tuple (x, y) in c is fat at x when x's
out-run in c has two or more values, and thin at x otherwise. It is fat
or thin at y by y's in-run. d(x) is x's degree in the original
relations. The fat-thin order processes values in non-increasing d, with
fixed ties. Processing v takes the live hexagons through v that use a
tuple fat at v: fat forward with all backward, and thin forward with fat
backward. It then deletes v's fat tuples. A tuple is live until deleted.
A hexagon using a fat tuple is taken exactly once. That is at the first
of its values in the order at which it uses one, with all six of its
tuples still live, in exactly one of the two products. Before that value
no tuple of it has died. This is because a tuple dies only at a value
where it is fat, and that value deletes the fat tuple. The other hexagons
have every tuple thin at both ends, and form the all-thin remainder.

A wedge (x, a, b) is a value x with one in-chain a and one out-chain b.
Its local degree L is the length of x's in-run in a plus that of its
out-run in b. The two-phase value has two phases:
- The wedge phase takes, in non-increasing L, the hexagons whose largest
  wedge has L >= 4W, walking three steps each way from the wedge and
  skipping wedges already done.
- The rest of the hexagons go to the fat-thin order.

A thin backward start x5 of v is a rest start when (x5, v) is fat at x5.
The joint value lists, for each forward two-step value y2 of v:
- a node G(y2) of the meeting values z after y2;
- for each z, a node U(z) of the x4 after z on the backward starts'
  two-step frontier;
- for each x4, a node P(x4) of the starts it reaches.
All three kinds of node are hash-consed by content.

Lemma A (width). For P in Xi and Q in X(i+1), Ri has at most
w (|P| + |Q| - 1) tuples of P x Q.
Proof. One chain's tuples in P x Q are pairwise comparable, so they form
a monotone path in the |P| by |Q| grid, of at most |P| + |Q| - 1 cells.

Lemma B (runs). In one chain the out-runs of distinct values are
intervals that share at most one value, and in-runs likewise. A value
strictly inside y's in-run, neither its first nor its last value, has y as
its only out-neighbor in that chain.
Proof. A chain is totally ordered, so x < x' puts every value of x's run
at or below every value of the run of x'. Suppose x lies strictly inside
y's in-run, and (x, y') is in the chain with y' > y. Then the next value
of the run gives (x'', y) with x'' > x and y < y', which are
incomparable. The case y' < y fails the same way, with the value before
x.

Lemma C (processed values). Once x is processed it has at most one live
tuple per chain on each side, so at most w live in-tuples and w live
out-tuples.
Proof. Processing deletes the tuples fat at x, and a thin tuple is x's
only tuple on that side of its chain.

Lemma D (two-step frontiers). Let B2(v) be the live in-neighbors of v's
live in-neighbors when v is processed. Then the sum of |B2(v)| over all
v is at most 5 w N, and the forward two-step frontiers obey the same
bound.
Proof. |B2(v)| is at most the sum, over live (x5, v), of x5's live
in-degree. A processed x5 has at most w (Lemma C), w N in all. An
unprocessed x5 has d(x5) <= d(v), so it gives at most min(d(x5), d(v)).
Each chain is a forest, since the two crossing tuples of a 4-cycle are
incomparable. One chain from each of R0, R2 and R4 lie on disjoint domain
pairs. So 2w forests cover the graph. By Chiba and Nishizeki, the sum
over its edges of min(d) is at most 2 (2w) N.

Lemma E (fat forward starts). Let F2(v) be the values reached by live
paths v, y1, y2 whose first tuple is fat at v. The sum over v, and over
y2 in F2(v), of y2's live out-degree is at most 4 w^2 N. So the meeting
values of the fat-forward products, and their forward meeting edges, are
at most 4 w^2 N.
Proof. Witness each pair (v, y2) by a chain c of Ri that contains v's fat
out-run A(v), with at least two values. Add a chain c' of R(i+1) whose
in-run P of y2 meets A(v). Fix y2, c and c', and order the values v
whose runs A(v) meet P. The least and the greatest are charged y2's
out-degree: 2 w^2 per y2, 2 w^2 N in all. For any other v, runs meeting
P lie below and above A(v) (Lemma B). So P contains a value at or below
the least of A(v), and one at or above its greatest. As A(v) has two
values, P has two, so the tuples into y2 in c' are fat at y2. Being
live, y2 is unprocessed, and its out-degree is at most d(y2) <= d(v).
And v is such a middle value for at most one y2 per c'. Suppose
y2 < y2'. A run above A(v) meeting P(y2), and one below it meeting
P(y2'), would give a value of P(y2) at or above the greatest of A(v),
and one of P(y2') at or below its least. But c' orders P(y2) before
P(y2'), so A(v) would have one value. So v is charged at most w^2 d(v),
2 w^2 N in all.

Lemma F (fat backward starts). The backward meeting edges reached from
v's backward tuples fat at v are at most 4 w^2 N in all.
Proof. Lemma E with the relations read backward.

Theorem G (thin starts). Let S(v) be v's live backward tuples thin at v,
at most one per chain. Let D be the largest in-degree of a value
starting one. Take the backward meeting edges of the fat-forward products
reached through S(v). They are at most w times the sum of |B2(v)|, plus
2 w D N: at most 5 w^2 N + 2 w D N.
Proof. For x4 behind S(v), r(v, x4) counts the live tuples from v's
meeting values into x4. Light x4, with r <= w, give at most w per value
of B2(v). A heavy x4 has more than w live in-tuples, so it is
unprocessed (Lemma C), and r(v, x4) <= d(x4) <= d(v). Heavy x4 are
in-neighbors of S(v), at most w D of them, so they give at most
w D d(v), and the degrees sum to 2N.

Corollary H. The fat-thin value is O(w^2 N + w D N), D the largest degree
of a thin start, so O(w^2 N) on every instance of degree O(w).
Proof. Its pieces cost their first two levels (Lemma D), and their
meeting values and fat-side meeting edges (Lemmas E and F). They cost
their thin-side meeting edges (Theorem G, and its mirror for thin forward
starts). There is also the all-thin remainder, whose 3-paths number at
most w^2 N.

Theorem I (fat-thin, O(w^3 N)). At v the thin-start meeting edges are R3
tuples between v's meeting values M(v) and B2(v), so by Lemma A at most
w (|M(v)| + |B2(v)|); summed, at most 4 w^3 N + 5 w^2 N.

Proposition J (the bound is attained). The tight family at width w has
M = w^3 alphas, blocks of L = 2 w^3, and P = floor((3 w^3 - 2w) / 2) + 2
private hexagons per alpha. Every alpha is processed first, and takes all
its hexagons in its fat-forward product. So the fat-thin size is exactly
w^3 (w^2 L (w + 7) + 16 P + 2 w^3 + 2 w^2 + 4 w + 3). This is against
N = 6 w^3 P + 2 w^6 + 3 w^5 + 2 w^4 + 2 w^3, so (2/11) w^3 N as w grows.
The formulas match the exact runs at w = 2 to 6.

Theorem K (wedge phase, first two steps). The tuples the wedge phase's
walks pay for in their first two steps are O(w^2 N).
Proof. A high wedge (x, a, b) walks from x along chain b to u, paying
x's run in b: at most w N over all wedges. From u it walks on along each
chain c whose wedge (u, b, c) is not done, paying u's run in c. That run
is then at most the walk's local degree L. A done wedge is skipped, and
one not done has local degree at most L, or below the threshold and so
below L. Fix u and its in-chain b. The first and last walkers in u's
in-run in b pay u's out-degree, once per chain a: 2 w^2 N in all. Any
other walker x has u as its only value in b (Lemma B). So
L = (x's run in a) + 1, and x pays at most w times its run in a, for each
of its w chains b: w^2 N over all x. The backward halves are the mirror.
The bound is attained. In the walker family, blocks of w^2 walkers have
in-runs of 2w^2 + 4w, which make their wedges the highest. They share w
values y1, with an out-run of w^2 + 4w in each of w chains. Every walker
wedge walks all of its y1's two-step states, about w^2 N / 3 in all,
though only one of them lies on a hexagon. (Lean, `PlainWalker.lean`,
four blocks: `localDeg_walker`, `localDeg_le`, `wf2_walker`,
`usefulF_walker`, `hexagons_eq`. There are 4 w^4 (w^2 + 4 w) two-step
states against N = 12 w^4 + 36 w^3 + 4 w^2 + 4 w + 4,
`twoStep_in_order`, `card_N`, over w^2 N tending to 1/3,
`tendsto_twoStep`.)

Proposition O (wedge phase, third steps). A two-step state is a value with
the chain the walk entered it by. Call it useful when the walk's third
step leads from it into a meeting value. A meeting state is a meeting
value with its chain on one side. A high wedge's third forward steps are
at most w times its useful two-step states, plus w times its forward
meeting states. The backward ones are bounded likewise, and its products
at most w per meeting state. So the wedge phase is O(w^2 N) once its
useful two-step states and its meeting states are O(w N) over all high
wedges. Otherwise its third steps are bounded only through the
colorings, O(w^5 N).
Proof. Take each chain c of the two-step states and each chain c' of the
third step. Lemma A on the one chain c' bounds the third-step tuples by
the useful two-step states of chain c, plus the meeting states of chain
c'. Sum over the w^2 pairs. A product pairs a forward meeting state with
one of at most w backward chains. The walker family shows that the
useful states are needed: all two-step states reach about w^2 N / 3
there (Lean `twoStep_in_order`, `tendsto_twoStep`).

Theorem L (split pass). Before its fat-thin pass, the split value splits
off every tuple thin at its far end whose near value has in-degree at
least 4W, and the mirror for out-degree. So every thin start the pass
meets has degree below 4W, and by Theorem G the pass is O(w^2 N). The
split-off products have no bound in either order: see R4, R6 and R7.
Now limit splitting to tuples fat at their near end. Every thin backward
start x5 the pass meets then has in-degree below 4W, covered by
Theorem G, or is joined to v by a tuple thin at both ends. Such an x5
serves at most w values v, one per chain. Behind it, light predecessors
give at most w |B2(v)|. A heavy x4 is unprocessed, so it receives at
most min(indeg(x4), d(v)) of v's meeting values. If (x4, x5) is thin at
x4, x4 has at most w such tuples. So each tuple into x4 is charged at
most w^2 times: w^2 N in all. If it is fat at x4, then x4 is the first or
last value of x5's in-run in its chain, since every value strictly
inside has a run of one (Lemma B). So x5 has at most 2w such x4, and v at
most 2 w^2, each at most d(v): 4 w^2 N. With the mirror for thin forward
starts, the pass is O(w^2 N) under the near-end rule too.

Theorem M (where fat-thin exceeds w^2). Split the backward meeting edges
at v by the value x4 they enter:

- x4 behind a start fat at v;
- light x4, with r(v, x4) <= w;
- heavy x4 joined fat at x4 to a thin start x5;
- heavy x4 behind a start joined to v by a tuple thin at both ends;
- the rest: heavy x4 joined thin at x4 to a start x5 joined fat at x5.

All but the rest are O(w^2 N): by Lemma F; by w |B2(v)| and Lemma D; and
by Theorem L's two charges, 4 w^2 N and w^2 N, which need no splitting. A
start of the rest has a live fat tuple, so it is unprocessed. Its heavy
predecessors number at most its in-degree, each receiving at most d(v).
So Corollary H is true with D the largest in-degree of a thin start
joined fat at its own end. The joint value is O(w^2 N) plus the rest's
edges in its distinct U contents. Measured by class, the four bounded
classes stay within 0.25 W^2 N on every family run, and the rest alone
grows. It is 0.12, 0.27, 0.43, 0.60 W^2 N on the tight family for w = 2
to 5, whose closer x5 = 0 is such a start.

Theorem N (start-keyed value). Use the joint value's products and nodes,
with one change. For each rest start x5 of v and each meeting value z,
the x4 between them joined thin at x4 form a node R(z, x5). U(z) has one
entry per such node, beside v's other entries. Every node is hash-consed
by content. The mirror covers thin forward starts joined fat at their
own end. With each R node stored as a fixed part and a shared suffix
list, the value's size is O(w^2 N), plus the R entries beyond the first
in its distinct U contents.
Proof. Its G nodes, joins and P nodes are the joint value's. The entries
of U(z) other than R entries are backward meeting edges outside the rest
class of Theorem M. They are O(w^2 N) over all v and z, with no sharing
at all. The first R entry of a U content is one per meeting value, at
most 4 w^2 N by Lemma E. While x5 is unprocessed, a tuple (z, x4) of
R(z, x5) dies only when x4 is processed, if it is fat at x4, or when z is
processed, once. The x4 are processed in the fixed degree order. So until
z's turn, every content of R(z, x5) is its tuples thin at x4's end, plus
a suffix, in that order, of those fat at x4's end. The same is true after
it. Stored as a fixed part and a shared suffix list, R(z, x5) costs its
first content's size twice, plus one per version. The versions are at
most one per key, plus w per dying tuple. The first contents list
2-paths z, x4, x5 joined thin at x4, at most w per in-tuple of x4. So the
R nodes are O(w N). Measured, the R entries beyond the first in distinct
U contents are at most 0.029 W^2 N on every family except R8's. R8's
grows without bound, and so refutes O2 as first stated. On the closers
family they are 0.010, against 0.049 to 0.466 W^2 N for w = 2 to 5
counted per value and meeting value. The largest are on staggered
closers with windows of w, where nothing is shared: 0.023, 0.027 and
0.029 for w = 3 to 5. The R nodes' 2-paths are at most 0.14 W N, with at
most 1.08 versions per node.

Lemma P (composite chains). Let c be a chain of Ri, and e' the tuples of
a chain e of R(i+1) that are thin at their first value. The pairs (x, z)
with (x, y) in c and (y, z) in e' for some y form a chain.
Proof. Take (x, z) through y and (x', z') through y'. If y = y', then
z = z', since y has one tuple in e. If y < y', then x <= x' in c and
z <= z' in e. Either way the two pairs are comparable.

Lemma S (short runs bound bicliques). Let Ri contain all of P x Q, with
every out-run of a value of P and every in-run of a value of Q shorter
than T. Then |P| + |Q| < T (w + 1). With all wedges low, T = 4W. So the
values feeding one value set completely number fewer than 4W (w + 1),
together with it.
Proof. Let p be the least value of P. Its tuples into Q lie in t chains,
each with fewer than T of them, so t > |Q| / T. Order these chains by the
first q at which they contain (p, q). Let q1 be the least value of Q,
contained by the first. A later chain c contains some (p, q) with
q > q1. So it contains no (p', q1) with p' > p, which would be
incomparable with (p, q). So the |P| tuples into q1 lie in the other at
most w - t + 1 chains, each with fewer than T of them:
|P| < (w - t + 1) T < (w + 1) T - |Q|.
Proposition J's funnel is made of such bicliques. The first x1 of every
alpha in chain c feeds the same w forward hubs (M by w in R1). Each block
of L meeting values feeds the same w backward hubs (L by w in R3) (Lean
`bicliques`). Take M alphas, blocks of L, and P private hexagons per
alpha lifting the alphas above every other value. The size in every
fat-thin order is exactly
M (w^2 L (w + 7) + 16 P + 2 w^3 + 2 w^2 + 4 w + 3) (Lean
`funnel_size`). This is against
N = 6 M P + (w + 1)^2 M + w^2 (w + 1) L + w^3. That is about w^3 M L,
against N near 3 M (M + L) + w^3 L at the least such P. The ratio is at
most (w + 7) M / (w + 1) + 6 (Lean `ratio_le_M`). Once M = L it is at
most (w^3 + 7 w^2 + 34) / 6 (Lean `ratio_le_cube`), so about
min(w^3 / 6, M, L). In the two-phase value's fat-thin phase every wedge
is low. So Lemma S bounds M + w and L + w below T (W + 1), under any
cover by W chains in which no wedge reaches T (Lean `lemmaS_low`,
`bicliques_low`). That is below 4W (W + 1) at the checker's T = 4W. The
ratio is then O(w^2): at most 4 (w + 7) (w + 2) + 6 with W = w + 1 (Lean
`ratio_le_of_low`, `ratio_quadratic_of_low`). A funnel of this kind
cannot take O3 past w^2 N. O3 stays open for funnels that are not
bicliques, and Lemma T narrows those.

Lemma T (shared two-step frontiers). Let every value v of P reach every
value of Q in two steps, the first a tuple fat at v ending in Y1(v),
and let Y1 be the union of the Y1(v). Then |P| |Q| <= 2 w^2 (|Y1| + |Q|).
So if no Y1(v) has more than d values and |Q| >= 4 w^2 d, then
|P| <= 4 w^2.
Proof. A tuple (v, y1) fat at v is the first or the last of y1's in-run
in its chain. This is because a value strictly inside that in-run has y1
as its only out-neighbor there (Lemma B). So at most 2w values of P have
y1 in their Y1(v). Each v covers Q through its own first steps. So
|P| |Q| is at most the sum, over v and over y1 in Y1(v), of
|N(y1) n Q|. That is at most 2w times the tuples of R(i+1) between Y1
and Q, and Lemma A bounds those by w (|Y1| + |Q|). With |Y1| <= d |P|
the second claim follows.
A funnel whose values share one large two-step frontier is so as narrow
as a biclique under Lemma S. A w^3 excess cannot come from w^3 values
sharing one frontier of 4 w^2 d two-step values. The bound is attained
up to a constant (`multi_base_hexagon_probe.py lemmat`). This uses the
greedy cover the values use, with w0 and w1 the widths of R0 and R1 in
place of w. R9's family shares all its two-step values among its w^2
values: 0.25, 0.34, 0.50 and 0.53 of 2 w0 w1 (|Y1| + |Q|) / |Q| for
w = 3 to 6. The held family shares them among its 2w (w - 2): 0.19, 0.34,
0.47 and 0.57. With |Q| of order w 2^w the bound tends to 2 w^2. R9's
family reaches half of that. The held family, while its relations have
width w, reaches nearly all of it. Lean proves the counts and both
limits:

- On R9's family as ClusterRows.lean states it, with W = 2k + 1 chains,
  all (2k)^2 holders reach all 2k 2^k two-step values through first steps
  fat at the holder. They do so over (2k)^2 + 2k - 1 first steps (Lean
  `cluster_frontier`, `cluster_Y1`, `cluster_cards`). The ratio
  |P| |Q| / (2 W^2 (|Y1| + |Q|)) tends to 1/2 (Lean `tendsto_cluster`).
- The held family's R0 and R1 have width w (Lean `held_chain0`,
  `held_chain1`). All its 2w (w - 2) values reach all w (2^w - w - 1)
  two-step values, over 2w (w - 2) + 2 (w - 1) - 1 first steps (Lean
  `held_frontier`, `held_Y1`, `held_cards`). The ratio tends to 1 (Lean
  `tendsto_held`).

What O3 leaves open are funnels whose values share meeting values
reached through different two-step values.

Lemma G (product orders). Let n^2 values of one domain be indexed by the
pairs (i, j), i and j below n. Let one relation join value (i, j) to
a_i, and another join it to b_j, with a_0 < ... < a_(n-1) and
b_0 < ... < b_(n-1). Then one of the two relations has width at least
sqrt(n).
Proof. Take the anti-diagonal values (i, n - 1 - i) in their domain's
order. By Erdős and Szekeres at least sqrt(n) of them have i monotone.
If i rises along them, their b falls while they rise, so their tuples to
the b's form an antichain. If i falls, their tuples to the a's do. (A
relation and its reverse have the same width, so either relation may run
into the domain.)
The bound is tight. Order the values in blocks of sqrt(n) rows, then by
j, then by i within the block. Then both relations have width exactly
sqrt(n) (`multi_base_hexagon_probe.py lemmag`, n = 4 to 64), against 1
and n for either single-key order. It is the order conflict any design
meets when one domain must serve as a product of two others. One example
is holders that reach shared meeting values through two-step values of
their own (holder class by meeting value). Another is funnel cores whose
values share meeting values without sharing one frontier. Such a design
pays at least the square root of the product's shorter side in width.
The glued copies of R9 above pay more, since their product is complete.

Corollary G1 (separated meeting values). Call a meeting value z of a
rest start x5 separated when the two-step values through which x5's
holders reach z are disjoint between holders. This is case (c) of O4's B
entries. Then every two-step value into a separated z lies in one
holder's frontier. If each of n holders of x5 reaches each of n
separated meeting values, n <= W^3.
Proof. A two-step value in two holders' frontiers reaches every meeting
value it joins for both, so their sets at z would meet. A fat first step
shared by two holders would share its two-step values the same way, so
the holders' first steps differ too. Take holders h_0 < ... < h_(n-1)
and meeting values z_0 < ... < z_(n-1), and one path for each
anti-diagonal pair (h_i, z_(n-1-i)). At least n / W of the paths start in
one chain of R0. There the holders' runs are disjoint and ordered as the
holders are (Lemma B). So along those paths the first steps rise with i,
while the meeting values fall. Their two-step values are distinct.
Lemma G's argument on them, with R1 and R2, gives one of those relations
a width of at least sqrt(n / W).
Lemma G's cost compounds with a block's own width. The strongest
case-(c) design found takes m = W^2 pools. Each pool is an R9 forward
block of R holders, whose two-step values partition q shared meeting
values into blocks of W. Every holder holds w rest starts, held one per
pool, and every meeting value reaches every rest start. Start-keying and
the B entries then both count m R w q, against N of about 2.5 W^2 q.
That is near the ceiling 2 w W^2 |R1| that charging each separated pair
to its R1 tuple gives: a first step serves at most 2W holders, each with
at most w rest starts. But sharing the meeting values forces the pools to
be interleaved in blocks of sqrt(m), and interleaving multiplies each
block's own width. Copies of R9's forward block interleaved so have R1
width sqrt(m) times the block's own ceil((w + 3) / 2). R0 doubles:
w - 1 copy-major against 2 (w - 1) interleaved (Lean
`PooledForward.lean`: `pooled_widths`; `multi_base_hexagon_probe.py
poolwidth`: R1 9, 16 and 20 at w = 3 to 5 with m = w^2, against 3, 4 and
4 copy-major, `poolwidth_table`). In its own width W', at least
w ceil((w + 3) / 2), that design is O(W'^2 N).

Theorem Q (opposite-rest value). Use the start-keyed value, except that
the rest starts leave the U(z) nodes. For each forward two-step value y2
of v, the node G(y2) has one entry per rest start x5 reached from a
meeting value after y2. The entry points at a node B(y2, x5) of the pairs
(z, R(z, x5)). B and R are hash-consed by content alone. The value's size
is O(w^2 N), plus the entries of its distinct B contents. Among those,
the contents of one entry are O(w N). Take the first contents, and in
them the entries beyond one per chain pair (c, e) through which x5 is
reached. These are at most w^2 times y2's out-degree per y2, so
O(w^2 N).
Proof. The G contents number at most one per pair (v, y2), 5 w N by
Lemma D. Each has at most w rest entries, one per chain of v's rest
starts, which are thin at v: 5 w^2 N in all. Its other entries, and the
U, R and P nodes, are the start-keyed value's less its R entries. So
they are O(w^2 N) by Theorem N's proof. A one-entry content
(z, R(z, x5)) is shared by every y2 above z. Such contents are 2-paths
z, x4, x5 joined thin at x4, at most w per tuple into x4. Take a chain c
of R3 and a chain e of R4. The pairs (z, x5), with z after y2 and x5
reached through c and e's thin tuples, form a chain by Lemma P. By
Lemma A they are at most their z plus their x5, less one. So over the
x5, the pairs beyond the first number less than their z. Summed over the
w^2 pairs (c, e), that is at most w^2 out-degree(y2).
Measured (`multi_base_hexagon_probe.py orest`), the opposite-rest value
is below the start-keyed value on every structured family with a rest
class, by 0.014 to 0.36 W^2 N. It is equal to it where there is none. It
is the cheapest of all the values on staggered closers at w = 4 with
K = 4 (0.098 W^2 N). On R8's family it is 0.371, 0.236, 0.169 and
0.131 W^2 N for w = 2 to 5, against the start-keyed 0.509 to 0.407. On
random instances, chain unions and staircase unions with hubs, it is
above the start-keyed value by 0.004 to 0.24 W^2 N. This is because of
its B nodes (`multi_base_hexagon_probe.py bscan`). Over 512 values these
grow with w, from 0.012 to 0.28 W^2 N for w = 2 to 7. At w = 4 they fall
as the domain grows: 0.095, 0.082 and 0.057 over 512, 1024 and 2048
values. First contents account for them, and versions add at most 5 per
cent.

Corollary R (one chain into the meeting values). Suppose no forward
two-step value reaches the meeting values of one rest start through two
chains of R2. Then the opposite-rest value's first contents are
O(w^2 N).
Proof. Theorem Q leaves the distinct B contents. Under the condition
each is reached through one chain of R2, which is the third bounded
class of O5: at most 3 w^2 N.
Measured (`multi_base_hexagon_probe.py bsplit`), every structured family
meets the condition. Only the random instances break it.

Theorem V (per-pair keyed value). A rest pair (z, x5) is a meeting value
z joined to a rest start x5 through an x4 joined thin at x4. In the
instance, let H(z, x5) be the values holding x5 as a rest start that
reach z. Let Y(z, x5) be the two-step values through which they reach
it. Let S(z, x5) be the joining x4 whose tuple from z is fat at x4. Key
the pair opposite-wise when |Y| (1 + |S|) < |H|, and start-wise
otherwise. The value uses the start-keyed value, with the start-wise
pairs' R entries in U(z). It uses the opposite-rest value's G entries and
B nodes for the opposite-wise pairs. Each B(y2, x5) is stored as lists
ordered by when their entries die:
- F before z's turn: the entries (z, R_F(z, x5)). R_F is the x4 of
  R(z, x5) whose tuple from z is thin at x4 or whose turn comes after
  x5's. Each entry is present until z's turn, or y2's if (y2, z) is fat
  at y2.
- F after z's turn: the entries of processed z. Each is born at z's
  turn and leaves at y2's turn if (y2, z) is fat at y2. They are stored
  as two stacks, thin and fat at y2, in birth order.
- S: a cell (z, x4) for each other x4. It is present until x4's turn,
  z's if a tuple through z is fat at z, and y2's if (y2, z) is fat at
  y2.
The value is O(w^2 N): at most 59 w^2 N + 18 w N for each of its two
sides, the backward rest starts and their mirror. So O4 is true.
Proof. A tuple is live at time t unless an end at which it is fat was
processed before t. So each entry above is present over a window of
time that the order fixes. Before x5's turn, R_F changes only at z's
turn. In a list ordered by death, the entries present at t are those
whose bound is at least t, a suffix. In a stack they are those born
before t, its top. So the lists contain every version with one cell per
entry, and B at each use is one node over at most four heads. The lists
together contain exactly B(y2, x5)'s live paths.
A value z has at most two out-tuples per chain that are fat at their
second value. An x4 strictly inside z's out-run has z as its only
in-neighbor in that chain (Lemma B), so (z, x4) is thin at x4. So z has
at most 2w such x4, each joined thin to at most w rest starts, and the
sum of |S(z, x5)| over x5 is at most 2 w^2. The S cells, one per R2
tuple into z and such pair (x4, x5), number at most 2 w^2 N.
The F cells are at most two per (y2, z) with y2 in Y(z, x5), and the
start-wise R entries one per holder in H(z, x5). An opposite-wise pair
has |Y| < |H|, so it pays at most 2 min(|H|, |Y|). A start-wise pair
has |H| <= |Y| + |Y| |S|, so it pays at most min(|H|, |Y|) + |Y| |S|.
Fix the domain of z. Through one chain of R3 and the thin tuples of one
chain of R4, the pairs reached form a chain (Lemma P), so w^2 chains
cover the pairs reached thin. |H| is at most x5's out-degree in R5 and
|Y| at most z's in-degree in R2. So Lemma A weighted by layers bounds
the sum of min(|H|, |Y|) by w^2 (|R2| + |R5|), 2 w^2 N over the six
domains. The sum of |Y| |S| is at most 2 w^2 times z's in-degree,
summed over z: 2 w^2 N. So the rest class costs at most 8 w^2 N.
The B nodes' uses are at most one per value, forward two-step value
and rest start, which Theorem Q's count bounds by 5 w^2 N. Each use
pays a G entry and a B node of at most four heads. The R_F nodes have
two contents per pair, each within the pair's first content, so
O(w N) (Theorem N). The rest is Theorem N's bounded parts,
26 w^2 N + 16 w N. The mirror is the same on the relations read
backward. With the all-thin remainder, at most w^2 N paths
(Corollary H), every instance has a value of size O(w^2 N).
For any keying of the rest pairs, each node of the value stands for a
set of partial paths built by disjoint unions and products, so the
roots over every value are exactly the hexagons, each once
(machine-checked).
Measured (`multi_base_hexagon_probe.py perpair`, `startkey_value` with
a `PairKeying` whose `death` is set), the value contains every hexagon,
and every version passes the suffix check. That is true on:

- the route's 23 families;
- the case-(c) bands and clones;
- R8's subsets for w = 2 to 5;
- R9's clusters for w = 3 to 5;
- the closers for w = 2 to 4;
- R16's shift lattice (w = 3 to 6 at n = 256, and n = 128 to 1024 at
  w = 4).

It is at most 3.80 W^2 N, on bands at w = 2, through the joint value's
parts, which Theorem N bounds. On the refuting families it falls as w
grows on R8, R9 and the closers, and does not rise on R16:
- R8's subsets: 0.415, 0.275, 0.198 and 0.152 W^2 N;
- the closers: 0.424, 0.273 and 0.191;
- R9's clusters: 0.490, 0.353 and 0.296;
- R16 at n = 256: 2.12, 1.45, 1.63 and 1.04 for w = 3 to 6;
- R16 regrown at w = 4: 1.37, 1.45, 1.50 and 1.52 for n = 128 to 1024,
  leveling.

Stored as flat contents, the B nodes cost at most 0.12 W^2 N less on
these families, where their versions rarely cascade, but bound nothing.

Theorem W (counting at w^2). The fat-thin order counts the hexagons in
O(w^2 N) steps, at most 6 N + 22 w N + 56 w^2 N, with lookups by hashing
(a log N factor with sorted arrays). At v, let g(y2) count v's live
paths v, y1, y2 whose first tuple is fat at v, and f(z) the paths on to
each meeting value z. The fat-forward product is a sum over v's live
backward 2-paths x4 -> x5 -> v of f over the live in-tuples (z, x4)
that the 2-path reads:
- Outside the rest class, every live in-tuple of x4 is read. If x5 is
  fat at v, x4 lies behind a fat backward start, and Lemma F bounds the
  reads by 4 w^2 N. If (x4, x5) is fat at x4, x4 is an end of an in-run
  of x5, so x5 has at most 2w such x4. Those x4 are unprocessed, so
  each has degree at most d(v), and the reads total 4 w^2 N
  (Theorem L's charge). If (x5, v) is thin at x5 and (x4, x5) thin at
  x4, each tuple into x4 is read at most w^2 times, w^2 N in all.
- A rest 2-path has x5 thin at v and fat at x5, and (x4, x5) thin at x4.
  It reads only the at most w in-tuples of x4 that are thin at x4: at
  most w times Lemma D's 5 w N backward 2-paths.
- Its in-tuples fat at x4 are summed once for all values. Each S path
  y2, z, x4, x5 ((z, x4) fat at x4, (x4, x5) thin at x4) dies at a turn
  the order fixes. So the live S paths of (y2, x5) at v's turn are a
  suffix of their list ordered by death. The value adds g(y2) times
  that suffix's length for each forward two-step value y2 and rest
  start x5, and a pointer that only moves forward reads the length.
  The lists contain at most 2 w^2 N paths (Theorem V's fat heads). The
  reads are at most one per two-step value and thin backward start,
  5 w^2 N by Theorem Q's count.
The forward side costs Lemma D's 2-paths and Lemma E's 4 w^2 N meeting
edges. So one product is at most 2 N + 10 w N + 27 w^2 N. The
thin-forward product is the same on the relations read backward, with
its backward starts thin at v. The all-thin remainder's paths are at
most N + w N + w^2 N each way.
Measured (`multi_base_hexagon_w2count.py`), the count equals the closed
walks on all 36 families run. These are the route's families, R8's
subsets, R9's clusters, the closers, the tight family up to w = 5, and
bands and chain unions at w = 2, 4 and 8. The work falls with w:
- the tight family: 0.62, 0.42, 0.33 and 0.28 W^2 N for w = 2 to 5,
  where the Fenwick counter's work rises, 0.93 and 1.63 W^2 N at w = 2
  and 3;
- bands: 3.82, 2.21 and 1.22 at w = 2, 4 and 8;
- chain unions: 4.0, 3.37 and 2.86;
- the refuting families: at most 0.94.
The largest is 5.1 W^2 N, the spike at W = 1, where W^2 N is N, and the
terms linear in N account for it.

Corollary W1 (the x4-joined value). Make the counter's numbers nodes.
At each value and product:
- a node G(y2) contains the first steps into each forward two-step value;
- a node F(z) contains the G(y2) behind each meeting value;
- a node X(x4) contains the F(z) behind the in-tuples a backward 2-path
  reads;
- a root contains a product for each backward 2-path and one for each S
  read. An S read points at the cell its pointer has reached in the
  shared list of (y2, x5). The lists are stored as cells that share
  their suffixes.

Each entry is one step of the counter, and each node has at least one
entry. So the value is at most three times Theorem W's work: a value of
size O(w^2 N), at most 18 N + 66 w N + 168 w^2 N (machine-checked),
built in O(w^2 N) time. It needs no keying. Joined at x4, a rest 2-path
reads at most w in-tuples thin at x4, the part Theorem V keys pair by
pair. Each node stands for a set of partial paths, built from its
children's by disjoint unions and products. So a hexagon lies in exactly
one entry at every node it passes. The roots over all values and both
products, with the all-thin remainder's, are the hexagons, each once
(machine-checked).
Measured (`multi_base_hexagon_w2count.py value`), it contains every hexagon
on the 36 families. Against W^2 N it falls as w grows on every
structured family:
- the tight family: 0.38, 0.23, 0.15 and 0.11 for w = 2 to 5;
- R8's subsets: 0.41, 0.26 and 0.18;
- R9's clusters: 0.26, 0.14 and 0.09;
- the closers: 0.43, 0.28 and 0.19;
- bands: 4.09, 2.44 and 1.34 at w = 2, 4 and 8.
On random chain unions over 1024 values it is 2.41, 2.53 and 3.09 at
w = 2, 4 and 8, while the counter's work there falls (4.0, 3.37 and
2.86). Regrown at w = 8 it stays level: 2.96, 3.09 and 2.97 over 512,
1024 and 2048 values. The proof bounds it either way. It is near Theorem V's value:
0.23 against 0.21 on the tight family at w = 3, and 4.09 against 3.80
on bands at w = 2.

Checkers. The values are measured by the Python checkers in
`tools/multi_base`. For instances past their reach,
`crates/multi-base-hexagon` ports fat-thin, joint and the start-keyed
family, with the greedy chain cover, the widths and the closed walks.
The start-keyed family here is start-keyed and its trie, opposite-rest
whole, split and split trie, joint keying, and keyed per value. The
Python values break ties of degree in CPython's set order. With
`multi_base_frontier.CANONICAL_TIES` set, they break them by
(domain, value), as the port does. Then on every family below 60 000
tuples, the two agree exactly on every value's size and hexagons, the
widths and the closed walks (`multi_base_hexagon_probe.py rustcheck`).
These families are the route's fixed families, R9's at w = 3 and 4, and
R16's plain and staggered. The port is 10 to 20 times faster. A number here is the Python checkers', with their own ties,
unless it is said to come from the port.

Refuted, each by an exact family:
- R1, meeting values O(w N). The hub grid has 0.06 to 0.08 w^2 N. With
  one group, it has exactly w^2 (2 w^4 + 2 w^2 - 2 w + 2), against
  N = w^2 (20 w^2 - 8 w + 12) at W = w + 1 chains. That is between
  W^2 N / 18 and W^2 N / 10 for w >= 2.
- R2, heavy predecessors weighted by their value's degree O(w^2 N): the
  spike at width 1 has weighted sum d (2 d^2 + 3) against
  N = 8 d^2 + 2 d + 3, which grows as N^1.5.
- R3, fat-thin within w^2: Proposition J.
- R4, the split value in increasing degree: on the fan-in hub with K = D
  each of K values lists D values, at least K D.
- R5, each high wedge's product O(W L): one hub wedge costs 42.8 W L.
- R6, the near-end split in increasing in-degree O(f(w) N). Take the
  fan-in hub whose values each have two targets in one run. Every value
  splits before the hub, and lists the hub's D in-neighbors. That is at
  least 2 K D against N = 17 K: 1.5 to 8.1 W^2 N for K = D = 32 to 256 at
  W = 2.
- R7, the near-end split O(w^2 N) in either order. Take the tight family
  with 4 (w + 1) private hexagons per alpha. Increasing order splits every
  alpha before x5 = 0, and each lists all w^3 L backward meeting edges.
  That is at least 2 w^9 against N = 2 w^6 + 3 w^5 + 26 w^4 + 26 w^3 (1.8
  to 5.7 W^2 N for w = 3 to 6). With the default private hexagons,
  decreasing order splits the alphas first and equals fat-thin,
  Proposition J.
- R8, O2 as first stated: the start-keyed value's R entries beyond the
  first in distinct U contents O(w^2 N). The subset family
  (`multi_base_hexagon_startkey.py subsets`) is the closers family with
  closer j feeding alpha v only when bit j of (v mod (2^w - 1)) + 1 is
  set. Its w sentinel alphas M + k each take closer w - 1 - k alone.
  Their tuples are pairwise incomparable, so a chain cover needs w chains
  for them. The cover has one chain per closer (Lean `SubsetFamily`,
  `sentinels_incomparable`, `ch_chain`). In any order non-increasing in
  degree the alphas come first (`deg_lt`). Each alpha's rest starts are
  exactly its closers (`restStarts_alpha`), and every other value has at
  most one (`restStarts_le`). So the count is |Z| times the sum, over the
  alphas' distinct closer sets, of their sizes less one (`extra_eq`).
  With M ≥ 2^w - 1 alphas, every meeting value z has one U content per
  nonempty subset. The count is exactly |Z| (w 2^(w-1) - 2^w + 1), with
  |Z| = 2 w^5 (`subset_extra_eq`). The default M = w^3 meets
  M ≥ 2^w - 1 exactly for w ≤ 9 (`pow_le_cube`, `cube_lt_pow`). The
  counts are 64, 2430, 34816 and 306250 for w = 2 to 5. That is against
  N = 1080, 9903, 51433 and 188861, or 0.0066, 0.015, 0.027 and
  0.045 W^2 N (`subset_default`, `subset_default_values`,
  `subset_default_N`, `subset_default_ratios`). Now put M = w^3 alphas on
  distinct subsets of size ceil(w/2). This is possible from w = 14 (Lean
  `cube_le_choose_half`, `exists_half`), but not at w = 12 or 13
  (`choose_half_lt_twelve`, `choose_half_lt_thirteen`). The same count is
  then 2 w^8 (ceil(w/2) - 1) (`half_extra_eq`), against
  N = 11 w^6 + 3 w^5 + 9 w^4 + w^3 ceil(w/2) + 13 w^3 - w^2 + 13 w
  (`half_card_N`). That is about (w/11) W^2 N: over w W^2 N it tends to
  1/11 (`tendsto_half_ratio`). The cheapest value there is two-phase,
  falling from 0.33 to 0.081 W^2 N.
- R9, O5: the opposite-rest value's distinct B contents O(w^2 N). The
  cluster family (`multi_base_hexagon_probe.py cluster`) has w segments
  of two-step values, one per set of two or more of w chains in each.
  Each meets the segment's meeting value in every chain of the set. Its
  w^2 values reach them all through a band of 2 (w - 1) values y1. The
  value y1 k reaches the (k mod 2 (w - 1))-th of 2 (w - 1) equal blocks, so each y1
  serves up to 2 (w - 1) values. Each value is padded above every y1 and
  meeting value in degree. It has w private rest starts, each with one x4
  per chain of R2, joined thin at x4 and taking that chain's w meeting
  values. Every value then has every set of every segment as a B content
  at each of its rest starts, all single-value cuts. The count is exactly
  w^4 (w 2^(w-1) - w), in any order non-increasing in degree, from w = 3
  on (Lean `ClusterFamily`, `bEntries_eq` for g holders,
  g w^2 (w 2^(w-1) - w), and `bEntries_default`). No other value produces
  a B content. The count is one per hexagon of the family
  (`ClusterHexagons`, `card_hexagons`, `card_hexagons_eq_bEntries`): 729,
  7168, 46875, 241056, 1058841 and 4161536 for w = 3 to 8
  (`default_values`), or 0.117, 0.162, 0.226, 0.321, 0.462 and
  0.668 W^2 N.

  Counted from the construction (`multi_base_hexagon_probe.py
  clustercount`; Lean `card_N`, with the values `default_N` and the
  ratios `default_ratios`), N is about w^2 (3 2^(w-1) + 2 w^3). Their
  ratio tends to 1 (Lean `ClusterLimits`, `tendsto_N`). The count is
  1.35 W^2 N at w = 10, 3.58 at w = 14 and 6.21 at w = 20. It levels
  toward W^3 N / 3 (`tendsto_count`, `tendsto_hexagons`): order w^3 N,
  the bound w^3 d(v) per value of O5. The opposite-rest value rises from
  0.63 to 1.95 W^2 N for w = 3 to 8. The start-keyed value stays between
  0.28 and 0.49. The cheapest value is fat-thin: 0.31, 0.19, 0.15, 0.13
  and 0.13 W^2 N for w = 3 to 7.

  Values add over a disjoint union. So a route that takes one value per
  instance must find one cheap on both R8's family and this one.
  Two-phase is: 0.72, 0.45, 0.30 and 0.21 W^2 N here for w = 3 to 6,
  against 0.33 to 0.081 on R8's, where fat-thin rises from 0.85 to 1.50.

  Now split by chain under a trie over the chains, instead of a flat top
  ('opposite-rest split tree', `startkey_value` mode 'opposite2tree', the
  trie `rest_tree`). Then the B contents of one segment and rest start
  share their sub-tries. Each chain's cut there is fixed, so all
  2^w - w - 1 sets of two or more chains cost exactly one internal node
  each (Lean `trie_nodes`): 5 per node, against 1 + 2 |S| for a B node.
  Counted from the construction (`clustercount`; Lean `cost_values`,
  `cost_ratios`), the B nodes cost 0.29, 0.53, 1.50, 2.96, 7.67, 13.0 and
  18.4 W^2 N for w = 3, 5, 8, 10, 14, 20 and 28. That is order w^3 N:
  w^4 ((w + 1) 2^w - 3 w - 1) in all (`sum_choose_weighted`,
  `bnodeR_eq`), tending to (2/3) W^3 N (`tendsto_bnodes`). The split
  trie's chain nodes and internal nodes cost 0.38, 0.44, 0.83, 1.34,
  2.56, 3.11 and 3.18. That is w^4 (5 2^w - 2 w - 5) in all
  (`trieR_eq`), leveling toward (10/3) W^2 N (`tendsto_trie`). Built at
  w = 3 to 6, it costs 0.724, 0.690, 0.739 and 0.852 W^2 N in all. The
  flat split costs 0.750, 0.753, 0.869 and 1.092, and opposite-rest
  0.633, 0.683, 0.824 and 1.061. A segment of sparse unrelated chain sets
  would share nothing, so the trie closes R9's family, not O5.

  In the port (`multi_base_hexagon_probe.py rustcluster`) at w = 6, 7, 8
  and 10, opposite-rest costs 1.06, 1.43, 1.95 and 3.66 W^2 N. Its split
  trie costs 0.85, 1.03, 1.29 and 2.05, and fat-thin 0.13 to 0.20. The
  value keyed per value costs 0.25, 0.27, 0.31 and 0.44, taking joint.
  Joint's G nodes, about w^2 2^w entries per value against about
  3 2^(w-1) + 2 w^3 tuples per value, level toward (2/3) W^2 N
  (`gholder_eq`, `tendsto_gnodes`). At w = 12 (N = 1 477 288 by
  `default_N`, 509 359 104 hexagons by `hexagons_12`), the port prices
  the split trie at 2.99 W^2 N, and fat-thin at 0.27. It prices
  start-keyed at 0.60, its trie at 0.60, and the value keyed per value,
  with or without tries, at 0.59, taking joint (0.59). That is against
  2.39 W^2 N of B entries by the construction (`default_ratios`).
- R10, O1 as first stated: the wedge phase's useful two-step states
  O(w N). The closed walker family (`multi_base_hexagon_probe.py
  wclosed`) is Theorem K's walker family with every two-step state
  closed. Each value y2 of a y1's run in chain c goes to a meeting value
  of its own. Each meeting value of a block goes to the block's x4, and
  the x4 to the first value of every walker's in-run. Dead-end sentinel
  tuples ahead of each block in R0, and of the first y1 in R1, keep the
  chain cover on its columns. Every walker wedge stays the highest
  (local degree 2 w^2 + 4 w + 1, against 2 w^2 + 4 w at y1 and 2 w^2 at
  x4). It finds all w (w^2 + 4 w) two-step states of its y1 useful. With
  four blocks that is exactly 4 w^3 (w (w^2 + 4 w) + 1) useful states,
  against N = 16 w^4 + 52 w^3 + 8 w^2 + 5 w. This is checked at w = 2 to
  8 (800 to 1574912): 0.56, 0.83, 1.09, 1.35, 1.61, 1.87 and 2.12 W N,
  growing as w / 4. Each has one third step, so the third steps stay near
  W^2 N / 4 (0.29 to 0.27). The meeting states are 0.045 to 0.022 W N.
  The two-phase value falls from 1.38 to 0.93 W^2 N. The cheapest value,
  start-keyed to w = 4 and joint after, falls from 0.52 to 0.046.
- R11, O1 as restated after R10: the wedge phase's third steps
  O(w^2 N). The fanned walker family (`multi_base_hexagon_probe.py
  wfan`) has one block of k walkers sharing w values y1. Each y1 has an
  out-run of r_u in each of w chains. Every value y2 of those runs takes
  one meeting value in each of w chains c'. Each meeting value takes r_z
  consecutive y2, and goes to x4(c'). Each x4 goes to the first value of
  every walker's in-run. Walkers' in-runs of k + r_u + 1 make their
  wedges the highest when r_z >= w^2 and r_z divides r_u. Each walker
  wedge then has w r_u useful states, with w third steps apiece. Every
  walker walks the same ones: exactly k w^3 r_u (1 + 1 / r_z) third steps
  (Lean `FanExact.lean`, r_u = p r_z: `third_walker_eq`,
  `third_in_order_eq`). With r_u = k and r_z = w^2, that is
  (w^3 + w) k^2 against N = 2 k^2 + k (w^3 + w^2 + 3 w + 1) + 2 w. The
  last 2 w are the probe's sentinels (Lean `doc_third`, `doc_N`, its
  cover stated directly). This is checked at (w, k) = (2, 16), (2, 64),
  (3, 81), (4, 128), (5, 125) and (6, 216): 0.78, 1.09, 1.30, 1.56, 1.56
  and 1.90 W^2 N. It tends to (w + 1/w) W^2 N / 2 as k grows (Lean
  `tendsto_doc`). It is near w / 3 at k = w^3 (Lean `near_third_at_cube`:
  between w / 3 - 1/9 and w / 3). So the wedge phase as built is not
  O(w^2 N): its third steps reach order w^3 N. Its meeting states stay
  small, 0.44 and 0.39 W N at w = 2 and 3. This is because x4 meets every
  walker, so R4's width allows w of them per block, and each takes fewer
  meeting values than a walker's local degree. The two-phase value is
  2.8 to 4.2 W^2 N there. Joint, the cheapest, falls from 0.76 to 0.090.
- R12, O1's meeting states O(w N). The merged walker family
  (`multi_base_hexagon_probe.py wmerged`) is R11's with every y1
  reaching the same meeting values. The w r_u values y2 of y1 b go one to
  one onto w r_u meeting values in chain b of R2. So each meeting value
  takes one y2 from every y1, and meeting value s goes to x4(s // r_u).
  Every walker wedge then meets all of them: exactly k w^2 r_u meeting
  states (Lean `MergedExact.lean`, once w <= k + r_u:
  `meetVals_walker_eq`, `meet_in_order_eq`). That is against
  N = 2 w + 2 k w + 2 w^2 r_u + w r_u + k^2 + k r_u + k, the first 2 w
  the probe's sentinels (Lean `card_N`, its cover stated directly). This
  is checked at (w, k = r_u) = (2, 16), (3, 27), (4, 64) and (5, 125):
  0.68, 0.99, 1.48 and 1.98 W N, toward w W N / 2 (Lean `doc_N`,
  `tendsto_doc`). Its products equal its meeting states (Lean
  `card_products_walker`). Its third steps stay below W^2 N (0.66 to
  0.79; Lean `third_walker_le`, at most 2 w r_u per walker wedge,
  `third_lt_doc`). So the wedge phase there is not past w^2: two-phase is
  3.8 to 4.3 W^2 N, shared states 2.3 to 2.7, and joint, the cheapest,
  0.77 to 0.13.
- R13, the shared wedge phase's references O(w^2 N) when each meeting
  state is referenced on its own. The entered walker family
  (`multi_base_hexagon_probe.py wentered`) is R12's, with every meeting
  value entered by up to w chains of R2 from each y1's values:
  - Each y1 b has n values y2, one per time t in [b n / w, b n / w + n).
  - Chain c of R1 contains b's window of n / w times, starting at
    (b + c) n / w. Within a time, the y2 run in falling b, which keeps
    the cover on these chains.
  - The y2 at time t goes to the meeting value t - 2i in chain i of R2,
    for i < w. So R2's chains are diagonals, with one y2 per active y1 at
    each step.
  - The meeting values split into w blocks of consecutive values, one per
    x4, B = ceil((2 w - 1) n / w^2) to a block. Each x4 reaches every
    walker's first in-run value, its in-run k + B + 1.

  Every walker wedge then meets each value of its y1's times by up to w
  chains. That is exactly k (w n + 2 (w - 1)^2) meeting values and
  k w (w n - w + 1) meeting states (Lean, once w^2 <= k and n >= 2 w^2:
  `meetVals_in_order`, `MV_eq`, `needF_in_order`, `needF_eq`). It is
  against N = 2 w + 2 k w + w n + w^2 n - w (w - 1) +
  (2 w - 1) n / w + k (k + B + 1). The first 2 w are the probe's
  sentinels (Lean `card_N`, its cover stated directly).

  Take k = 2 w^3 and n = w^4, so
  N = 2 w + 9 w^6 - w^5 + 6 w^4 + w^3 - w^2 + w (Lean `doc_N`). Checked
  at w = 2 to 5 (N = 650 to 141365), the values are 0.42, 0.66, 0.89 and
  1.12 W N, near 2 W^2 N / 9. The states are 0.76, 1.91, 3.49 and
  5.52 W N, toward 2 w W^2 N / 9 (Lean `tendsto_values_doc`,
  `tendsto_states_doc`). So the states summed are of order w^3 N, w times
  the values (`tendsto_states_values_doc`), and never more
  (`states_le_values`).

  The shared values that reference each state on its own grow with them.
  Shared states are 2.73, 3.72, 4.80 and 5.90 W^2 N, shared merged 2.04,
  2.06, 2.20 and 2.38, and continuations 2.22, 2.15, 2.25 and 2.41. Store
  a half's two or more states at one meeting value as one node, keyed by
  the head and their contents ('two-phase shared values', hybrid_value
  group_values). Then they fall instead: 1.89, 1.66, 1.56 and 1.50, and
  with continuations 2.07, 1.75, 1.61 and 1.53. On the 25 fixed families,
  that storage costs at most 0.007 W^2 N more than shared merged (the fan
  and the chain union at w = 2). It changes none of the route's choices.
  Joint, the cheapest, falls from 0.74 to 0.12.

  Regrown at fixed width, with twice the walkers and times (k = 4 w^3,
  n = 2 w^4), the states rise toward w^3 W N / (4 w - 1). That is their
  limit as k grows with n = w k / 2 (Lean `tendsto_states_regrown`; 2.45
  and 4.27 W N at w = 3 and 4). They are 2.15 and 3.84 W N at w = 3 and
  4, with shared states at 4.17 and 5.27 W^2 N, and shared merged at 2.28
  and 2.40. Shared values rises to 1.81 and 1.69 there, still falling
  with w. At fixed w the values summed tend to w W^2 N / (4 w - 1)
  (`tendsto_values_regrown`).
- R14, O1's core: the meeting values summed over the high wedges
  O(w^2 N). The conveyor walker family (`multi_base_hexagon_probe.py
  wconveyor`) has k walkers. Each has an in-run of P = r + k + w values,
  whose first value takes every one of w backward hubs. Each walker has
  one tuple to each of w values y1, one chain per y1. Every y1 feeds
  every one of w values y2. In chain i of R2, y2 m has the block m + i w
  of r meeting values, so the y2 tile all w^2 blocks. The first
  T = w (w + 1) / 2 blocks go to the backward hubs in the order
  0 | 1, 0 | 2, 1, 0 | ... | w - 1, ..., 0. The cover then moves each
  chain up one hub per round. Hub j takes w - j runs of r from different
  chains, never one run of (w - j) r. So every wedge but the walkers'
  stays below r + k + w. Each of the k w walker wedges meets all T r
  values and no others. That is exactly k w^2 (w + 1) r / 2 meeting
  values summed, one hexagon each (Lean `meet_in_order_eq`,
  `meetVals_sub`, `hexagons_eq`, `card_hexagons_eq_meet`). It is against
  N = k (r + k + w) + (w^2 + T) r + 2 w k + w^2 + 2 w, the last 2 w the
  probe's sentinels (Lean `card_N`). With k = r = 32 (w - 1), checked at
  w = 2 to 5, they are 0.62, 0.84, 1.04 and 1.23 W^2 N. Regrown at w = 3
  and 4 with k = r doubled, they are 0.91 and 1.14. They tend to
  (w + 1) W^2 N / 4 as k = r grows at fixed w (Lean `tendsto_meet`). So
  the sum is of order w^3 N. Once k > w, a wedge's popular meeting values
  reach (w + 1) r / (2 (r + k + w + 1)) times W L (Lean
  `popular_in_order`, `popular_ratio`): 0.72, 0.97, 1.22 and 1.47. That
  is past the bound O1's reduction needs, since no constant C keeps them
  below C W L (`popular_unbounded`). Every wedge phase that pays a
  product per wedge and meeting value grows with it: two-phase 5.9, 7.3,
  8.8 and 10.2 W^2 N, and shared values 4.5, 5.5, 6.6 and 7.7. Joint is
  the cheapest, 0.53, 0.036, 0.022 and 0.014 W^2 N. The walkers' forward
  tuples are thin and their in-runs fat. So joint takes their products as
  thin forward against fat backward, and keys its shared nodes by the
  forward frontier, which every walker shares.
- R15, the backward-keyed wedge phase with nodes keyed by the forward
  head O(w^2 N). This is R14's family with private first steps
  (`multi_base_hexagon_probe.py wconveyorp`). Walker i has its own w
  values y1, each feeding all w values y2, so no two walker wedges share
  a head. Setting k = r / w keeps the y2's in-runs of k w below the
  walkers. The meeting values summed are exactly k w^2 (w + 1) r / 2
  again. They are 0.54, 0.67, 0.74 and 0.77 W^2 N for w = 2 to 5
  (r = 32 (w - 1)), and 0.80 regrown at w = 3, toward (w + 1) / 4. 'Two-phase keyed
  backward' pays them per head: 3.13, 3.51, 3.78 and 3.90 W^2 N, and 4.21
  regrown at w = 3, tracking that sum. Joint is the cheapest, 0.098 to
  0.029. The two-step values have degree k w + w r, above the walkers'
  k w + r + 2 w + 1. So joint processes them first, and anchors the
  products there, before any walker is queried.
- R16, O3: the two-phase value's fat-thin phase O(w^2 N). The shift
  lattice (`multi_base_hexagon_probe.py shiftlattice`) slides a window at
  every step:
  - Holder i runs fat into the blocks i to i + w - 1 of two first steps,
    one chain each. Block k joins the hubs k + c w. So holder i reaches
    the w^2 hubs i to i + w^2 - 1, and is a middle value of each
    (Lemma E).
  - In chain c, hub m has the 3w - 3 meeting values of base m - c w^2. So
    each meeting value has w hubs w^2 apart, and w^3 consecutive holders
    reach it.
  - Base b joins one x4 in each of the runs J(b) to J(b) + w - 1 of w x4,
    J(b) = floor((b - w^2 + 1) / w). Run j joins the rest starts
    j + e w. Rest start k feeds the holder runs k to k + w - 1 of w
    holders. So run j leads back to the holders j w to j w + w^3 - 1.
    Most meeting values a holder reaches enter its backward frontier
    through all w of their x4.

  Every run on a hexagon is short, so the wedge phase takes only boundary
  hexagons (0.054 to 0.015 W^2 N). Each holder is padded past every other
  degree by one run of private first steps, so the holders are processed
  first. At n = 4 w^3 holders the fat-thin phase costs 5.77, 8.09, 10.91
  and 14.63 W^2 N for w = 3 to 6. Regrown to 2n at w = 3 and 4, it costs
  6.09 and 8.50. The padding run is a high wedge, so every holder is
  mixed. The low pass splits its products by chain pair, pricing each
  meeting value once per in-chain. Group the in-chains that allow the
  same out-chains into one product (`hybrid_value` with group_pairs,
  'two-phase grouped' in the route). This contains the same hexagons, and
  costs 2.40, 2.80, 3.65 and 3.50 W^2 N for w = 3 to 6 (2.52 and 2.93
  regrown). That is near the fat-thin value's 2.47, 2.84, 3.68 and 3.52,
  and one term inside both grows. Each interior holder has w^3 heavy x4
  behind its rest starts (w rest starts of in-degree w^2). Each receives
  about 3 w^2 - 3 w of its meeting values. So Theorem G's w D d(v) term
  is attained with D = w^2, and every wedge on a hexagon low
  (`hexagon_wedges_low_4W`). That is about 3 w^5 backward meeting edges
  per holder, against about 9 w^2 tuples. In Lean, `ShiftFatThin.lean`
  proves at least a fifth of w D d(v) per holder from w = 3, with
  3 w - 3 meeting values per base and chain (`wDd_attained`).

  Measured, the backward meeting edges into heavy x4 are 0.64, 0.94, 1.24
  and 1.54 W^2 N for w = 3 to 6, a rise of 0.30 per unit of w. They are
  0.66 and 0.98 regrown at w = 3 and 4. Below w of about 7, the terms per
  meeting value, of order w^2 N, outweigh them. The heavy (holder,
  meeting value) pairs number 0.00, 0.92 and 1.30 W N for w = 3 to 5
  (`shiftlattice ... pairs`). So they are not O(w N) among low-wedge
  pairs either. Joint and the value keyed per value are the route's
  cheapest: 0.874, 0.782, 1.151 and 0.706, and 0.867, 0.778, 1.149 and
  0.705 W^2 N for w = 3 to 6 (`shiftlattice ... keyed`). Joint's U nodes,
  its largest part, stay between 0.52 and 0.57 W^2 N at every width and
  regrown. This is because the holders of one run share their rest
  starts, and so their U contents. The rise at w = 5 is a mirror product
  the cover makes there (0.28 W^2 N). So this family leaves O4 as it was.
  The start-keyed value grows: 2.36, 2.91 and 3.89 W^2 N for w = 3 to 5,
  and 2.47 and 3.03 regrown at w = 3 and 4.

  Staggered (`shiftlattice ... stagger`), holder r w + s holds the rest
  starts r + a + [s >= w - a], one per chain a. So the holders of one run
  each miss a different start. Run j joins the rest starts j + e (w + 1),
  and J(b) = floor(b / w), which keeps run j leading back to w^3 + w^2
  consecutive holders. Every holder's U contents are then its own: about
  w entries for each of its 3 w^4 meeting values, against about 9 w^2
  tuples per holder. So joint's U nodes come to about w / 3 W^2 N: 0.90,
  1.36, 1.88 and 2.41 for w = 3 to 6 (0.93 and 1.42 regrown at w = 3 and
  4). Joint comes to 1.54, 1.96, 2.59 and 3.00 W^2 N. Start-keyed rises
  to 1.73, 2.13, 2.73 and 3.12 (1.79 and 2.21 regrown). The opposite-rest
  value keys its B nodes by two-step value and rest start, so every
  holder of a hub shares them: 0.447, 0.327, 0.390 and 0.221 W^2 N. The
  value keyed per value equals it. In the port at w = 7 and 8
  (`multi_base_hexagon_probe.py rustshift`), joint is 3.56 and 4.20, and
  start-keyed 3.67 and 4.30. Opposite-rest and the value keyed per value
  are 0.192 and 0.236 W^2 N.
- R17, the joint value O(w^2 N). Take R8's family (built as
  `subset_pairs_instance` in `multi_base_hexagon_probe.py`). The joint
  value stores no rest start apart. So at alpha a, its U(z) contains each
  of z's 2 k values x4, with the node P(x4) of a's starts that x4
  reaches. That node is a's closer set: a different content for every
  alpha and meeting value. In any order non-increasing in degree, its
  distinct U contents have at least 2 k (2 k)^2 r M entries. That is
  more than C (2 k + 1)^2 N once k >= 12 C + 25 (Lean
  `joint_not_quadratic`). The staggered shift lattice above shows the
  same growth with no subsets (Lean `StaggeredShift.lean`, its
  `joint_not_quadratic`). The value keyed per value takes opposite-rest
  at every alpha there.

  Take values that have R8's rest starts and R9's at once
  (`multi_base_hexagon_probe.py bothkinds`, R8's alphas identified with
  R9's holders). The value keyed per value pays one family's excess at
  every value. It pays 98015 at k = 3: the 29477 and 41564 it pays on the
  two parts alone, plus R8's joint-over-opposite excess, 26827. Against
  W^2 N that is 0.108 and 0.078 at k = 2 and 3, falling. This family
  cannot show growth. In its cluster half, each block of two-step values
  is joined to every y1 of one residue, ceil((2^k + 4 k - 3) / (4 k - 2))
  of them, a complete bipartite block. Each lap of 4 k - 2 values y1 is
  one chain. So that half's R1 is exactly that wide (Lean
  `BipartiteWidth.lean`: a block is as wide as its smaller side in any
  order, `width_product_relabel`; `ClusterR1.width_bothKinds`). The widths
  are 2, 2, 3, 3 and 4 for k = 2 to 6, the widths measured for R1. They
  pass 2 k + 1 exactly from k = 10 on (`lt_t_iff`), and then grow as
  2^k / (4 k) (`t_rate`). R18 has both kinds within 4 k + 1 chains.
- R18, the value keyed per value O(w^2 N). At each value and side, that
  value prices start-keying, opposite-rest and joint keying against the
  nodes already shared, and uses the cheapest. So a refuting family must
  make all three dear at the same values.

  R9's cluster family stays within 2 k + 1 chains in R1. This is because
  its (2 k)^2 holders' bands span (2 k)^2 + 2 k values y1, 2 k + 1 laps.
  More holders in one copy add a lap per 2 k of them (Lean
  `ClusterLaps.lean`: `rel1_eq`, `laps_P0`, `width_rel1_le`,
  `width_rel1`, `laps_add`, `width_holders`). R8's count,
  (2 k)^2 r (k - 1) per alpha (`extra_ge`), is at most M / 2 times R3's
  (2 k)^3 r tuples. So it passes C W^2 N only with M > 2 C W^2
  (`count_le_half`, `count_needs_M_R8`).

  R18 (`multi_base_hexagon_probe.py mixedfamily`) has both. It has
  M = Q (2 l)^2 holders, holder a at a (2 l + 1) of X0. They are R8's
  alphas over k pairs of closers, each reaching R8's (2 k)^2 hubs of r
  meeting values. They are also the holders of Q disjoint copies of R9's
  cluster family over l pairs, (2 l)^2 holders to a copy, with one
  padding run past every other degree. R8's values lie below the copies'
  in X1 to X5. So R1 to R4 share chains, and the cover has 2 k + 2 l + 1.
  In any order non-increasing in degree the holders come first. So at a
  holder's turn, the shared nodes are those earlier holders made:
  - a start-keyed U content with rest entries comes only from
    start-keying, under its key;
  - a B content comes only from opposite-rest;
  - a U content without rest entries names in its P nodes only starts of
    the value that made it.

  At holder a, start-keying makes (2 k)^2 r U contents of k rest
  entries, keyed by a's closer set. Joint keying makes as many of 2 k
  entries naming that set. Opposite-rest makes (2 l)^2 2^l B contents of
  l entries, through a's private rest starts. No other holder takes all
  of a's closers, nor any of its private rest starts (Lean `owns_S`,
  `owns_Bc`). So each content is new, whatever the holders before a chose
  (`startNew_ge`, `jointNew_ge`, `oppNew_ge`), and the value adds at least
  the cheapest. With k = l, Q = k^2 and r = 2^k, that is
  (2 k)^2 2^k (2 k + 1) at each of 4 k^4 holders. It is more than
  C (4 k + 1)^2 N once k >= 24 C + 30 (Lean `mixed_not_quadratic`, the sum
  `mixedLB`).

  The checker on the family with its stated cover
  (`mixed_family_instance`; `startkey_value` takes covers) contains every
  hexagon under all four keyings. Its shared nodes stay above the bound:
  181404 against 67392 at k = 6, l = 3, Q = 1, r = 1. There, start-keying,
  opposite-rest and joint alone come to 189468, 181404 and 997740. The
  value keyed per rest start, which keys the closers and the private rest
  starts apart, costs 115308 there.
- R19, the value keyed per rest start O(w^2 N) (O6), and with it, a
  second time, the value keyed per value. Both choose at each value's
  turn by pricing against the nodes already shared. Each choice costs at
  most what joint keying would add there. The per-value choice is the
  cheapest of the three uniform keyings. The per-rest-start one starts
  from it and accepts only cheaper keyings. R19
  (`multi_base_hexagon_probe.py lockin`) makes opposite-rest the cheap
  keying overall, and dear for whichever alpha keys first. Its 2^k alphas
  are R8's, over k pairs of closers and R8's (2 k)^2 hubs, with three
  changes:
  - hub h reaches the r meeting values of blocks h, h - 1 and h - 2, so
    those of all but the last two blocks are reached from three hubs;
  - meeting value z of block b reaches the 2 k values b (2 k) + c of X4;
  - value b (2 k) + c of X4 feeds closer c alone.

  Closer c's B node at hub h then pairs h's band with R nodes that name c
  alone. Every alpha holding c shares it once it exists. But while none
  exists, keying a closer opposite-wise adds its B nodes at all (2 k)^2
  hubs, more than twice the meeting values in entries. That is more than
  joint keying adds in all once 2 r > 3 k. Take any run where each choice
  costs at most joint keying's. Then no alpha builds a B node, and every
  alpha keys its closers start-wise or jointly. Each adds a U node naming
  its own closer set, at each of the (2 k)^2 r meeting values.

  Lean (`LockIn.lean`) proves it for the checker's join itself. `kNodes`,
  `kCost` and `kStore` transcribe `split_frontier` and `keyed_join` on a
  value's backward side under any keying of its rest starts, with the
  price `cheaper_keying` and `cheaper_assignment` compare. On the family,
  in any order non-increasing in degree, the alphas come first. At each
  alpha's turn the join's nodes are a model's, one to one with their
  entries (`kNodes_alpha`, `kStore_alpha`, `kCost_alpha`). Along the run,
  no alpha keys a closer opposite-wise (`lockIn`). With r = 2^k, the
  alphas add more than C (2 k + 1)^2 N once k >= 6 C + 25
  (`keyed_not_quadratic`). That is about w^3 N / 5, against N near 5 4^k.
  The checker contains every hexagon on the probe's instances. Both
  values equal joint keying there, as the proof says: 0.224, 0.281 and
  0.381 W^2 N at k = 4, 5 and 6, against 0.074, 0.053 and 0.040 for
  opposite-rest alone. The lock rests on the hubs reaching the meeting
  values at least twice on average. With one hub per meeting value
  (d = 1 in the probe), the first alpha's opposite-wise B nodes already
  cost less than joint keying. Then both values take opposite-rest (0.056
  at k = 4).

Open, each stated exactly:
- O1. Over the high wedges, the meeting states are O(w N), and the third
  steps O(w^2 N). With Theorem K's first two steps and Proposition O's w
  products per meeting state, the wedge phase is then O(w^2 N). This is
  settled for every wedge phase built. R10, R11 and R12 refute its terms.
  R14 refutes every wedge phase that pays a product per wedge and meeting
  value. R15 refutes the backward-keyed phase with nodes keyed by the
  forward head. The w^2 law does not rest on it (Theorem V).

  As first stated, O1 asked the useful two-step states, not the third
  steps, to be O(w N), so that Proposition O's w third steps per useful
  state would bound them. R10 refutes that: its useful states grow as
  w W N / 4, while its third steps stay near W^2 N / 4. R11 refutes the
  third steps as well. There, every walker of a y1 walks the same forward
  half, so the wedge phase as built is not O(w^2 N). R12 refutes the
  meeting states, which grow as w W N / 2, while the wedge phase there
  stays below 4.3 W^2 N. So none of O1's terms is O(w N). What stayed open
  is whether a wedge phase is O(w^2 N) when it stores each forward half
  once, keyed by its content, for all the wedges that walk it. R14
  settles it for every wedge phase that pays a product per wedge and
  meeting value: no.

  Such variants are in the route:
  - 'two-phase shared' stores each half whole;
  - 'two-phase shared states' stores its first two levels, and each of its
    states at the meeting values (hybrid_value share_halves);
  - 'two-phase shared values' stores its first two levels, and its states
    at each meeting value as one node (R13 shows why that grouping is
    needed).

  On the fanned walkers, the first two cost 2.24 and 2.01 W^2 N against
  two-phase's 4.17 at w = 2, k = 64. They cost 1.35 and 1.12 against 3.40
  at w = 3, k = 81. On the closed walkers at w = 4, they cost 0.31 and 0.17
  against 1.08. Their heads are still keyed by the first step, so heads
  through different chains into one y1 are stored apart. Across widths,
  shared states falls on the fanned walkers: 2.01, 1.12, 0.76 and
  0.49 W^2 N for w = 2 to 5 (two-phase 4.17 to 2.78). It stays near 2.5 on
  the merged walkers (2.66, 2.28, 2.43 and 2.53). So on every family
  refuting O1, the shared wedge phase stays bounded or falls. Sharing
  leaves the products, which the phase splits by chain pair at every
  meeting value, up to w^2 per value. Only a pair already done needs the
  split. 'Two-phase shared merged' leaves a meeting value whole otherwise
  (meet's merge): 1.116 against 1.122 W^2 N on the fanned walkers at
  w = 3. With at most w forward states per meeting value, a wedge's
  products are at most w times its backward third steps (Lean
  `card_products_le`). For walkers, those run into the block's x4, at
  most w of them (R4's width), with in-runs below the walker's local
  degree L. So there are at most w^2 L products per walker, which pays L
  (Lean, on R11's fanned walkers: `wb2_walker_sub`, `backThird_walker_le`,
  `products_walker_le`).

  The shared wedge phase reduces to two terms. This is proved in Lean
  (`SharedWedge.lean`), with two corrections, and then refuted at its
  core by R14 below.
  - Its heads are O(w^2 N), whatever it shares. A wedge with a product
    pays, for each half, one reference or the head in full
    (`sharedHeads_le`). That is at most 4 (w N + 4 w^2 N) over the high
    wedges (`shared_heads_le`, by Theorem K and Theorem K read backward).
  - An interior walker of y1 is one whose out-run in its chain is y1
    alone. Its second level is y1's out-tuples in the chains still
    allowed there (`mem_wf2_single`), at most y1's out-degree
    (`card_wf2_single_le`). So the interior walkers of one y1 and
    in-chain share a head, up to w + 1 variants as y1's wedges are done
    (`card_allowedIn_le`). The other walkers are Theorem K's first and
    last, 2 w^2 N.
  - Its states at the meeting values pay their third steps, and one each
    besides. Lemma A on each pair of chains and each relation bounds the
    third steps by w times its heads' second levels, plus w times the
    states (`sum_fpreds_le`). Counting the states once, not w times,
    fails when a second-level value is entered by several chains, each
    entry paying its third steps.
  - The first term is O(w^2 N) once a second level is stored once per y1
    and set of chains still allowed there, rather than once per first
    step into it. Take a value's wedges of equal local degree in one
    order of their out-chains for every in-chain, as the checker takes
    them. Then the sets still allowed at a value are nested, at most
    w + 1 of them (`card_allowedSets_le`). The second levels so stored
    total at most (w + 1) N tuples (`sum_stored_le`), and w times them at
    most w (w + 1) N. 'Two-phase continuations' stores them so, keyed by
    the value and the chains still allowed there. On the families
    measured, where no head enters a value by two chains, it costs a
    little more than shared merged: 1.203 against 1.116 W^2 N on the
    fanned walkers at w = 3.
  - With merged products, a meeting value is one product unless one of
    its chain pairs is done. So a wedge's products are at least its
    meeting values and at most its chain-pair products. They are exactly
    its meeting values when none of them has a done pair
    (`card_meetVals_le_merged`, `merged_le_card_products`,
    `merged_eq_of_noSplit`). That is the second correction: a meeting
    value with a done pair costs up to w^2.
  - Its references come to the meeting values summed over the wedges,
    once a half's states at one meeting value are stored as one node
    ('two-phase shared values'). This is because the values of a half's
    needed states are the meeting values (`needF_image_fst`,
    `needB_image_fst`). Referenced state by state, they come to the
    meeting states summed. R13 makes those of order w^3 N, while its
    meeting values stay near 2 W^2 N / 9.

  R12 makes the values summed w W N / 2, so O(w^2 N) is the most they can
  be. O1 comes down to the meeting values summed over the wedges being
  O(w^2 N), with the states at the meeting values w times over, and the
  done pairs at meeting values counted beside them. Split the meeting
  values by popularity (`O1Popular.lean`, `sum_meetVals_popularity_le`).
  A meeting value met by at most W^2 high wedges adds at most W^2 to the
  sum, 2 W^2 N over all values. Call a meeting value popular when more
  than W^2 high wedges meet it. If every high wedge has at most C W L
  popular meeting values, the sum is at most (2 + 2C) W^2 N, since the
  local degrees sum to at most 2 w N. Measured
  (`multi_base_hexagon_probe.py mpop`), the largest ratio of a wedge's
  popular meeting values to W L is 0.444, 0.482 and 0.492 on R12's family
  for w = 2 to 4, toward 1/2. It is 0.30 to 0.27 on R13's, 0.22 to 0.12 on
  R11's, and at most 0.33 elsewhere. On R10's family, and on the tight,
  grid and hub families, almost no meeting value is popular, and the rest
  stay below 0.04 W^2 N.

  R14 breaks that per-wedge bound, and with it O1's core. Its meeting
  values summed are of order w^3 N. This is because the cover splits a
  backward hub's in-tuples into runs from different chains, when its
  meeting values arrive in the conveyor's order. Consecutive meeting
  values would have merged into one run. That needs none of the
  reduction above. A phase paying a product for each wedge and meeting
  value pays at least the meeting values summed over the wedges. R14's
  walkers make that more than C w^2 N in any order non-increasing in
  local degree (Lean `ConveyorWalker.lean`). The reduction's bounds on
  the heads and the states only place the rest of the phase below that,
  and nothing rests on them. So no wedge phase that pays a product for
  each wedge and meeting value is O(w^2 N). A wedge phase would have to
  share its products across wedges by content, as joint shares its G and
  U nodes across querying values.

  One that does is in the route as 'two-phase keyed backward'
  (hybrid_value share_halves 'g'). Each backward two-step state (x4, e)
  of a wedge gets one node G of its meeting values. Each points at the
  forward half's states there that pair with its chain. G and those state
  groups are hash-consed by content. A wedge then pays its two heads and
  one reference per backward two-step state, O(w^2 N) over all wedges by
  Theorem K. So this wedge phase is O(w^2 N) plus its distinct G contents
  and forward state groups, which is what remains open of O1. On R14 it
  costs 0.58, 0.29, 0.19 and 0.15 W^2 N for w = 2 to 5, falling, against
  two-phase's 5.9, 7.3, 8.8 and 10.2. On R12's and R13's families it is
  the cheapest value of all: 0.59, 0.29 and 0.16, and 0.56, 0.25 and
  0.14 W^2 N for w = 2 to 4. That is below joint's 0.78, 0.35 and 0.20,
  and 0.74, 0.34 and 0.19. Its nodes are keyed by the wedge's forward
  head, and R15 makes that pay: with private first steps the heads all
  differ. Split by whether a wedge's forward head was first seen at that
  wedge (`multi_base_hexagon_probe.py gsplit`). The new G entries under
  heads already seen are at most 0.016 W^2 N on every family (R14's
  conveyor 0.006 to 0.011). R15's 0.54, 0.67 and 0.74 W^2 N at w = 2 to 4
  are all under fresh heads. On random chain unions and bands every G
  entry is below 0.005. Keying them by less than the head is not a
  value. A state group stands for the paths from the head's first-level
  values. So wedges whose first steps differ need different groups, even
  when their two-step levels match (Lean `HeadKey.lean`: `headPaths_ne`,
  `no_key_below_head`).

  Giving each x4 in-runs of r_u in w chains raises the sum to w^3 N (R14,
  Lean `tendsto_meet`). With an x4's in-tuples from consecutive meeting
  values, relation 3 is a single chain. So the minimum cover puts them in
  one in-run of w r_u (Lean `consec_chain`, `card_consec_hub0`). The
  walkers must then have out-degree at least that run, which brings the
  sum back to w^2 N: k w T r_u is at most w^2 k P once P >= w r_u,
  against N >= k P (`sum_back`). R14 orders them so that a minimum cover
  need not merge them. Its relation 3 has width w (`anti_incomparable`,
  `cover_ge`). Its cover by the chains p, a minimum one, gives hub j a run
  of r in each of w - j chains, and nothing in the others
  (`card_inRun_hub`, `card_inRun_hub_zero`).

  A hill-climb on the meeting states (`multi_base_hexagon_probe.py
  msearch`, m = 200, 60 rounds) reaches 0.19, 0.21 and 0.20 W N for
  w = 4, 6 and 8, level in w. Regrown at 2m and 4m, its best instances
  fall to 0.035 and 0.12 at w = 4 and 6, and at w = 8 go 0.26 then 0.20.
  The measurements below follow the useful and meeting states. Measured,
  they are within 0.26 and 0.25 W N on every family built before R10. On
  small dense instances a climb raises them with w (to 0.59 and 0.91 W N
  at w = 5, m = 200), and they fall as those instances grow. Not all do.
  A fat-thin search instance at w = 10 (`multi_base_hexagon_probe.py
  wedgegrow`) has hubs that grow with m. Regrown at m, 2m, 4m and 8m, it
  raises the sums well past those figures. The useful two-step states
  are 0.060, 0.27, 0.95 and 1.17 W N, and level at 1.19 at 16m. The
  meeting values (0.016 to 0.31 W N), the products (0.23 to 2.15 W N), the
  third steps (0.064 to 0.65 W^2 N) and the wedge phase peak at 4m. They
  fall at 8m, to 0.30 and 1.62 W N and to 0.54 and 1.88 W^2 N. At 16m
  they fall to 0.26 and 1.07 W N, and to 0.37 and 1.69 W^2 N. So the climb
  there runs with the hubs, and then levels off. The w = 14 search
  instance peaks one doubling later. Its wedge phase is 2.60 W^2 N at 8m
  and 2.10 at 16m (N 443602). At 16m its useful two-step states are
  1.95 W N, its meeting values 0.40, and its products 2.24, larger than
  at w = 10. Those come from two different search instances, so they do
  not by themselves show the sums growing with w.

  One staircase recipe run at every width does show it
  (`multi_base_hexagon_probe.py oscan`: mean run 1, hub chance 0.05, hubs
  of 10w values, so at 2.5 times the threshold). Over 400 values the
  useful two-step states are 0.24, 0.57, 0.91, 1.30, 1.50, 1.67 and
  1.67 W N for w = 4 to 16, level from w = 14. The meeting values reach
  0.43 W N. The products reach 7.1 W N at w = 16, and with them the
  two-phase value, 1.24 to 4.52 W^2 N, while fat-thin falls from 0.65 to
  0.26. Over 800 values the useful states are 0.058, 0.36 and 1.35 W N
  for w = 4, 8 and 12. So O1's sums may stay O(w N). But the products,
  which Proposition O bounds by w per meeting state, grow past w N, and
  the two-phase value with them. Split at w = 8, 12 and 16, the wedge
  phase is third steps 0.42, 0.83 and 1.09 W^2 N, products 0.14, 0.34 and
  0.44, and 1.29, 1.85 and 2.08 for the rest, its first two steps. Every
  term grows more slowly at each step. The third steps stay within
  Proposition O's w times the useful and meeting states, 2.1 W^2 N at
  w = 16. At w = 20 the useful states fall to 1.45 W N, the third steps
  stay at 1.13 W^2 N, and the two-phase value slows to 4.70 W^2 N. Over
  800 values, at w = 16 and 24, the useful states are 1.52 and 1.17 W N,
  the third steps 0.70 and 0.73 W^2 N, and the two-phase value 2.61 and
  3.01 W^2 N. Over 1600 values at w = 16 they fall to 0.78 W N,
  0.20 W^2 N and 1.02 W^2 N. At fixed width the useful states go 1.67,
  1.52, 0.78 W N over 400, 800 and 1600 values, so these sums fall with
  N.

  Split by the wedge's local degree (`multi_base_hexagon_probe.py
  wbands`). On random small instances, they are below three times the
  threshold (local degree under 12W). On the hub families they are at
  eight times it and more, where they are smallest per tuple. A proof
  must handle the wedges near the threshold, where the local-degree bound
  is weakest against w. Raising the threshold moves those wedges to the
  fat-thin phase (`multi_base_hexagon_probe.py thresholds`). At 16W the
  two-phase value on the random instances falls from 1.54 to 2.46 W^2 N
  down to 1.15 to 1.32, and stops growing with w. On the hub grids it
  rises, from 0.12 to 0.62 W^2 N at w = 4 and from 0.06 to 0.66 at w = 6
  by 32W, since their hub wedges are between 8W and 32W. The tight family
  degrades at 32W. So both thresholds are options, and the route picks
  per instance.

  No per-wedge bound reaches w^2 there (`multi_base_hexagon_probe.py
  wcost`). The high wedges' local degrees sum to at most 2 w N, so a cost
  of O(W L) per wedge would do. But near the threshold, wedges on random
  chains cost 6.9, 9.5 and 12.2 W L on average for w = 2 to 4, about
  3w W L. Single wedges cost up to 36 W L on random instances. On the
  structured families wedges cost 1 to 4 W L, apart from R5's hub wedges.
  So O1 needs a bound summed across wedges, not one wedge at a time. The
  useful states alone show the same (`multi_base_hexagon_probe.py
  wuseful`). Per unit of local degree they are 0.4 to 1.5 on the
  structured families (one hub wedge reaches 16 at d = 32). They are
  1.2, 1.8 and 3.2 on random staircase unions for w = 3 to 5. They are
  2.8, 4.6 and 5.0 on the scaled recipe for w = 8, 12 and 16 over 400
  values, and 6.8 on the w = 10 search genome. That is about w / 3 to 2 w / 3: the w
  chains a walk leaves each first step by. So a per-wedge bound gives
  O(w^2 N) at best. On the recipe, the sum of L over the high wedges with
  hexagons is 0.32, 0.33 and 0.33 W N for w = 8, 12 and 16, a fixed share
  of the 2 w N that bounds it. The useful states per unit of L are
  0.35 w, 0.38 w and 0.32 w. So over 400 values the useful states are
  near w^2 N / 9. O1's measured sums stay low because of the fall with N
  at fixed w, not because of either factor.

  Staircases of long uniform runs and no hubs make every wedge high,
  without anything the domain dilutes (`oscan` with mode `runs`, mean run
  3w, over 800 values). There the useful states are 0.66, 1.07, 1.35, 1.71
  and 1.88 W N for w = 6, 8, 10, 12 and 16, leveling, and the meeting
  states 0.23 to 0.43 W N. The products grow as w times the meeting
  states, 0.73 to 6.96 W N, as Proposition O allows. The two-phase value
  grows with them, 1.97 to 4.04 W^2 N, while fat-thin falls from 0.58 to
  0.32. At fixed width they fall slowly with N. With runs of 40 at
  w = 10, the useful states are 1.53, 1.39 and 1.13 W N, and the wedge
  phase 2.76, 2.51 and 2.17 W^2 N, over 800, 1600 and 3200 values. At
  w = 12 the useful and meeting states rise by 5 and 12 per cent from 800
  to 1600 values, while the products and wedge phase fall.
- O2. The R entries beyond the first in the start-keyed value's distinct
  U contents are O(w^2 N). With Theorem N, the start-keyed value is then
  O(w^2 N). Refuted by R8, whose count grows as (w/11) W^2 N. Before R8
  it measured at most 0.029 W^2 N, on staggered closers. A hill-climb
  aimed at it over random staircase unions with hubs
  (`multi_base_hexagon_probe.py esearch`) reaches at most 0.0009 W^2 N
  for w = 2 to 5, and 0.0001 when regrown.

  A route: along X0, each chain's rest start is a monotone step function
  of v. So the vector of v's rest starts changes only where some chain's
  run begins. Key the rest entries by their start set. Then the count is
  at most the sum, over rest starts x5, of (1 + runs of other chains
  beginning inside x5's span) times the meeting values reaching x5.
  Measured statically (`multi_base_hexagon_probe.py ebound`), that bound
  is at most 0.041 W^2 N (staggered closers), close to the count itself.
  So the route is not loose. Each run begins inside at most w - 1 other
  spans. So it would close at w^2 N if the weight were on the inner run's
  start, but it is on the outer one. Storing each start-set node as a
  persistent balanced tree over the w chains moves the weight inward. A
  run boundary changes one leaf, at O(log w) new nodes, and only at the
  meeting values that reach the start that changes. So the patterns,
  taken in X0 order and ignoring processing order, number at most the sum
  over runs of the meeting values reaching their start, w^2 N. They cost
  O(w^2 N log w).

  Built as a value ('start-keyed tree', `startkey_value` mode
  'starttree'), each U node's rest entries become one compressed binary
  trie over the rest starts' chains. The trie has an internal node only
  where both halves have entries, and a U node with nothing else is that
  trie's root. It costs 1.89 and 2.55 W^2 N on R16's staggered variant at
  w = 3 and 4, against start-keyed's 1.73 and 2.13. A run's first holder
  builds its whole trie. Each other holder rewrites about log2 w internal
  nodes at 5 each, against 2 w + 1 for a flat U content. So the trie pays
  only from w of about 10. In the port the gap closes: 3.68 against 3.12,
  4.04 against 3.67 and 4.42 against 4.30 W^2 N at w = 6, 7 and 8. The
  trie is the cheaper from w = 10: 4.28 against 4.33 over n = w^3
  holders, and 3.55 against 4.20 at w = 12 over n = w^3 / 2. (A trie of
  every value at w = 12 over 4 w^3 holders passes 17 GB, so these runs
  are cut short of the 4 w^3 recipe.)

  What remains is processing order: a start processed before a value
  drops out of that value's set. Its thresholds form one skyline per
  chain over X0. A run boundary can cross up to w of them, bringing back
  a factor w. Within one segment a value keeps the starts processed after
  it, a suffix in processing time. So a start-set node stored as a
  persistent search tree, keyed by processing time, handles each pair
  (value, meeting value) with O(log w) new nodes. Lemma E bounds those
  pairs by 4 w^2 N. Measured (`ebound`), the fixed part's run events stay
  within 0.0007 W^2 N on every family. On staggered closers the whole
  bound is 0.040: the time part F accounts for nearly all of it. That
  argument works for each R node's fixed part A. Its x4 are thin at x4 on
  both sides, and it changes only once, when z is processed. It does not
  work for the time part F. There (z, x4) is fat at x4, so F loses an
  entry each time such an x4 is processed. An R node is then indexed by
  both position along X0 and time. That two-dimensional versioning is the
  open core of O2. Lemma B splits F in two:
  - F1: z is the first or last value of x4's in-run. Each x4 has at most
    2w such z, so F1's contents and versions total O(w^2 N) with no
    sharing at all.
  - F2: z lies strictly inside x4's in-run. Then x4 is z's only value in
    that chain, so z has at most w such x4. Each dies once, when x4 is
    processed, so the time part at any z changes at most w times.

  What remains open is sharing the sweep along X0 across a meeting
  value's w + 1 time epochs, instead of rebuilding it for each. A route:
  within an epoch, F2 at z is at most w^2 pairs (x4, x5). Keyed by x4, as
  the joint value's P(x4) nodes are, rather than by x5, its versions
  follow the x4 deaths, at most w per z, not the start sets. Keying by x4
  alone does not close it, though. Per value it costs up to w, and
  distinct contents multiply the epochs by the traces on z's at most w^2
  F2-reachable starts. Measured statically (`ebound`), F2 accounts for
  nearly all of the bound: 0.039 to 0.040 W^2 N on staggered closers, and
  0.021 on the combined hub family, against at most 0.0009 for F1. So the
  open core of O2 is F2 alone.

  The z strictly inside x4's in-run all reach x4 through that chain. So
  key F2 per predecessor: a node Q(x4, trace) contains x4's thin
  successors that lie in v's start set and are live. Counted by position,
  a trace on x4's at most w thin successors changes only at their run
  boundaries, and x4's liveness once. So the distinct Q contents cost at
  most 2 w #x4, plus 4 w times the sum over starts x5 of their runs times
  their thin predecessors: O(w^2 N) in all. That count is by position
  only. A value outside a start's chain, or processed after the start,
  changes the trace too. The checker (`multi_base_hexagon_probe.py
  qcheck`) runs it. On every family the distinct Q contents stay within
  0.0028 W^2 N, and no x4 has more distinct traces than segments (the
  largest ratio is 0.78). The union, per value and meeting value, of up to
  w Q references is measured two ways. Keyed with the meeting value, as
  U(z) is, it reaches 0.030 W^2 N (staggered closers, w = 4). Keyed by
  content alone, so that the meeting values of one block share it, it
  stays within 0.0014 W^2 N on every family, R8's included.

  The cross family (`multi_base_hexagon_startkey.py cross`) is R8's, with
  each backward hub feeding only its own chain's closer. The runs into the
  backward hubs are cut into w staggered runs per block. So a meeting
  value's x4 set changes every 2w values, exactly when the next value is
  a multiple of 2w (Lean `CrossFamily`, `hubs_succ_eq_iff`). There the
  content-keyed unions rise only from 0.0016 to 0.0021 and 0.0024 W^2 N
  for w = 2 to 4. The start-keyed excess is R8's exact count
  (`cross_extra_eq`, with M ≥ 2^w - 1 as R8's count needs). With runs of
  w instead, each closer has more in-tuples than an alpha's degree from
  w = 2 on (`alpha_lt_closer`). So in an order non-increasing in degree
  that takes each value once, the closers are processed first, and no
  rest start survives (`restStarts_alpha_eq_empty`, `cross_w_extra_eq`).

  The degree order is what limits this. A rest start x5 of v is
  unprocessed, so d(x5) <= d(v), and the x4 joined thin to v's starts
  number at most w d(v). It limits the subset construction too
  (`multi_base_hexagon_probe.py contentkey`, 2 h chains; Lean:
  `ContentKey.lean`). Let each meeting value z reach its block's backward
  hubs in the chains C(z): the first h, plus a set S_z of the second h.
  Let each value v have rest starts in the chains D(v): the second h,
  plus a set T_v of the first. Take one z per S_z and one v per T_v. Then
  C(z) and D(v) meet in S_z and T_v, and every set of the 2 h chains is
  one pair's union. The content key is exactly 4^h (h - 1) + 1 entries
  beyond the first per block, at every turn order non-increasing in
  degree (`contentKey_eq`, for h >= 2; the checker reads the same for
  h = 2 to 6). Each of the block's 2^h values is padded past the block's
  two-step hub, of degree 3 2^h, so that its walk is live at its turn.
  The padding puts more than 3 4^h tuples in each block. So the content
  key is at most (h - 1) N / 3 plus one per block (`contentKey_le`):
  0.17, 0.41, 0.72, 1.09 and 1.48 N for h = 2 to 6, and 0.0106 to
  0.0103 W^2 N. So this construction does not refute a w^2 bound on the
  content key.

  No key per (value, meeting value) bounds the rest class by itself. This
  is true on R16's staggered variant, with no subsets at all (Lean
  `StaggeredShift.lean`, w meeting values per base and chain). The
  holders of one run each miss a different start of their window. So two
  holders have the same U content at an interior meeting value only when
  their runs are at most two apart, and they are one holder within a
  run. Joint's distinct U contents have more than C (w + 1)^2 N entries
  once w >= 80 C + 8 and n >= w^3 (`joint_not_quadratic`). The start-keyed
  value does the same on the same lattice. Each interior rest start
  reaches its holder by a fat out-run, with the joining x4 thin, so
  start-keying keeps it. A content has w - 1 of a run's starts, and again
  at most five holders share one. That is more than C (w + 1)^2 N entries
  under the same bounds (Lean `StaggeredStartKeyed.lean`,
  `startKeyed_not_quadratic`). Measured on the probe's variant, joint's U
  nodes are 0.90, 1.36, 1.88 and 2.41 W^2 N for w = 3 to 6, and rise when
  regrown at w = 3 and 4.
- O3. The two-phase value's fat-thin phase is O(w^2 N). R16 settles it:
  no, with every wedge on a hexagon low. Grouping a mixed value's chain
  pairs does not rescue it, nor does the fat-thin order itself. Both pay
  the backward meeting edges into heavy x4. These rise linearly in W^2 N
  there, with Theorem G's w D d(v) term attained at D = w^2. So no
  fat-thin order over low wedges is O(w^2 N) without nodes keyed by
  content. The values keyed by content are the route's cheapest there.

  What follows is the record gathered before R16. Its thin starts can
  reach in-degree w (4W - 1) with every run short. There Corollary H and
  Theorem M give only O(w^3 N). On O1's scaled staircase recipe
  (`multi_base_hexagon_probe.py oscan`), the phase costs 0.13, 0.27, 0.90
  and 0.77 W^2 N at w = 8, 12, 16 and 20 over 400 values (the two-phase
  value less its wedge phase). It peaks at w = 16, and fat-thin itself
  falls to 0.19 at w = 20. Lemma S caps any funnel made of bicliques in
  that phase. Lemma T caps any whose values share one large two-step
  frontier. R14's conveyor, which spreads a backward hub's in-tuples over
  several chains, does not make it grow either. With k = r = w every
  wedge of the conveyor family is low. So the fat-thin phase takes all
  its hexagons, about 11 N at w = 7, and costs 0.89, 0.59, 0.14, 0.091,
  0.064 and 0.048 W^2 N for w = 2 to 7. A hill-climb on the fat-thin
  phase itself over random staircase unions with hubs
  (`multi_base_hexagon_probe.py psearch`, m = 200, 60 rounds) reaches
  2.19, 2.16 and 1.78 W^2 N at w = 4, 6 and 8. Its best instances regrown
  at 2m and 4m fall to 1.48 and 0.57, 1.50 and 0.65, and 1.54 and 0.62:
  no rise along either axis.

  Split the fat-thin value's rest class as O4 splits the start-keyed R
  part (`multi_base_hexagon_probe.py cshare fat`, all six querying
  domains). This upper bound is before peeling. Each pair (z, x5) is
  counted once per holder and per x4 joining them. Fat-thin pays each x4
  once per holder, however many of its rest starts it reaches, so this
  counts up to w times too much. It costs at most 2W w |R3| = 2 w W N on
  the pairs reached by at most 2W holders, since an x4 joins at most w
  rest starts thin. Only the tight and R8's families put weight on pairs
  reached by more holders that share two-step values: 0.117 to 0.598 and
  0.389 to 0.817 W^2 N. Both have high wedges, which the two-phase value
  takes in its wedge phase. Random chain unions put at most 0.035 on the
  bounded class, and 0.001 elsewhere. The hub families put weight on case
  (c): 0.030 and 0.020 at d = 32, level at 0.028 to 0.031 for d = 16 to
  128 with W = 2 (`cshare fathub`). What O3 leaves open is the low-wedge
  rest class on pairs reached by more than 2W holders.

  Those counts are static, before peeling, and the value is not. Cut the
  tight family to M = L = 2 w^2, with each alpha's private hexagons cut
  to w, so that no alpha run is long (`multi_base_hexagon_probe.py
  tightlow`). The heavy (holder, meeting value) pairs rise from 0.27 to
  0.93 W N for w = 2 to 5. They are 0.44 to 1.42 at M = L = 3 w^2, up to
  1.90 and 2.86 at 4 w^2 and 6 w^2. Meanwhile the two-phase value's
  fat-thin phase falls from 0.136 to 0.013 W^2 N. It is the same 0.137,
  0.054, 0.025 and 0.013 at every one of those M, and 0.156 to 0.013 at
  M = L = w^2. Its wedge phase falls from 0.20 to 0.055. The wedge phase
  stays nonzero at every M, because the closer x5 = 0 and each backward
  hub are stars, one long run in one chain. Peeling deletes a value's fat
  tuples once it is processed. Peeling, and the wedge phase, which takes
  the hubs' high wedges, absorb what the static count sees. So a proof of
  O3 has to use them. On the rest search's best genomes (`gphase`), the
  fat-thin phase is 0.66, 1.53 and 1.61 W^2 N at m = 200 for w = 4, 6 and
  8. It falls with regrowth at each width, to 0.029, 0.20 and 0.51 at 4m.
  The wedge phase there runs from 0.74 to 1.75, rising with regrowth at
  w = 8 (0.74, 1.60, 1.75). That is the O1 pattern of a wedge phase that
  rises before it levels off.

  R14's conveyor, a funnel that is not made of bicliques, has no heavy
  pairs at all (`cshare pairs`, w = 2 to 5, also at k = r = w). Its cost
  lies in the wedge phase's meeting values, so it does not reach O3's
  open case either. A staircase funnel is aimed at it
  (`staircase_funnel`; `multi_base_hexagon_probe.py staircase`). Value i
  reaches meeting values i to i + s - 1 through two-step values of its
  own, s = 3w. There is one rest start per block of w meeting values,
  held by every value whose window touches the block. It has every wedge
  low (wedge phase 0), a fat-thin phase of 0.41, 0.13 and 0.090 W^2 N for
  w = 2 to 4, and no heavy pairs. Its separated convergence raises R2's
  width to exactly ceil(s/2) (3, 5 and 6). So each meeting value's s
  holders stay within 2W: Lemma G's order conflict at work. In Lean,
  `StaircaseFamily.lean` proves this for s = 3w and blocks of w from
  w = 2. Under any chain cover every value's degree stays below
  2s ≤ 4W, so no wedge is high (`no_high_wedge`). In each of the six
  rotations a pair has at most s users, so none is heavy
  (`no_heavy_pairs`). Numbering the two-step values by meeting value
  first moves the conflict into R1, whose width becomes exactly s (6, 9
  and 12; Lean `StaircaseFunnel.lean`, `width_r2Value`, `width_r1Meet`).
  The fat-thin phase then falls to 0.095, 0.039 and 0.022 W^2 N, again
  with no heavy pairs.
- O4. Every instance has a value of size O(w^2 N). Proved by Theorem
  V: the per-pair keyed value, with its opposite-rest B nodes stored as
  death-ordered lists, is at most 59 w^2 N + 18 w N on each side.
  Corollary W1 gives a simpler one with no keying, joined at x4, built
  in O(w^2 N) time. What follows is the route to Theorem V.

  Measured, take the cheapest of the values: fat-thin, two-phase at wedge
  thresholds 4W and 16W, opposite-pair, joint, start-keyed and
  opposite-rest. It is at most 3.38 W^2 N on every family, and at most
  2.10 W^2 N in every search, with no rise in w. The 2.10 is fat-thin on
  the keyed-value search's best instance at w = 4, the route's cheapest
  there, falling to 1.73 and 1.22 regrown at 2m and 4m. On the 25 fixed
  families (`multi_base_hexagon_joint.py route`), the route picks fat-thin
  10 times, joint 8 and two-phase 7. The keyed values win only on the
  families built for the rest class: the opposite-rest value on staggered
  closers at w = 4 and K = 4.

  A ninth value keys the rest class per querying value (`startkey_value`
  mode 'mixed', in the route as 'keyed per value'). At each value and side
  it prices three joins against the nodes already shared: start-keyed,
  opposite-rest and joint (start-keyed with no rest starts kept apart). It
  uses the cheapest. It follows the start-keyed value on R9's family, and
  the opposite-rest value on R8's. It is at or below the cheaper of those
  two on all 25 families. On the chain unions and hub families it is
  below all three (2.227 against joint's 2.228 and start-keyed's
  2.300 W^2 N on chains at w = 6). But it is never the cheapest, and the
  route's choices are unchanged. On the tight and short families it stays
  at the opposite-rest value, above joint (0.301 against 0.283 W^2 N on
  tight at w = 2). It prices the nodes a value adds, not their reuse by
  the values after it.

  Across the refuting families (`multi_base_hexagon_probe.py keyed`), it
  is the one keying that falls with w on each:
  - 0.301 to 0.102 W^2 N on the tight family for w = 2 to 4;
  - 0.371 to 0.131 on R8's for w = 2 to 5;
  - 0.412 to 0.254 on R9's for w = 3 to 6;
  - from 0.52 to 0.78 at w = 2, down to 0.13 to 0.20 at w = 4, on the
    walker families of R10 to R13, where all four keyings tie.

  Regrown at fixed width it stays level or falls. It is 0.290 and 0.160 on
  tight at w = 2 and 3, and 0.204 and 0.140 on R8's at w = 3 and 4. It is
  0.345 and 0.334 on the merged and entered walkers at w = 3. Each single
  keying fails somewhere. Start-keyed fails on R8's family (its excess
  grows as (w/11) W^2 N). Opposite-rest fails on R9's (0.63 to
  1.06 W^2 N for w = 3 to 6). Joint rises on R8's from 0.33 to 0.43 for
  w = 3 to 5, though regrown at fixed width it falls there (0.258 and
  0.244 at w = 3 and 4). On R14's and R15's conveyor walkers the keyed
  value is 0.54, 0.036 and 0.030, and 0.098, 0.052 and 0.037 W^2 N for
  w = 2 to 4. So the keyed value stays within 0.78 W^2 N on every refuting family
  built before R18. R18 refutes it, as R19 does (Lean
  `mixed_not_quadratic`, `keyed_not_quadratic`; Theorem V proves the
  per-pair keyed value O(w^2 N)). Off those families it is not the
  cheapest, but stays level. On random chain unions over 1024 values it is
  2.17, 2.43, 2.27, 2.17 and 1.73 W^2 N for w = 4 to 12. On bands it is
  1.80, 1.18, 0.87, 0.69 and 0.58 for w = 4 to 12, about 1.2 to 1.5 times
  fat-thin, and falling with it past w = 6. Opposite-rest rises on the
  chain unions from 2.25 to 2.79 for w = 4 to 10. A hill-climb on the
  keyed value over random staircase unions with hubs
  (`multi_base_hexagon_probe.py ksearch`, m = 200, 60 rounds) reaches
  2.38, 1.99 and 1.75 W^2 N at w = 4, 6 and 8, with joint within 0.001 of
  it. Its best instances regrown at 2m and 4m fall to 1.87 and 1.27, 1.69
  and 1.22, and 1.57 and 1.11: no rise along either axis. On the best at
  w = 4 the route's cheapest is fat-thin, 2.10 (`groute`). The rest class
  there is small. Split by holders per (meeting value, rest start) as
  below (`cshare ksearch_best_w4.json`, six querying domains), the
  start-keyed R part is 0.016, 0.002 and 0 W^2 N at m = 200. These are on
  pairs reached by at most 2W holders, by more sharing two-step values,
  and in case (c). At 4m they are 0.006, 0.005 and 0. The fat-thin rest
  class is 0.024, 0.002 and 0, and 0.012, 0.007 and 0. So the search's
  2.38 lies in the parts already bounded by O(w^2 N).

  R9's blow-up needs private rest starts against shared two-step values.
  R8's needs shared rest starts in varying subsets. A value holding both
  kinds would make any one keying pay one of the two, which keying each
  rest start on its own would avoid. That value is in the route as 'keyed
  per rest start' (`startkey_value` mode 'perstart'). It starts from the
  cheapest uniform keying, and each rest start in turn takes the keying
  that adds the fewest node costs. On every family built before R18 it
  equals the keyed value to three decimals (below it by 24 nodes on the
  chain union at w = 3), since none of them has both kinds of rest start
  at one value. On R18's, which does, it costs 115308 shared nodes against
  the keyed value's 181404 at k = 6, l = 3, Q = 1, r = 1. R19 refutes it
  (Lean `keyed_not_quadratic`): no greedy pass builds the B nodes that
  would make opposite-rest pay off. Another variant prices each trial's
  new nodes over the distinct values that reference them in that keying's
  uniform run ('keyed per value amortized', mode 'amortized'). It changes
  the choice only on the chain unions (263510 against 263571 at w = 3). It
  leaves the tight family at opposite-rest. So the per-value value stays
  above joint there, for a reason other than locking into the first
  value's choice.

  Split by how many querying values hold each rest start
  (`multi_base_hexagon_probe.py bmult`). Opposite-rest's B entries on
  R9's family, 0.117, 0.162 and 0.226 W^2 N for w = 3 to 5, are all on
  rest starts held by one value each. On R8's and the tight families the
  rest starts are held by up to 34 and 26 values, and their B entries
  stay at or below 0.013 W^2 N. On random chain unions no rest start is
  held by more than W values. A rest start x5 held by m values costs
  start-keying at most m |Z(x5)| R entries. So consider keying each rest
  start start-wise when at most W values hold it, and opposite-rest
  otherwise ('keyed by multiplicity', mode 'mult'). It pays at most W w N
  for the first kind, since the Z(x5) total at most w N. It leaves open
  only the B entries of widely held rest starts. Measured, it contains
  every hexagon, but is never below the greedy per-value choice (0.490
  against 0.412 W^2 N on R9's family at w = 3), and that open part is not
  bounded.

  Take R9's family with its values in super-groups of 2w that share
  their w rest starts (`held_instance`, w - 2 super-groups, the most that
  leave R1 at width w; label held in the keyed scan). Every rest start is
  held by 2W values. Its B entries, 0.057, 0.081 and 0.095 W^2 N at w = 3
  to 5, are all on widely held rest starts. The value keyed by
  multiplicity pays opposite-rest there: 0.586, 0.650 and 0.653, against
  the per-value keying's 0.479, 0.459 and 0.417 W^2 N. The holders of a
  rest start reach the same two-step values, so they share its B
  contents. Each holder is padded above every meeting value in degree, so
  the holders pay in N for the contents they share. The family cannot be
  regrown at fixed w without widening R1. Lean proves it
  (`HeldFamily.lean`):
  - every rest start is held by 2 w values (`held_by`);
  - the opposite-rest B entries are (w - 2) w^2 (w 2^(w-1) - w)
    (`bEntries_eq`);
  - the value keyed by multiplicity pays the same, since each rest start
    is held above the width (`multEntries_eq`);
  - the count is 159, 692 and 2375 at w = 3 to 5, with those B entries
    0.057, 0.081 and 0.095 W^2 N (`default_N`, `default_ratios`);
  - w - 2 super-groups are the most that leave R1 at width w. A
    (w + 1)-antichain appears at w - 1 (`width_R1`, `regrow_widens_R1`).

  Holders that reach nothing raise a rest start's count for free. Take
  R9's family with w + 1 idle values after each value, each joined to
  that value's w rest starts, and running fat into y1 values of its own
  that lead nowhere (`idle_holders_instance`, label idle). It has width w,
  and every rest start is held by w + 2 values. All of R9's B entries,
  0.077, 0.120 and 0.180 W^2 N at w = 3 to 5, are then on widely held rest
  starts. The value keyed by multiplicity pays opposite-rest, 0.417, 0.507
  and 0.657 W^2 N, against the per-value keying's 0.271, 0.223 and 0.207.
  The idle values cost O(w^2) tuples per value of R9, whose own values
  have at least w^3. So on R9's recipe the value keyed by multiplicity
  grows with R9's count (O5). Lean proves it (`MultKeying.lean`) on R9's
  family as ClusterRows.lean states it. That family has 2 k + 1 idle
  values after each holder, each joined to the holder's 2 k rest starts,
  and running fat into dead ends of its own past the rest starts in
  degree. In any order non-increasing in degree, each idle value holds
  those rest starts at its turn, its tuple from each thin at it. So every
  rest start is held by 2 k + 2 values, more than any antichain of the
  2 k + 1-chain cover has. With the checker's threshold, the largest
  antichain of a relation, the value keys every rest start opposite-wise.
  It adds R9's B contents, more than C (2 k + 1)^2 N once k >= 8 C + 22
  (`mult_not_quadratic`). The checker on that family
  (`multi_base_hexagon_probe.py idlelean`) contains every hexagon. It
  finds the threshold at 2 k + 1, the fewest holders at 2 k + 2, and the
  value equal to opposite-rest's at k = 2 and 3, 0.128 and 0.111 W^2 N.
  There N is still mostly the families' k^5 terms. The growth the proof
  gives starts once 2^k is well past k^3. A bound has to count the
  holders that use each pair (y2, x5), not the holders of x5.

  Widely held rest starts whose holders' B contents differ need holders
  whose two-step values differ at each rest start. They stay unbuilt.
  With meeting values of their own, glue w + 2 copies of R9 at its
  backward hubs and rest starts, each copy's values reaching only its own
  two-step and meeting values. That puts K(w (w + 2), w^3) in R3, of width
  w (w + 2) in any order. In its own order R3 is exactly that wide, 15 and
  24 at w = 3 and 4 as measured (Lean `BipartiteWidth.lean`,
  `GluedR9.le_width_relabel`, `GluedR9.width_R3`), at least the
  multiplicity. With shared meeting values, the order conflict of Lemma G
  and its compounding (after Corollary G1) widen the relations instead.

  Suppose the holders of x5 reach its meeting values through pairwise
  distinct two-step values (case (c)). Then each pair (holder, meeting
  value) that start-keying pays has its own R2 tuple between those
  two-step values Y(x5) and Z(x5). So start-keying x5 costs at most
  W (|Y(x5)| + |Z(x5)|) by Lemma A. The Z(x5) terms sum to at most W w N.
  The Y(x5) terms sum to W w times the holders' two-step frontiers, which
  Lemma D bounds only by 5 w N. A family for this case needs holders of
  widely held rest starts whose two-step frontiers total order w N, each
  two-step value meeting W meeting values of every rest start of its
  holders. A proof by this route needs those frontiers to total O(N). The
  proof of case (c) below goes through the width of thin reachability
  instead.

  Split by meeting value and rest start (`multi_base_hexagon_probe.py
  cshare`: the start-keyed R part before hash-consing and peeling, the
  values of X0 querying):
  - The pairs (z, x5) reached by at most 2W holders of x5 cost at most 2W
    times the Z(x5) total, 2 w W N. They account for 0.015 to
    0.113 W^2 N on R9's, the held, idle and chain families.
  - The pairs reached by more holders that share a two-step value account
    for R8's 0.138 and 0.212 at w = 3 and 4, and the tight family's 0.059
    and 0.091, where opposite-rest's B contents are shared.
  - Case (c) accounts for at most 0.001 W^2 N on any family built, over
    all six querying domains with the route's fixed families included
    (`cshare all`). That is 0.001 on the hub and combined hub families at
    d = 32, and nothing on the rest. On the hub family it falls as the
    family grows: 0.002, 0.001, 0.000 and 0.000 for d = 16 to 128
    (`cshare hub`).

  Take a hill-climb on the open quantity itself: the start-keyed R part
  on pairs reached by more than 2W holders, largest over the six querying
  domains (`rsearch`, random staircase unions with hubs, m = 200, 60
  rounds). It reaches only 0.029, 0.026 and 0.012 W^2 N at w = 4, 6 and 8.
  Its best instances regrown at 2m and 4m give 0.011 and 0.0025, 0.037
  and 0.010, and 0.019 and 0.015. The w = 6 best followed on to 8m and 16m
  gives 0.003 and 0.005 (`cshare rsearch_best_w6.json`).

  At a meeting value z, the start-keyed R part (before hash-consing) is
  the set of rest tuples of R5 between two sets. One is the rest starts
  X_z that z reaches through an x4 joined thin at x4. The other is the
  holders H_z that reach z. So Lemma A bounds it by W (|X_z| + |H_z|).
  Restrict it to the rest starts x5 with more than 2W holders reaching z.
  It then exceeds 2W times their number, so it is below 2W times the
  holders of H_z that hold one of them. So the open quantity is at most
  2W times the (holder, meeting value) pairs that lie in such heavy
  pairs, which Lemma E bounds by 4 w^2 N. O(w N) of those pairs would give
  O(w^2 N) for start-keying (case (c)), and for the fat-thin value too.
  Apply Lemma A once per holder, to its meeting values in heavy pairs and
  the x4 behind its rest starts. It bounds fat-thin's heavy rest class by
  W times the same pairs, plus W times the sum of w d(h) over holders. (A
  rest start's in-degree is at most the degree of each holder, which
  precedes it.) So O(w N) of them settle O3 as well.

  Counted directly (`cshare pairs`, six querying domains), the heavy pairs
  number 0.18, 0.36, 0.54 and 0.72 W N on the tight family for w = 2 to 5.
  They are 0.33 and 0.51 on R8's at w = 3 and 4, rising with w, so that
  condition fails there. On the tight family, every pair of an alpha and
  a block value is heavy, 2 w^8 against N of about 11 w^6 (Lean
  `TightHeavy.lean`: `heavy_ge`, `heavy_not_linear`). On R8's, every pair
  of an alpha and a meeting value is heavy (`R8Heavy.lean`). Both families
  have high wedges, and holders that share two-step values. So their heavy
  pairs fall to the wedge phase (O3), and to opposite-rest's shared B
  contents (case (b)). On every other family built before R16 they are at
  most 0.003 W N.

  Among low-wedge pairs the condition fails as well. R16's shift lattice
  has 0.92 and 1.30 W N heavy pairs at w = 4 and 5, with every wedge on a
  hexagon low. Its only high wedges, the holders' padding runs, end at
  private first steps (Lean `ShiftWedges.lean`: `wedge_low`,
  `hexagon_wedges_low_4W`). Its holders share their hubs. Under its design
  cover, every meeting value from w^3 on is in heavy pairs with
  w (w^2 - 1) holders. So its heavy pairs are not O(w N) (Lean
  `R16Heavy.lean`: `heavy_ge`, `heavy_not_linear`), and its fat-thin
  phase is not O(w^2 N).

  In case (c), the separated pairs, O(w N) heavy pairs would settle it,
  and they are not O(w N) (the band family below). Counted alone
  (`cshare pairs`), those are none on every family built, except the hub
  and combined hub families: 32 pairs at d = 32 (0.0019 and 0.0013 W N).
  The heavy pairs of the tight family, R8's and R16's all share two-step
  values. A hill-climb on them (`multi_base_hexagon_probe.py qsearch`,
  random staircase unions with short runs and hubs, m = 200, 60 rounds at
  w = 4, 6 and 8, the best regrown to 4m) never finds one. More than 2W
  holders of one rest start reaching one meeting value through disjoint
  paths do not arise by chance. This is because the holders of a run
  share first steps there. Holders reaching one meeting value through
  disjoint two-step values step through disjoint first steps (Fact A
  below, Lean `first_steps_disjoint`).

  Built on purpose they do (`multi_base_hexagon_probe.py casec`;
  `PooledCaseC.lean`, `PooledPairs.lean`). Take w^2 rest starts with
  2w + 1 holders each. The holders, in Lemma G's block order, step through
  first steps of their own to 2w + 1 shared two-step values, joined to w
  meeting values. The largest width stays at w: R1, R2, R3 and R5 are
  exactly w wide, and R0 and R4 one chain each. Under any cover that
  puts each rest start's holders in one chain, they put w^3 (2w + 1)
  pairs in case (c). With N = 9 w^3 + 7 w^2 + w, that is
  w (2w + 1) / (9 w^2 + 7 w + 1) of W N. That is 0.196 to 0.215 W N for
  w = 2 to 8, rising toward 2/9 W N. The probe's greedy cover puts the holders of
  the w rest starts i with i mod w = 0 in one chain. But it sends every
  other rest start's last holder alone into the chain of the rest start
  before it. So it sees w^2 (2w + 1) of them,
  (2w + 1) / (9 w^2 + 7 w + 1) of W N, 0.098 falling to 0.027 W N.

  No bound per holder exists (Lean `PerHolder.lean`). One holder steps
  through a long run of R1 to q two-step values. Each is the only way in
  for a meeting value that 2W more holders of the same rest start reach
  privately. So that holder is in q case (c) pairs. Every relation is one
  chain, except R1, which is two. The pairs total (2W + 1) q, against
  N = 10 W q + 3 q + 4. This is under the greedy cover, as under any cover
  that puts each holder's first tuples and the rest start's tuples
  together. Letting every holder reach every meeting value, while the
  pools are shared across rest starts, raises the pairs to about
  (2W + 1) N. But it makes R3 complete between the meeting values and the
  rest starts' x4, and R1 complete between groups of first steps and
  two-step values. Their widths cap one side at W, and bring the pairs
  back to O(W N). Every pooled design is closed this way by Lemma A on one
  of R1, R2 and R3. The band family below escapes all three.

  Separation sends a heavy pair's holders into distinct tuples into z, at
  most its in-degree in R2. And z reaches at most W times its out-degree
  in R3 rest starts through x4 joined thin. So the case (c) pairs are at
  most W times the sum, over meeting values, of their R2 in-degree times
  their R3 out-degree. They exceed O(w N) only through meeting values with
  more than 2W in-tuples that reach many rest starts. Per rest start,
  heaviness and Lemma A bound the tuples from its holders' private
  two-step values Y(x5) into its heavy meeting values by 2W |Y(x5)|, with
  no |Z(x5)| term.

  The case (c) pairs are not O(w N). Take a band family
  (`multi_base_hexagon_probe.py cband`; Lean `BandCaseC.lean`):
  - Meeting value z_j joins the 2W + 1 consecutive two-step values from
    floor(j (W + 1) / (W - 1)). So R2 has width W: each tuple is chained
    by the length of the antichain ending at it (`coveredBy_r2`).
  - A class is a window of W (2W + 1) two-step values and a color, the
    position mod 2W + 1.
  - Each of m = B b rest starts owns every two-step value, through one
    holder per class.
  - The holders of a class from the sigma rest starts of one group share
    a first step joining the whole class (R1 has width W). It is fat in
    pairs, with a dead end before and after it (R0 is covered by
    B sigma / 2 = W chains).
  - Every meeting value reaches every rest start through B x4 values,
    each thin to a block of b rest starts.

  Under the design's cover every relation has width W (`maxWidth_le`).
  Every pair of a meeting value and a rest start is in case (c), its
  2W + 1 holders reaching it through one two-step value each (`caseC`).
  The case (c) pairs are exactly m n (2W + 1) (`card_sepPairs`): 0.77,
  1.40 and 1.43, 1.99, and 2.24 and 2.38 W N at W = 4, 8, 12 and 16. Here
  B and sigma are 4 and 2, 4 and 4, 6 and 4, and 8 and 4, with n = 960,
  and 1920 where two figures are given. That is about sqrt(W) W N, against
  Lemma E's ceiling of 4 w^2 N. It is at most W sqrt(W + 1/2) N for every
  B, sigma and b that keep the covers within W chains (`sqrt_upper`). It
  is at least sqrt(W) W N / 4 at W = 4 t^2, sigma = 2 t, B = 4 t
  (`sqrt_lower`), so above C W N for every C (`casec_not_linear`). The
  greedy cover sees none: R4 is one chain, so no x4 is thin
  (`greedy_none`, `greedy_heavy_none`).

  Each holder holds one rest start. So the start-keyed R part in case (c)
  equals the pairs (`BandMatching.lean`: `card_joins`): 0.19, 0.18, 0.17
  and 0.15 W^2 N. Every value of the route stays at most 0.33 W^2 N, and
  its cheapest is 0.140, 0.037, 0.016 and 0.009 W^2 N. What start-keying
  pays in case (c) is the triples (holder h, meeting value z, rest start
  x5), and they reduce to a matching. Join each triple's pair (h, z) to
  its pair (y2, x5), with y2 the two-step value through which h reaches z.
  Take any cover of these joins by pairs of either kind. The triples
  number at most 2W |P_c| plus W times the cover's size, with P_c the
  heavy separated pairs (z, x5) (Lean `triples_le_cover`). The triples
  covered at (h, z) are distinct tuples of R5 between z's rest starts and
  its covered holders. The rest are distinct tuples of R2 between x5's
  covered two-step values and its meeting values, separation making y2
  determine h. Here |P_c| is at most W |R3|. So start-keying's case (c)
  costs at most 2 W^2 |R3|, plus W times the largest set of triples with
  distinct (h, z) and distinct (y2, x5) (Kőnig; Lean `Konig.lean`:
  `exists_matching_cover`, `triples_le_matching`, `card_Pc_le`). That set
  is at most both the case (c) pairs and the pairs (y2, x5). So matchings
  of O(w N) would settle case (c).

  On the band family the pairs (y2, x5) are every two-step value with
  every rest start, L m (`owned_eq`). That is at most sigma N, R1 alone
  having L m / sigma tuples (`Lm_le`), so at most W N / sqrt(W) at
  sigma = sqrt(W). Measured, they are 0.144, 0.108, 0.096 and 0.079 W N.
  On the pooled family the case (c) pairs are below 2/9 W N under every
  cover (Lean `PooledPairs.lean`: `ratio_lt`). Measured exactly
  (`multi_base_hexagon_probe.py cmatch`, Hopcroft and Karp over the
  triples), the largest matchings are 0.068 and 0.052 W N on the pooled
  family at w = 3 and 4. Under its cover by rest start, every triple's
  (y2, x5) is (a, i) for holder a of rest start i. So the largest
  matching takes each of the w^2 (2w + 1) once,
  (2w + 1) / (9 w^2 + 7 w + 1) W N (`max_matching_restCh`). On the band
  family they are the pairs (y2, x5) themselves (`max_matching`), 0.141
  down to 0.072 W N for W = 4 to 16.

  A clone family (Lean `CloneCaseC.lean`) puts W bases of W rest starts
  each on one band. Every clone holds all its base's holders, and one
  first step per class is shared by every base. R0 is covered by one
  chain per base, and R5 has width exactly W (`width_r5`). Every pair of
  a meeting value and a rest start is in case (c) (`caseC`). Its triples,
  start-keying's case (c) R part, are W^2 n (2W + 1) (`card_joins`): 0.36,
  0.42, 0.45 and 0.41 W^2 N at W = 4, 8, 12 and 16 (n = 480, and 960 at
  16). That is the most of any family. They tend to
  (2W + 1)(W - 1) / (4 W^2 + 2W + 2) W^2 N as n grows
  (`CloneLimits.lean`: `tendsto_triples`; 27/74 = 0.365 at W = 4, toward
  1/2). Its largest matching is between m (L - 4W - 1) and m L
  (`CloneMatching.lean`: `maxMatching_bounds`). It is 0.27, 0.26, 0.26
  and 0.23 W N, flat as n doubles. It tends to
  W (W + 1) / (4 W^2 + 2W + 2) W N (`tendsto_matching`; 10/37 = 0.270 at
  W = 4, toward 1/4). On every family built the matching stays below
  0.27 W N.

  At a meeting value z, the triples are at most |X_c(z)| times its
  in-degree, with |X_c(z)| at most W times its out-degree in R3. Off the
  double hubs, that is at the meeting values with in-degree at most c W
  or at most c W^2 heavy separated rest starts, the triples total at most
  c W^2 (|R2| + |R3|) (Lean `triples_off_double_hubs_le`). So case (c)
  comes down to meeting values reaching many rest starts through many
  in-tuples at once.

  Raise the band's in-degree to D = 4W to 16W (start step
  (D - W) / (W - 1), width still W, `maxWidth_le` holding for every
  in-degree above 2W; `cmatch band:...,D`). That leaves the triples at
  0.14 to 0.16 W^2 N, and the matching at 0.12 to 0.17 W N, for W = 4 and
  8. The triples are m times the band, at most 2 W^2 N / sigma for every
  in-degree (`triples_le`). Those meeting values reach the m rest starts
  (`caseC_iff`), at most W^2 (`m_le`). Making every rest start own every
  two-step value caps the rest starts near 2 W^2 / sigma. This is through
  the order conflict between R5 and R0's fat cover (Lean
  `BandConflict.lean`). A chain of any cover of R0 that leaves every
  holder fat contains at most two holders of a class and group, and
  climbs in block and class. So the cover needs
  B C sigma / (2 (B + C - 1)) chains (`fat_cover_le`). With every cover
  within W chains, m sigma C ≤ 2 W^2 (B + C - 1) (`rest_starts_cap`). So
  no double hub arises there.

  Complete reachability is cheaper than Lemma G suggests. W^2 meeting
  values in W groups, each group joined to W^3 x4 values of its own, each
  thin to one rest start, reach all W^3 rest starts with R3 and R4 exactly
  W wide (Lean `GroupReach.lean`: `group_reach`, `width_gR3`,
  `width_gR4`). But consider double hubs that share rest starts. In the
  designs worked by hand, R2's width keeps their in-neighbors apart. Each
  holder serves one in-neighbor per hub, and each R5 tuple is used at
  about W^2 hubs at most, so R5 pays.

  Case (c) is O(w^2 N), proved (Lean `casec_reach_le`), double hubs
  included. Through one chain of R3 and one chain of R4, the pairs
  (z, x5) that z reaches through an x4 joined thin at x4 form a chain.
  Thinness makes x4's value in that chain of R4 a function, monotone
  because the chain is one. So W^2 chains cover the thin reachability
  (`thinReach_isChain`, `thinReach_cover`), and every heavy separated pair
  lies in it. Such a pair has at most min(indeg(z), holders(x5)) holders,
  since separation injects them into z's in-tuples. Lemma A on each layer
  {a > k} x {b > k} of a relation covered by K chains bounds the sum of
  min(a, b) over it by K times the sums of a and b (`sum_min_le`). So the
  case (c) triples, start-keying's case (c) R part before hash-consing,
  are at most W^2 (|R2| + |R5|). Reachability alone gives the same
  ceiling on complete reach. Z' x X' reached thin needs
  |Z'| |X'| <= W^2 (|Z'| + |X'| - 1) (Lean `complete_reach_le`). So for
  W >= 2, at most W^2 + W + 1 meeting values reach W^3 rest starts
  (`complete_reach_cube`). The group construction's W^2 is nearly that
  most. Fact A is proved too: holders of one rest start at a heavy
  separated meeting value step through distinct first steps. So are the
  first steps it forces: at least (2W + 1) X / (2W^2) into a meeting
  value with X heavy separated rest starts (`first_steps_disjoint`,
  `hub_first_steps_le`).

  The same bound covers the whole rest class keyed pair by pair. At a
  pair (z, x5), start-keying stores one R entry per holder of x5 reaching
  z, at most x5's out-degree in R5. Opposite-rest stores one first B entry
  per two-step value into z that those holders reach, at most z's
  in-degree in R2. Keying each pair the cheaper way, the first contents
  total at most W^2 (|R2| + |R5|) (`casec_reach_le`, with the smaller of
  the two as the count). Measured over the six querying domains
  (`multi_base_hexagon_probe.py pairmin`), that per-pair rest class is at
  most 0.047 W^2 N on every route family, and on the band and clone
  families. Start-keying alone reaches up to 0.121 (the tight family,
  rising with w), and opposite-rest alone 0.124 (the spike).

  Fat-thin's other classes are O(w^2 N) (Corollary H with Theorem M). So
  such a value would be O(w^2 N), but for its versions. An opposite-rest
  entry points at R(z, x5), which loses an x4 each time a tuple fat at x4
  dies. Every shared B content a later holder reuses must follow: the
  two-dimensional versioning of O2's time part. Start-keyed entries, built
  once per holder, have no such cascade. Charge opposite-rest every
  possible version: one per x4 joining the pair whose tuple from z is fat
  at x4, times the pair's first B entries. Key each pair the cheaper way
  against start-keying. Then the rest class stays at most 0.065 W^2 N on
  every family measured (`pairmin`, the clone family at w = 4; falling
  from 0.028 to 0.006 on the tight family for w = 2 to 5). Where the
  cascade would cost, start-keying is the cheaper keying.

  Theorem V removes the cascade instead of bounding it. B is stored as
  lists ordered by when their entries die, so every version is a suffix
  or a stack top. The x4 whose tuple from z is fat at x4 get one cell
  each. A meeting value has at most 2w of them (Lemma B read backward),
  so those cells are at most 2 w^2 N.

  The shared two-phase values of O1 (twelve values in all) take six
  families. They take tight at w = 3, 4 and 5 (0.149, 0.095 and 0.066
  against joint's 0.156, 0.099 and 0.068). With merged products they take
  the fan at w = 2 and 4 (0.373 and 0.132 against two-phase's 0.435 and
  0.176), and the chain union at w = 2 (1.259 against fat-thin's 1.270).
  The route then picks fat-thin 9 times, joint 5, two-phase 5 and the
  shared values 6, and its largest value stays 3.377 W^2 N. The
  thirteenth, 'two-phase continuations', is never the cheapest there. Nor
  are the fourteenth and fifteenth, 'two-phase shared values' and
  'two-phase continuations values', which store a half's states at one
  meeting value as one node (R13).

  The backward-keyed wedge phase of O1 ('two-phase keyed backward')
  changes the route. It picks that value 14 times, fat-thin 9 and joint
  2. It lowers the routed value on all 14:
  - tight 0.280, 0.137, 0.087 and 0.060;
  - grid 0.276, 0.100 and 0.052;
  - fan 0.326 and 0.117;
  - hub 0.658, hub diagonal 0.554, combined 0.568;
  - spike 2.376, and the chain union at w = 2 1.213 W^2 N.

  Its largest value is still 3.377 W^2 N, fat-thin on bands at w = 2.
  R16's grouped low pass ('two-phase grouped') and the chain tries leave
  every pick and every routed value as they were. The chain tries are
  'start-keyed tree', 'opposite-rest split tree' (after R9), and 'keyed
  per value with tries'. The last equals the value keyed per value on 23
  families, and is 0.001 W^2 N below it on the chain unions at w = 2 and
  3. Each refuting family has a cheap value, but a different one. So one
  value per instance would pay every part of a union at its dearest.
  Route per connected component instead (`component_routed_value`;
  `multi_base_hexagon_probe.py union`). A disjoint union of R8's, R9's
  and R11's families at w = 3 then costs 0.163 W^2 N, its parts taking
  two-phase shared states, fat-thin and joint. The best single value
  costs 0.198. At w = 4 it is 0.105, against 0.163 for the best single
  value, which is then the keyed value. So the gap widens with w. With
  the backward-keyed wedge phase in the route, the single value wins at
  w = 3: 0.141 W^2 N against 0.154 per component (that value on R8's
  part, joint on R11's, fat-thin on R9's). It also wins at w = 4, 0.089
  against 0.099, since each component is priced at its own threshold 4W.
  So the route takes the cheaper of the whole and the split. Unions joined by a
  few tuples would need the choice made finer still, per value as the
  keyed value makes it. On random
  chain unions over 1024 values (`multi_base_hexagon_probe.py wide`),
  fat-thin is the cheapest of fat-thin, two-phase and joint at every
  width tried. It is 2.02, 2.13, 1.84,
  1.51 and 1.34 W^2 N for w = 4, 6, 8, 10 and 12, falling after w = 6;
  in W N it rises from 8.1 to 16.1 and flattens. A fat-thin hill-climb
  at larger width (`multi_base_hexagon_probe.py search`, m = 200,
  60 rounds) reaches 1.69, 1.36 and 1.11 W^2 N for w = 6, 8 and 10.
  Regrown at 2m and 4m these give 1.56 and 1.17, 1.25 and 0.92, and
  1.25 and 1.16. So in W N units every measured family grows more
  slowly than w once w passes 6. Bands stay near 5 W N (6.8 to 5.1 for
  w = 2 to 6). Random chain unions reach 16.1 W N at w = 12. The searched
  maxima stay near 10 to 12 W N for w = 6 to 10. The law may be true with
  room to spare. Past w = 6 these maxima fit about 4 to 5 W N log2 W. The
  random chain unions give 4.0, 4.9, 4.9, 4.5 and 4.5 times W N log2 W for
  w = 4 to 12, and the searches 3.9, 3.6 and 3.3 for w = 6, 8 and 10. That is a fit to the instances built here,
  not a bound, and the searches at w up to 6 stay level in W^2 N. The
  same search at w = 12 and 14 reaches 0.93 and 0.78 W^2 N, so its
  maxima at m = 200 are 10.1, 10.8, 11.1, 11.2 and 10.9 W N for w = 6
  to 14. They are level in W N, flatter than the log fit. Regrown at
  w = 12 and 14, fat-thin rises at 2m to 0.97 and 0.89 W^2 N (11.7 and
  12.4 W N), then falls to 0.54 and 0.62 at 8m. The two-phase value
  peaks at 3.70 and 4.01 W^2 N at 4m. Its wedge phase reaches 2.44 and
  2.41, and at w = 14 is still rising at 8m (2.60). On those regrown instances the two-phase
  value reaches 3.23 and 3.81 W^2 N at w = 8 and 10, while fat-thin stays
  the cheaper. The genome's hub sizes scale with m, and at w = 10 it is
  the wedge phase that grows: 0.19, 0.80 and 2.05 W^2 N at m, 2m and
  4m. It then falls to 1.88 at 8m, the two-phase value to 2.88 and
  fat-thin to 0.87. So the wedge phase rises before it levels off, and
  does not keep climbing with N.
  Where the values stand. The per-pair keyed value is O(w^2 N)
  (Theorem V). Each value before it has a family on which it grows as
  w^3 N:
  - fat-thin on the tight family (Proposition J);
  - the wedge phase on R14;
  - the fat-thin phase on R16;
  - flat start-keying and joint on R16's staggered variant (at w = 3 to
    6, with no subsets);
  - opposite-rest on R9 (through its sets of chains, counted to w = 28);
  - the value keyed per value on R18 (Lean `mixed_not_quadratic`);
  - the values keyed per value and per rest start on R19 (Lean
    `keyed_not_quadratic`);
  - the value keyed by multiplicity on R9's family with idle holders
    (Lean `mult_not_quadratic`).

  Storing rest entries as chain tries turns O2's position count into a
  value ('start-keyed tree'). A meeting value's rest patterns change only
  at run boundaries, O(w^2 N) of them in X0 order. Hash-consing finds at
  least the sharing that copying one path per change gives, O(log w) trie
  nodes. So that value is O(w^2 N log w), apart from O2's time part. On
  the staggered variant every holder's pattern is new, so the log w is
  reached there. `O2Tree.lean` proves the O(w^2 N log w) upper bound
  (`sum_sweep_tree_nodes_le`). `StaggeredStartTree.lean` proves the
  matching lower bound of k + 1 nodes per marked position, summed over
  the meeting values (`card_sweep_nodes_ge`, `sum_sweep_tree_nodes_ge`).
  It reaches the upper bound once the new patterns number w^2 N. The value keyed per value takes opposite-rest on the
  staggered variant (0.221 W^2 N at w = 6) and start-keying or joint on
  R9 (0.31 at w = 8 in the port). R18 beats it by making the three
  keyings dear at the same values: R8's subset closers, whose excess
  comes through hubs of out-degree r, stacked on copies of R9's cluster
  family. Beating it while the two-phase values stay dear as well meets
  two constraints in stacking R9 on the staggered variant instead.
  Opposite-rest keys its B contents by two-step value and rest start. So
  where every key is shared by k holders, the keys number at most a k-th
  of the holders' incidences (Lean `keys_mul_le`). It grows only where no
  two holders share both. The staggered variant shares each rest start
  among exactly w^2 holders (Lean `staggered_holders`). And R9's growth
  needs its values padded above its meeting values. Each of those meets
  half of a segment's K = 2^k chain sets, at least K / 2 two-step values
  (Lean `cluster_meeting_ge`). That padding limits R16's low-wedge
  mechanism. A holder has at most w^4 s backward meeting edges (Lean
  `holder_meet_le`), about 3 w^5 at s = 3 w - 3. Once holders are padded
  to w^3 / 2, that is at most 2 w s, about 6 w^2, per unit of degree
  (Lean `holder_meet_le_deg`). So start-keying stays cheap there. Getting
  past both needs start-keying's excess to grow with the padding: w^2
  middle hubs per holder, of out-degree near d(v). That brings in high
  wedges, and with them the two-phase values. A hub whose wedges stay
  below T has out-degree below T per chain (Lean `outdeg_lt_of_low`):
  below 4 w W with w chains at the checker's T = 4 W. A hub past that has
  a high wedge (Lean `high_wedge_of_outdeg`). Stacking on R9 pads its
  holders to about w^3 / 2. At W = w that padding reaches 4 w^2 exactly
  from w = 8 (Lean `past_eight`, `hub_high_past_eight`; below 8 it stays
  under, `below_eight`). So from w = 8 on, the hubs cannot make both
  start-keying and the two-phase values dear.
- O5. The entries of the opposite-rest value's distinct B contents are
  O(w^2 N); with Theorem Q the opposite-rest value is then O(w^2 N).
  Refuted by R9, whose count grows toward w W^2 N / 3: the entries are
  of order w^3 N, and below they are bounded by w^3 d(v) per value.
  What follows is the split that located them. Fix a rest start x5. Let Z(x5) be the meeting values that reach it
  through an x4 joined thin at x4, and Z_b(x5) those among them with an
  in-tuple in R2's chain b. Over all x5 the Z(x5) total at most w N,
  since each such x4 has at most w successors joined thin. Each B entry
  for x5 is an R2 tuple (y2, z) with z in Z(x5). Three classes of first
  contents are bounded:
  - Entries through a z processed before the querying value. Such a z
    has at most w live in-tuples (Lemma C), which only die afterwards,
    so at most w entries per pair (z, x5): w^2 N in all.
  - Contents of one entry (z, R(z, x5)). Every y2 above z shares them by
    content, so they total at most w N.
  - Contents reached through one chain b of R2. Such a B is y2's run in
    b cut to Z_b(x5). Runs of distinct values in one chain share at most
    one value (Lemma B), so the cut runs of two or more values are
    distinct. They follow one another along the chain and total at most
    2 |Z_b(x5)|, and the single ones at most |Z_b(x5)|. That is
    3 w^2 N over all b and x5.

  Open are the contents reached through two or more chains of R2. A cut
  run of two or more values identifies its y2, since two two-step values
  whose runs in one chain share two values would break Lemma B. So the
  open contents with such a cut number at most 2 w |Z(x5)| per x5, each
  with at most w chain parts: O(w^3 N). Left are the transversal
  contents, whose cuts are all single meeting values, one per chain.
  At each fixed width they are linear in N. Fix x5. In each R2 chain the
  cut pieces move monotonically with y2 and take at most 3 |Z_b(x5)|
  values, so the y2 fall into at most 3 w |Z(x5)| + 1 segments in which
  no chain's piece changes. Within a segment a content is fixed by its
  set of chains, so there are at most 2^w per segment. That is
  O(2^w w^3 N) in all, and O(N) at w = 2, with one set of two chains.
  What O5 asked is the dependence on w: the number of distinct sets of
  chains among the two-step values of one segment. R9 has every set of
  two or more chains in every segment. A y2 with no tuple
  in a chain leaves that chain's monotone path. This is participation,
  the gap that also stopped the position-only count of Q's traces in O2.

  Both open classes come down to one quantity. Split each content's
  entries by the size of their cut. Entries in a cut of two or more
  values are O(w^2 N). Such cuts in one chain belong to distinct
  two-step values, and share at most one value with the next (Lemma B).
  So they total at most 2 |Z_b(x5)| entries per x5 and chain, as in the
  one-chain class. Left are the single-value cuts of contents reached
  through two or more chains, at most w per content. A transversal
  content has nothing else, and a content with a big cut has one in
  each other chain it reaches. So O5 asked for a bound on the
  single-value cuts of multi-chain contents. The single cuts {z} of the first and
  last values of z's in-run in chain b number at most 2 per (x5, b, z),
  2 w^2 N in all. Any other y2 in that in-run has {z} as its whole run in b
  (Lemma B), so (y2, z) is thin at y2 and fat at z. Thin at y2, it is
  y2's only tuple in b. So each y2 has a fixed set T(y2) of at most w
  such meeting values, the same for every rest start. Its open entries at
  x5 are T(y2) within Z(x5), each with its view R(z, x5).
  Fat at z, the tuple dies if z is processed first, which is where
  the degree condition below enters.

  Making these entries many takes meeting values with long in-runs that
  reach many rest starts, entered from two-step values with varied sets
  of chains. Such a z enters a B only while it is unprocessed when v is,
  so d(v) >= d(z). Otherwise z is processed first, its fat in-tuples
  die, and its entries move to the first bounded class.

  Charged to that condition, the open entries are at most w^3 d(v) per
  value, 2 w^3 N in all, and R9 reaches that order. In a composite
  chain of Lemma P, an x5 at the first or last value of z's out-run
  takes at most 2 per (z, chain), so its entries are at most
  2 w^2 indeg(z) per z: 2 w^2 N. Any other x5 has z as its only value
  in that chain (Lemma B), so at most w^2 meeting values, one per
  composite chain, have its open entries. Each is unprocessed, so it
  meets at most indeg(z) <= d(z) <= d(v) two-step values, and a value
  has at most w rest starts.

  Lemma A gives every B content a coarser bound: per x5 the entries are
  at most w (|Y(x5)| + |Z(x5)|), with Y(x5) the two-step values whose B
  with x5 is not empty. So O5 would hold if the pairs
  (y2, x5) number O(w N). Lemma D bounds them by 5 w^2 N, so the first
  contents are O(w^3 N) as they stand. Versions are a further term, and
  counted per occurrence Lemma E bounds the entries by 4 w^3 N.
  Splitting each B by chain (`startkey_value` mode 'opposite2', in the
  route as 'opposite-rest split') leaves open only its top nodes, one
  entry per chain, over one-chain parts already bounded. Measured, it
  equals the whole B on every structured family. It costs more on random
  chain unions, where its parts are rarely shared: 0.115 against
  0.095 W^2 N at w = 4 over 512 values, and 0.180 against 0.152 at
  w = 5.

  Measured (`multi_base_hexagon_probe.py bsplit`), the open class is
  zero on every structured family built before R9 (tight, short, hub,
  combined, closers, staggered closers, subsets, cross), where every B
  is reached through one chain. It appears only on random instances: 0.044 W^2 N on the
  chain unions at w = 5, and over 512 values 0.020, 0.042, 0.072 and
  0.105 W^2 N for w = 4 to 7. It falls as the domain grows: at w = 5
  it is 0.042, 0.027, 0.024 and 0.014 W^2 N over 512, 1024, 2048 and
  4096 values (`bsplit sizes`). Split by cut (`bsplit chains`), most
  of it lies in big cuts, bounded above; the single-value cuts are
  0.0086, 0.0175, 0.0297 and 0.0444 W^2 N for w = 4 to 7 over 512
  values, about two fifths. Grown with the domain (`bsplit grid`, 512
  to 4096 values), they fall at every width tried: 0.0086 to 0.0020 at
  w = 4, 0.0297 to 0.0116 at w = 6, and 0.0632 to 0.0398 at w = 8. At
  w = 10 they go 0.0966, 0.1005, 0.0961 and 0.0857, peaking at 1024.
  A hill-climb on them (`multi_base_hexagon_probe.py ssearch`, m = 200,
  60 rounds) reaches 0.0105, 0.0178 and 0.0336 W^2 N for w = 4, 6 and
  8, and its best instances fall to 0.0005, 0.0012 and 0.0042 regrown
  at 4m. Random and searched instances stay small; only the built
  family of R9 reaches the bound. On O1's scaled staircase recipe
  (`bsplit recipe`) it accounts for nearly all of B, and levels off: 0.0009,
  0.010, 0.028 and 0.033 W^2 N for w = 4, 8, 12 and 16 over 400
  values. Over 800 values it is about a third of that: 0.0001, 0.0034,
  0.0081 and 0.0110 W^2 N for w = 4, 8, 12 and 16. Over 1600 values
  it is 0.0000, 0.0009, 0.0018 and 0.0024 W^2 N, and the count falls,
  not only the ratio. At w = 16 the open entries number about 434 000,
  312 000 and 128 000 over 400, 800 and 1600 values. At w = 12 they
  number about 162 000, 94 000 and 42 000. On this recipe they are a
  small-domain effect, not a term that grows with N. Their single-value
  cuts are a third or less of them: 0.0003, 0.0034, 0.0088 and
  0.0103 W^2 N over 400 values, and 0.0000, 0.0007, 0.0020 and 0.0022
  over 800. The B nodes cost at most 0.125 W^2 N on
  the families (the hub, flat as its degree grows from 16 to 128). On
  random chain unions over 512 values they reach 0.28 W^2 N, rising with
  w and falling as the domain grows. There the pairs (y2, x5) rise from
  0.008 to 0.29 W N and the entries per pair from 1.5 to 3.1. A
  hill-climb aimed at the pairs (`multi_base_hexagon_probe.py bsearch`)
  reaches 0.014, 0.037, 0.060 and 0.10 W N for w = 2 to 5 at m = 200. It
  reaches 0.0024 to 0.050 regrown at m = 400, with B costs within
  0.095 W^2 N.
- O6. The value keyed per rest start (mode 'perstart') is O(w^2 N).
  Settled: no (R19, Lean `keyed_not_quadratic`). At each value and side
  it starts from the cheapest uniform keying. It lets each rest start in
  turn take whichever of start-keying, opposite-rest and joint adds the
  fewest node costs. So at each value it costs at most what R18's
  per-value choice would there, and at most what joint keying would. It
  equals that choice on every family built before R18; on R18's it keys
  the shared closers opposite-wise and the private rest starts
  start-wise (115308 shared nodes against 181404). The search for its
  excess looked for rest starts where every holder finds all three
  keyings dear whatever the others chose, taking opposite-rest to be
  dear only where a holder's B contents are its own. R19's B contents
  are shared; they are dear only while none exists, and a choice that
  never pays more than joint keying never builds the first.
