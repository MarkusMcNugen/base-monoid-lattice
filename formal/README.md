# BaseMonoidLattice

Lean 4 proofs, over Mathlib, of the hexagon appendix of
`docs/MULTI_BASE_LATTICE.md`. Build with `lake build`. Fetch Mathlib's
compiled files first with `lake exe cache get`.

The table names what each file proves. A file that proves more than fits
in a cell has a section under
[What each file proves](#what-each-file-proves), in the same order.

| File | Proves |
|---|---|
| `LemmaA.lean` | Lemma A (width) |
| `LemmaB.lean` | Lemma B (runs) |
| `LemmaP.lean` | Lemma P (composite chains) |
| `LemmaS.lean` | Lemma S (short runs bound bicliques) |
| `LemmaT.lean` | Lemma T (shared two-step frontiers) |
| `ErdosSzekeres.lean` | Erdős and Szekeres on any finite index set |
| `LemmaG.lean` | Lemma G (product orders) |
| `LemmaGTight.lean` | Lemma G is tight: in the block order both relations have width exactly `sqrt n` |
| `CorollaryG1.lean` | Corollary G1 (separated meeting values) |
| `FatThin.lean` | the setting as a `ChainGraph`, Lemma C, Lemma D |
| `LemmaE.lean` | Lemma E (fat forward starts) |
| `Reverse.lean` | the relations read backward, Lemma F |
| `TheoremG.lean` | Theorem G (thin starts) and its mirror, Theorem I |
| `CorollaryH.lean` | Corollary H (the fat-thin value), with the value's size as the sum of the pieces its proof names |
| `TheoremLM.lean` | Theorem M and its mirror, Corollary H over fat-at-own-end thin starts, and Theorem L |
| `TheoremK.lean` | Theorem K (wedge phase, first two steps), with runs, local degree and the wedge order |
| `PropositionO.lean` | Proposition O (wedge phase, third steps and products) |
| `TheoremN.lean` | Theorem N's R nodes |
| `TheoremNU.lean` | Theorem N: the U contents and the start-keyed value |
| `TheoremQ.lean` | Theorem Q's counts |
| `CorollaryR.lean` | O5's three bounded classes and Corollary R |
| `Square.lean` | the square's degree-ordered elimination |
| `Triangles.lean` | Longer cycles: the triangles |
| `Pentagon.lean` | Longer cycles: the pentagon value |
| `DegreeOrder.lean` | the hexagon's degree order split at degree `T` |
| `Colorings.lean` | the colorings of a cycle of `k` relations |
| `ElimFat.lean` | the width-1 bound |
| `TheoremIValue.lean` | Theorem I for the whole value |
| `Spike.lean` | R2 refuted on the spike |
| `SixDomains.lean` | a family of six raw relations as one chain graph |
| `Grid.lean` | R1 refuted on the hub grid |
| `CheckerSize.lean` | the fat-thin value's size as `fat_thin_value` counts it |
| `Tight.lean` | Proposition J and R3 on the tight family |
| `SplitValue.lean` | the split value as `split_value` counts it |
| `FanIn.lean` | R4 and R6 on the fan-in hub |
| `TightSplit.lean` | R7 on the tight family with private hexagons |
| `Pyramid.lean` | the square stored along one variable |
| `CountTime.lean` | the fat-thin count's work (`fat_thin_count`) |
| `SquareWidth1.lean` | the width-1 square's construction (`square_chain_dag`) |
| `SquareDag.lean` | the width-1 square's shared DAG: the members of a sorted list with a convex property sit at a contiguous run of positions, so each alpha's full gammas (every path through them closes a cycle through the alpha) are one run of the gamma list and each gamma's betas in the alpha's run and deltas in its in-run are runs of its lists; at most four gammas carry a cycle through an alpha without being full, one straddling each end of its two runs; every span is read once by at most `2 ⌈log2 n⌉ + 1` Pyramid nodes, and the DAG, a node per atom, union and product and an edge per child, is at most `1 + 70 N + 18 N ⌈log2 N⌉` |
| `WedgePhase.lean` | the wedge phase's products as `hybrid_value` builds them |
| `HubWedge.lean` | R5 refuted on the hexagon hub |
| `ClosedWalker.lean` | R10 refuted on the closed walker family |
| `FanWalker.lean` | R11 refuted on the fanned walker family |
| `MergedWalker.lean` | R12 refuted on the merged walker family |
| `ConveyorWalker.lean` | R14 refuted on the conveyor walker family |
| `KeyedPhase.lean` | the backward-keyed wedge phase as a fold over the order |
| `PrivateConveyor.lean` | R15 refuted on the conveyor family with private first steps |
| `EnteredWalker.lean` | R13 refuted: the shared-states wedge phase on the entered walker family |
| `LowPass.lean` | the fat pass of the two-phase value's fat-thin phase |
| `ShiftLattice.lean` | R16 refuted on the shift lattice |
| `ShiftFatThin.lean` | O3's fat-thin order on R16's shift lattice |
| `ShiftGrouped.lean` | O3's grouped fat pass on R16's shift lattice |
| `StartKeyed.lean` | the start-keyed value's R entries beyond the first |
| `SubsetClosers.lean` | R8 refuted on subset closers |
| `OppositeRest.lean` | the opposite-rest value's distinct B contents |
| `ClusterRows.lean` | R9 refuted on a cluster family |
| `O5Cuts.lean` | O5's entries in cuts of two or more values |
| `O5Transversal.lean` | O5's count of contents over several chains |
| `KeyedHeads.lean` | O1's keyed wedge phase, apart from its stored contents |
| `O1Popular.lean` | O1's popularity split |
| `O4Pairs.lean` | O3's and O4's start-keyed R part, split by holders |
| `O4Separated.lean` | O4's case (c) pairs |
| `O4Cover.lean` | O4's case (c) triples `(h, z, x5)`, split by a vertex cover |
| `O4Reach.lean` | O4's case (c) bounded |
| `TheoremV.lean` | Theorem V, the per-pair keyed value `O(w^2 N)` |
| `TakenOnce.lean` | the value property every hexagon value rests on |
| `CountW2.lean` | Theorem W, counting 6-cycles in `O(w^2 N)` time (`w2_count`) |
| `CountW2Exact.lean` | Theorem W's counter is exact |
| `CountW2Total.lean` | Theorem W's counter returns the number of hexagons |
| `ValueSets.lean` | Corollary W1's x4-joined value at the set level |
| `TheoremQValue.lean` | Theorem Q whole |
| `O5Bounds.lean` | O5's coarser bounds on the opposite-rest value's B contents |
| `JointClosers.lean` | R17 refuted: the joint value is not `O(w^2 N)` |
| `MixedKeying.lean` | R18 refuted: the value keyed per value is not `O(w^2 N)` |
| `LockIn.lean` | R19 refuted: the values keyed per value and per rest start are not `O(w^2 N)` |
| `MultKeying.lean` | The value keyed by multiplicity is not `O(w^2 N)` |
| `ContentKey.lean` | O2's subset construction for the content key |
| `SharedWedge.lean` | O1's shared wedge phase (`hybrid_value share_halves`) |
| `StaggeredShift.lean` | No key per (value, meeting value) bounds the rest class by itself |
| `StaggeredStartKeyed.lean` | The same refutation, keyed per rest start |
| `StaggeredStartTree.lean` | The `log w` of O2's start-keyed tree is reached on the staggered variant |
| `FlatCycles.lean` | Width does not bound the flat `k`-cycle output for `k ≥ 4` |
| `BandCycles.lean` | Flat `k`-cycle output tracks `N w^(k - 2)` on bands |
| `UniformCycles.lean` | Flat `k`-cycle output tracks `N W^(k - 2)` on uniform data |
| `RandomWidthBurke.lean` | A discrete Burke theorem for the last-passage value |
| `RandomWidthUpper.lean` | The exact upper bound |
| `RandomWidthVariance.lean` | The value's variance is linear in the rows, by Efron-Stein over rows |
| `RandomWidthExit.lean` | The stationary value against its exits |
| `RandomWidthJoint.lean` | Means over the stationary square and its exits, in blocks |
| `RandomWidthLower.lean` | The lower bound, with no limit taken |
| `RandomWidthLimit.lean` | The limit at density `s^2`, `0 < s < 1` |
| `RandomWidthChains.lean` | The last-passage value is the longest chain |
| `RandomWidthDilworth.lean` | Dilworth's theorem in the plane |
| `RandomWidthGrid.lean` | The width of a relation as a last-passage value |
| `RandomWidthSubsets.lean` | The Bernoulli rows as a sum over relations |
| `RandomWidthLevels.lean` | Uniform relations of one size against the Bernoulli sum |
| `RandomWidthOnes.lean` | How many pairs a Bernoulli relation has |
| `RandomWidthUniform.lean` | The width of a uniformly random relation |
| `ThinCycles.lean` | Cycles of thin tuples, for every length |
| `TakenOnceK.lean` | Each cycle of any length is taken exactly once |
| `ProductsK.lean` | The two products at the taker, for cycles of every length |
| `LemmaEK.lean` | Lemma E for cycles of every length |
| `LemmaFK.lean` | Lemma F for cycles of every length |
| `PinchFamily.lean` | The pinch family: three-step frontiers grow as `N^1.5` at width 1 |
| `ForwardCheap.lean` | Cycles cheap to extend forward |
| `LightCycles.lean` | Cycles without a heavy fat end |
| `FVal.lean` | Factorized values as terms |
| `CutValue.lean` | Cycles cut into arcs, for every `k` |
| `CutArcs.lean` | Counting arc sets over a run of `L` consecutive positions |
| `CutPlans.lean` | Cut plans from sorted cuts |
| `CenterGraph.lean` | The center pairs as a chain graph of bounded width |
| `LinearValue.lean` | Factorized `k`-cycle values linear in the number of tuples, at every fixed width |
| `NoExitClasses.lean` | Cycles with no exit, or no entry, meet the exponent |
| `OneValleyClasses.lean` | Event classes with one valley meet the exponent |
| `PeakChains.lean` | The ends of arcs over a window with a labeled split form few chains |
| `PeelValue.lean` | A four-cycle value peeled pair by pair |
| `TwoValleyPeel.lean` | Two unbalanced valleys meet the exponent, under a condition on the short peak |
| `AloneClasses.lean` | Event classes with no degree condition |
| `CutFilter.lean` | Cut values of a filtered set of center cycles |
| `TopPeel.lean` | The three-valley top peel's center |
| `ValleyCuts.lean` | Valley exits of an alone pattern, read by offsets |
| `SevenCycles.lean` | The cycles of a three-valley alone class with a given top, and the 7-cycles |
| `DiagValue.lean` | The diagonal value of a four-cycle center |
| `DiagAlone.lean` | The diagonal value of an alone class cut at four offsets |
| `DiagSecond.lean` | The diagonal value charged through its far pairs |
| `ThreeValleys8.lean` | Tops of three-valley classes over eight positions |
| `EightCycles.lean` | The 8-cycles up to the three-valley corners |
| `DiagAloneMixed.lean` | The alone diagonal value with each half charged at either end |
| `Corners8.lean` | The 8-cycles up to the corners' residues |
| `FourValleys9.lean` | Four valleys over nine positions |
| `ThreeValleys9.lean` | Three valleys over nine positions, windows three long |
| `ThreeValleys9b.lean` | Three valleys over nine positions, windows two, three and four |
| `ThreeValleys9c.lean` | Three valleys over nine positions, windows two, two and five |
| `NineCycles.lean` | The 9-cycles up to the corners' residues |
| `NineCyclesValue.lean` | The 9-cycles valued with no residue |
| `TenCycles.lean` | The 10-cycles' valley counts |
| `FourValleys10.lean` | Four valleys over ten positions, windows two, three, two and three |
| `ThreeValleys10.lean` | Three valleys over ten positions, windows two, four and four |
| `ThreeValleys10b.lean` | Three valleys over ten positions, windows three, three and four |
| `ThreeValleys10c.lean` | Three valleys over ten positions, windows two, three and five |
| `ThreeValleys10d.lean` | The mirror of `ThreeValleys10c.lean`: windows two, five and three |
| `RunValleys10.lean` | Runs of three valleys two apart over ten positions |
| `TenCyclesValue.lean` | The 10-cycles given their cores |
| `SkeletonCharge.lean` | Charges through composite chains |
| `Shape224Value.lean` | The `Shape224` classes valued through the skeleton |
| `Shape233Value.lean` | The `Shape233` classes valued by a mixed rank, closing k = 8 |
| `PlanRank.lean` | Tops ranked over a family of plans |
| `TenCyclesPlan.lean` | The 10-cycles through the plan rank, given their run classes |
| `FourValleys.lean` | Four valleys valued from the diagonal |
| `ThreeValleys.lean` | Three valleys of an alone class peeled from the top |
| `BalancedSplit.lean` | A large leaf set of a valid value splits at a product subterm |
| `DigitShifts.lean` | Digit shifts whose window sums determine them |
| `DigitFamily.lean` | The digit family as a chain graph, and its cycles fixed by most of their tuples |
| `DigitBound.lean` | The digit family attains `N w^ceil((k-2)/2)` for every factorized value |
| `HubDegree.lean` | The degree order meets `N^1.5` at width 2 |
| `HubProduct.lean` | The hub's best value is one product of about `1.1 N` |
| `ShortRuns.lean` | Short runs do not bound in-degree |
| `NestedKeying.lean` | Every fixed keying is superlinear at width 2, while the best value is linear |
| `TightSharing.lean` | Sharing on the tight family |
| `SquarePartitions.lean` | Every threshold partition of the square is quadratic at width 2 |
| `JoinSide.lean` | The side a join expands from |
| `QueryRoute.lean` | Routing a query through stored pieces |
| `BipartiteWidth.lean` | A complete bipartite block is as wide as its smaller side, in any order |
| `GridProduct.lean` | The hub grid's best value is linear, one product per hub |
| `BandSharing.lean` | Sharing on bands |
| `GreedyCover.lean` | The checker's greedy chain cover, `chain_partition` |
| `GreedyBand.lean` | The checker's greedy chain cover of the band is `bandLab` |
| `TightGreedy.lean` | The checker's greedy chain cover of the tight family gives each core R3 tuple `w^3 - 1` listers |
| `Konig.lean` | Kőnig's theorem, and start-keying's case (c) by a matching |
| `StaircaseFunnel.lean` | The staircase funnel's widths |
| `PooledCaseC.lean` | The pooled case (c) family's six relations and widths |
| `CaseCPairs.lean` | The checker's case (c) classification, `start_share_split` |
| `PooledPairs.lean` | The pooled family's case (c) pairs |
| `GroupReach.lean` | Complete thin reachability |
| `PerHolder.lean` | No bound per holder on the case (c) pairs |
| `PooledForward.lean` | Pooled copies of R9's forward block |
| `HeadKey.lean` | Keying the wedge phase's state groups below the forward head is not a value |
| `R16Heavy.lean` | R16's heavy pairs are not `O(w N)` |
| `TightHeavy.lean` | The tight family's heavy pairs are not `O(w N)` |
| `R8Heavy.lean` | R8's heavy pairs are not `O(w N)` |
| `BandCaseC.lean` | The band family's case (c) pairs are not `O(w N)` |
| `BandMatching.lean` | The band family's triples and matchings |
| `BandConflict.lean` | The order conflict caps the band family's rest starts |
| `CloneCaseC.lean` | The clone family |
| `CloneMatching.lean` | The clone family's largest matching |
| `CloneLimits.lean` | The doc's clone family as `n` grows |
| `ShiftWedges.lean` | R16: every wedge on a hexagon is low |
| `StaircaseFamily.lean` | The staircase funnel as six relations |
| `StackConstraints.lean` | R18's two constraints on stacking R9 on R16's staggered variant |
| `FunnelFamily.lean` | Proposition J's funnel |
| `FunnelSize.lean` | The funnel's fat-thin size |
| `LemmaTAttained.lean` | Lemma T's bound is attained up to a constant |
| `WalkerProducts.lean` | A wedge's products, and R11's walker wedges |
| `FanExact.lean` | R11 exactly |
| `MergedExact.lean` | R12 exactly |
| `MergedThird.lean` | R12's products and third steps |
| `EnteredExact.lean` | R13's meeting states exactly |
| `EnteredMeet.lean` | R13's meeting states over the walker wedges |
| `EnteredValues.lean` | R13's meeting values |
| `EnteredSize.lean` | R13's size and limits |
| `ConveyorExact.lean` | R14 exactly |
| `PlainWalker.lean` | Theorem K's bound attained, on Theorem K's walker family |
| `ConveyorOrder.lean` | R14's order and the minimum cover |
| `SubsetSizes.lean` | The subset family's counts |
| `ClusterLaps.lean` | R9's `R1` in laps, and R8's count against `R3` |
| `TwoDimensions.lean` | Two dimensions |
| `TrackConsistency.lean` | Global consistency |
| `ConsistentCuts.lean` | Consistent cuts |
| `Containment.lean` | Containment |
| `SharedReadings.lean` | Shared readings |
| `ProjectionLemma.lean` | The projection lemma: the combined base is the trace monoid |
| `CoupledTracks.lean` | Coupled tracks |
| `TilingInvariance.lean` | Tiling invariance, in any base monoid |
| `ReadsTrace.lean` | Commuting letter values make a trace reading |
| `SynchronizedCuts.lean` | The Synchronized Cut law |
| `EdgeExtension.lean` | A joint reading extended by the open interval at each edge |
| `TrackPyramid.lean` | The k-track Pyramid |
| `CutTypes.lean` | Cut types and the Cut law on faces |
| `ClockCube.lean` | With only a clock shared, the kernels form an exact Boolean cube |
| `JointReadings.lean` | Joint readings finer than the pair of the tracks' readings |
| `AutomatonRuns.lean` | Joint readings are automata, one run per joint tuple |
| `AutomatonStates.lean` | The automaton's states |
| `AutomatonMatrices.lean` | Transfer matrices |
| `AutomatonFactor.lean` | The factorized joint value |
| `TrackCycles.lean` | Pairwise agreement and global synchronization |
| `GYOCycles.lean` | GYO acyclicity and track cycles |
| `SubsetFamily.lean` | R8 exactly: the subset family |
| `CrossFamily.lean` | The cross family |
| `ClusterFamily.lean` | R9 exactly, on the cluster family as `cluster_instance` builds it |
| `ClusterLimits.lean` | R9's cluster family as the width grows |
| `ClusterHexagons.lean` | R9's cluster family's hexagons |
| `HeldFamily.lean` | R9's held family as `held_instance` builds it |
| `O5Open.lean` | O5's open entries of order `w^3 N` |
| `WidthFacts.lean` | the width facts behind the general-theory route |
| `ValueSizeW1.lean` | Corollary W1's size |
| `ValueSetsV.lean` | Theorem V's value at the set level |
| `O2Position.lean` | O2's rest starts by position |
| `O2Split.lean` | O2's time part split by Lemma B |
| `O2Tree.lean` | O2's start-set node as a persistent balanced tree |
| `Triangle.lean` | the triangle bound of Cost of joint readings, and the pair lemma |

`ChainGraph.pass` is the set of tuples the fat-thin order processes. For
the fat-thin value it is all of `E`. For the split value's pass it is the
tuples left after splitting. Fat and thin are read from `E`'s runs either
way, so every bound applies to both.

Chain covers are arbitrary throughout, so a width bound is true for a
minimum cover. Every theorem depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## What each file proves

The files below prove more than fits in a table cell. They are in the
same order as in the table.

### `TheoremLM.lean`

Theorem M and its mirror, and Corollary H over thin starts fat at their
own end. Theorem L covers the split at far ends, and the split at far ends
limited to tuples fat at the near end.

### `TheoremN.lean`

Theorem N's R nodes. While `x5` is unprocessed, each content of
`R(z, x5)` is a fixed part plus a suffix of the tuples fat at `x4`. So:

- there are at most `2 (|fat part| + 1)` versions;
- the first contents are at most `w N`;
- all R nodes together are at most `6 w N`.

### `TheoremNU.lean`

Theorem N for the U contents. Their plain entries outside the rest class
are bounded by `w ∑ |B2| + 5 w^2 N`. The start-keyed value is at most
`26 w^2 N + 16 w N`, plus the R entries beyond the first in its distinct
U contents.

### `TheoremQ.lean`

Theorem Q's counts:

- the rest entries of the G contents, `5 w^2 N`;
- per chain pair, the pairs `(z, x5)` beyond one per `x5` (Lemmas P and
  A), `w^2 |Z|` in all.

### `CorollaryR.lean`

O5's three bounded classes:

- processed meeting values, `w^2 N`;
- one-entry contents, `w N`;
- contents through one chain: the distinct cut runs in one chain total at
  most `3 |Z|`.

Corollary R: `3 w (w N)` over all chains and rest starts.

### `Square.lean`

The square's degree-ordered elimination. Each cycle is under exactly one
key, its first value's. The value has size at most `4 w N`, within the
stated `16 N w`.

### `Triangles.lean`

Longer cycles. Take degree-ordered elimination, and count the triangles
by their closing tuples at their first value. They number at most `w N`.

### `Pentagon.lean`

Longer cycles. The pentagon value is keyed by the closing tuple, with the
two-step sides shared. It is at most `4 w N + 4 w^2 N`.

### `DegreeOrder.lean`

The hexagon's degree order, split at degree `T`. The meeting values are
at most `4 w N T` below `T`, plus `N` per value above it. At most
`2 N / (T + 1)` values are above it.

### `Colorings.lean`

The colorings of a cycle of `k` relations:

- a cycle lies in exactly one coloring;
- each instance has width 1;
- the instances' tuples total `w^(k-1) N`.

So a value linear in each instance is `O(w^5 N)` for the hexagon. A value
of `n log n` is `O(w^3 N log N)` for the square.

### `ElimFat.lean`

The width-1 bound. Take degree-ordered elimination, and count the
three-step frontiers of sides whose run has two or more values. They
number at most `4 w^2 N`, which is `4 N` at width 1.

### `TheoremIValue.lean`

Theorem I for the whole value. The fat-thin value is at most
`2 N + 10 w N + 23 w^2 N + 8 w^3 N`, with no hypothesis on degrees.

### `Spike.lean`

R2 refuted. The spike has `d^2` private hexagons, width 1 and
`N = 8 d^2 + 2 d + 3`. In every fat-thin order, weight the heavy
predecessors by their value's degree. They sum to exactly
`d (2 d^2 + 3)`. The square of that sum lies between `N^3 / 1000` and
`N^3`, so no `C w^2 N` bounds it.

The meeting values, the heavy predecessors and the weighted sum are
defined over any chain graph. Every chain graph over the naturals has a
degree order.

### `SixDomains.lean`

A family of six raw relations over the naturals, as one chain graph.
Value `x` of domain `i` is `6 x + i`, and a chain function names the
chains. The file also proves:

- the graph's degrees;
- mixed-radix arithmetic;
- that a value has no meeting value when every tuple out of domain 0 is
  fat at a value processed before it.

### `Grid.lean`

R1 refuted. The hub grid is `grid_instance(w, 1)`, with `W = w + 1`
chains per relation. In every fat-thin order the alphas go first. Each
alpha meets exactly every hub's block and its own private values. So the
meeting values total `w^2 (2 w^4 + 2 w^2 - 2 w + 2)` against
`N = w^2 (20 w^2 - 8 w + 12)`. That is between `W^2 N / 18` and
`W^2 N / 10` for `w >= 2`, and no `C W N` bounds them.

### `CheckerSize.lean`

The fat-thin value's size as `fat_thin_value` counts it. Each product is
charged:

- two per start;
- one plus its predecessors per two-step value;
- six plus its predecessors on both sides per meeting value;
- and one more.

The remainder, thin at both ends, is charged the same way in its plain
order. A product with no live closed walk charges nothing.

### `Tight.lean`

Proposition J and R3. The tight family has `w + 1` chains per relation.
Take any fat-thin order and any order of the remainder. Each alpha takes
all its hexagons in its fat-forward product. The size is exactly
`w^3 (w^2 L (w + 7) + 16 P + 2 w^3 + 2 w^2 + 4 w + 3)`. This is against
`N = 6 w^3 P + 2 w^6 + 3 w^5 + 2 w^4 + 2 w^3`. That is at least
`(2/11) w^3 N`, so no `C W^2 N` bounds it.

### `SplitValue.lean`

The split value as `split_value` counts it, in three stages:

1. the in-degree split in an order `o1`;
2. the out-degree split in an order `o2`;
3. the fat-thin order and the remainder, on what is left.

Each split takes the tuples thin at their far end. With the near-end
rule, it takes only those that are also fat at their near end. The file
also gives an increasing order for any function.

### `FanIn.lean`

R4 and R6. The fan-in hub is `fanin_instance(K, 8, fat)`, with `W = 2`
chains and threshold `4 W = 8`. Take increasing in-degree. Every value
lifted to in-degree 9 splits before the hub and lists the hub's `K`
in-neighbors. So the split value is at least `2 K^2`. That is against
`N = 15 K` for R4, and against `N = 17 K` with the near-end rule for R6.
No `C N` bounds it.

### `TightSplit.lean`

R7. The tight family here has any number `p` of private hexagons per
alpha, `w + 1` chains and threshold `4 (w + 1)`. Suppose every alpha
splits before value `0` of domain 5 and before every forward hub. Then
its near-end product lists all `w^3 L` backward meeting edges, so the
split value is at least `2 w^9`. This happens:

- in increasing in-degree at `p = 4 (w + 1)`, where
  `N = 2 w^6 + 3 w^5 + 26 w^4 + 26 w^3`;
- in decreasing in-degree at the default `p`.

No `C W^2 N` bounds it in either order. The file also gives a decreasing
order for any function.

### `Pyramid.lean`

The square stored along one variable:

- Over `n ≥ 2` leaves, every span is a disjoint union of at most
  `2 ⌈log2 n⌉` Pyramid nodes. A strict prefix or suffix of a node of
  level `K` takes at most `K`.
- At a consistent cut, a cycle whose alpha lies below the cut lies below
  it entirely.
- The stored value, as `alpha_pyramid` counts it, is at most four times
  the static value plus four per alpha.

### `CountTime.lean`

The fat-thin count's work (`fat_thin_count`) is:

- the walks of both products;
- `w` Fenwick operations of cost `L` per two-step value and per candidate
  meeting value;
- the remainder's paths both ways.

In all it is at most `4 N + 17 w N + 10 w^2 N + L w (10 w N + 8 w^2 N)`.
So 6-cycles are counted in `O(w^3 N log N)` time.

### `SquareWidth1.lean`

The width-1 square's construction (`square_chain_dag`):

- In a chain, a value's run is an interval of the values the chain uses.
- The per-gamma lists are ordered blocks.
- After the semijoin, the cycles through an alpha are exactly the paths
  `beta-gamma-delta` inside its two partner intervals.
- At most one gamma straddles each interval end.

### `WedgePhase.lean`

The wedge phase's products as `hybrid_value` builds them, with `meet`'s
default storage. The file defines:

- each half's three levels of `(value, chain)` states, each step through
  a wedge not yet done, with their predecessors;
- the products, meeting states not done;
- a wedge's size. Once the wedge has a product, its size is at least two
  per state of either half's second level.

### `HubWedge.lean`

R5 refuted. The hexagon hub is `hexagon_hub_instance(d)`, with `W = 2`.
The hub wedges at value `0` of domains 1 and 5 have local degree `2 d`.
Every wedge their walks pass has local degree at most `d + 1`. Take any
order of the high wedges non-increasing in local degree. The first hub
wedge walks all `d^2` middle values, and its product costs at least
`2 d^2` against `W L = 4 d`. So no `C W L` bounds a high wedge's product.

### `ClosedWalker.lean`

R10 refuted. The closed walker family is `closed_walker_instance(w)`,
with four blocks and its chain cover stated directly. Every walker wedge
has local degree `2 w^2 + 4 w + 1`. Every other wedge has at most
`2 w^2 + 4 w`. So in any order non-increasing in local degree, the wedges
done before a walker wedge are walkers' wedges, off its walks. Each
walker wedge finds all `w (w^2 + 4 w)` two-step states of its `y1`
useful, and one backward state. That is at least
`4 w^3 (w (w^2 + 4 w) + 1)` against `N = 16 w^4 + 52 w^3 + 8 w^2`. It is
more than `C w N` from `w = 20 C + 20`.

### `FanWalker.lean`

R11 refuted. The fanned walker family is
`fan_walker_instance(w, k, r_u, r_z)` with `r_z = w^2` and
`k = r_u = n = m w^2`, its chain cover stated directly. Every walker
wedge has local degree `2 n + 2`. Every other wedge has at most
`2 n + 1`. So in any order non-increasing in local degree, each walker
wedge pays `w^2` third steps into each of its `w^2 m` meeting states.
That is at least `w^3 n^2` third steps against
`N = 2 n^2 + n (w^3 + w^2 + 3 w + 1)`. It is more than `C w^2 N` once
`w ≥ 3 C + 4` and `m ≥ w + 2`.

### `MergedWalker.lean`

R12 refuted. The merged walker family is
`merged_walker_instance(w, k, r_u)` with `k = r_u = n ≥ w`, its chain
cover stated directly. Every walker wedge has local degree `2 n + 2`.
Every other wedge has at most `2 n + 1`. So in any order non-increasing
in local degree, each walker wedge meets all `w n` meeting values. That
is at least `w^2 n^2` summed against
`N = 2 n^2 + n (2 w^2 + 3 w + 1)`. It is more than `C w N` once
`w ≥ 3 C + 1` and `n ≥ 2 w^2 + 3 w + 1`.

### `ConveyorWalker.lean`

R14 refuted. The conveyor walker family is
`conveyor_walker_instance(w, k, r)`, its chain cover stated directly.
Hub `j` takes the blocks `p w + j` with `p + j < w`, one per chain. This
leaves the construction's counts unchanged. Every walker wedge has local
degree `r + k + w + 1`. Every other wedge has at most `r + k + w`. So in
any order non-increasing in local degree, each walker wedge meets all
`T r` hub-bound meeting values, where `2 T = w (w + 1)`. That is
`k w T r` summed against
`N = k (r + k + w) + (w^2 + T) r + 2 w k + w^2`. It is more than
`C w^2 N` for `r = k` once `w ≥ 8 C + 8` and `k ≥ 2 w^2 + 3 w`.

### `KeyedPhase.lean`

The backward-keyed wedge phase ('two-phase keyed backward',
`share_halves = 'g'`) as a fold over the order. The fold uses a store of
keys coarser than the checker's, so a lower bound on it also applies to
the checker's.

- Each item is paid in full the first time its key is stored, and one
  after that.
- A wedge whose nodes `G` are not yet stored pays them in full.
- The wedges of a set `W` pay all their nodes `G` along an order in which
  no earlier wedge shares their first level.

### `PrivateConveyor.lean`

R15 refuted. The family is
`conveyor_walker_instance(w, k, r, private=True)`, its chain cover stated
directly, with hubs as in `ConveyorWalker.lean`. Every walker wedge has
local degree `k w + r + w + 2`. Every other wedge has at most
`k w + r + w + 1`. Each walker wedge's first level is its own, so no two
share a node `G`. Take any order of distinct wedges with in-runs,
non-increasing in local degree. The backward-keyed phase pays at least
`k w^2 (w + 1) r` for the walker wedges' nodes `G`. That is more than
`C w^2 N` for `r = k w` once `w ≥ 3 C + 1` and
`k ≥ 2 w^3 + w^2 + 3 w + 1`.

### `EnteredWalker.lean`

R13 refuted. The shared-states wedge phase is 'two-phase shared states',
`share_halves = 'state'`. The file models it as a cost per wedge that
pays at least one for each forward meeting state. This is true for every
choice of which halves' first two levels, and which meeting states, are
built fresh or referenced.

The entered walker family is `entered_walker_instance(w, k, n)` with
`s = n / w`, its chain cover stated directly. Its meeting values are in
the probe's blocks of `B = ⌈(2 w - 1) s / w⌉` (`blk`), one per `x4`.
Once `k ≥ w^2`, every walker wedge has local degree `k + B + 2`, and
every wedge off the walkers' domain at most `k + B + 1`. So in any order
non-increasing in local degree, each walker wedge pays for at least
`(w - 1) s w` forward meeting states once `s ≥ 2 w`. That is
`k w^2 (w - 1) s` summed against
`N ≤ 3 k^2 + k (w^3 + w^2 + 4 w + 1)` for `s = k`. It is more than
`C w^2 N` once `w ≥ 4 C + 2` and `k ≥ w^3 + w^2 + 4 w + 1`.

### `LowPass.lean`

The fat pass of the two-phase value's fat-thin phase: `low_pass` with
`fat` set, as a fold over an order of the values.

- Each value pays one per meeting value that its pieces' walks reach
  through values with no high wedge. At a mixed value the pieces are
  split by chain pair. The value then loses its fat tuples. So a lower
  bound on the fold binds the checker's.
- More tuples alive never lowers a value's products. So take an order
  without repeats, non-increasing in degree. The values above any degree
  pay at least their products with the other such values' tuples
  removed.
- `highAt T` is the set of wedges of local degree at least `T`.

### `ShiftLattice.lean`

R16 refuted. The shift lattice is `shift_lattice(w, n)`, with its holders
padded by one run of private first steps. Its chain cover is stated
directly in `w + 1` chains, with the padding runs in a chain of their
own. There are `w` meeting values per base and chain.

- Each holder's padding lifts its degree past every other value's.
- Take any threshold `T` from `max(w + 3, 2 w + 1)` to the padding plus
  one; `4 (w + 1)` is among them. Each holder's padding wedge is high,
  and every wedge outside the holders is low.
- In any order non-increasing in degree the holders come first, each
  mixed. Each of a holder's `w^2` pieces pays for at least
  `w (w - 1) w` meeting values. That is `n w^4 (w - 1)` summed against
  `N ≤ 8 w^2 n`. It is more than `C (w + 1)^2 N` once `w ≥ 16 C + 8` and
  `n ≥ w^3`.
- `W^2` is attained at every width. At the checker's threshold the fat
  pass pays for at least `(w + 1)^2 N / 32` meeting values once `w ≥ 2`
  and `n ≥ w^3` (`fatPass_attains_sq`).

### `ShiftFatThin.lean`

O3's fat-thin order on R16's shift lattice. Take the fat-thin value as
the checker counts it (`checkerSize`), in any order non-increasing in
degree. It takes the holders first. Each holder's fat piece pays one per
backward meeting edge.

- Every meeting value of the holder's `w^2 (w - 1)` bases enters its
  backward walk through all `w` of its values of the fourth domain. So
  the holder pays `w^3 (w - 1) s` edges. Summed for `s = w` that is
  `n w^4 (w - 1)` against `N ≤ 8 w^2 n`. It is more than
  `C (w + 1)^2 N` once `w ≥ 16 C + 8` and `n ≥ w^3`.
- A holder's degree is at most `3 w` plus its padding (`out0_le`,
  `in0_le`, `deg_holder_le`). So with `3 w - 3` meeting values per base
  and chain and `w ≥ 3`, those edges are at least a fifth of Theorem G's
  `w D d(v)`, `D = w^2` (`wDd_attained`).

### `ShiftGrouped.lean`

O3's grouped fat pass on R16's shift lattice: `hybrid_value` with
`group_pairs`. A mixed value's in-chains that allow the same out-chains
share one fat piece (`groupedCost`, `groupedFat` in `LowPass.lean`).
That piece pays one per backward meeting edge. At every threshold in
`highAt_holds`'s range, each holder's in-chains allow exactly the
first-step chains. So each holder has one group and pays
`w^3 (w - 1) s` edges. Summed for `s = w` that is `n w^4 (w - 1)`. It is
more than `C (w + 1)^2 N` at `T = 4 (w + 1)` once `w ≥ 16 C + 8` and
`n ≥ w^3`.

### `StartKeyed.lean`

The start-keyed value's R entries beyond the first in its distinct U
contents (`startkey_value`, mode 'start').

- At each value's turn, take each meeting value of its walk from its fat
  forward starts over the live tuples. It is keyed with the set of its
  rest starts whose node `R(z, x5)` is not empty. The rest starts come
  from the in-tuples thin at the value and fat at the start. The node
  `R(z, x5)` is the values between, joined thin at the fourth domain.
- The checker's U contents refine this key. So the entries beyond the
  first, summed over distinct keys, bound the checker's count from below.
- A key is a meeting value with its rest starts reaching it
  (`of_mem_ukeys`).
- Keys that every value produces, with every other key of at most one
  rest start, give the count exactly (`extraDistinct_eq`).

### `SubsetClosers.lean`

R8 refuted. The subset closers family follows
`multi_base_hexagon_startkey.py subsets` in spirit, its chain cover
stated directly in `2 k + 1` chains. It has:

- `2 k` closers in pairs;
- `2^k` alphas, each taking one closer of each pair by its bits;
- a dummy on every closer;
- `2^k` meeting values per hub.

In any order non-increasing in degree the alphas come first. Each has its
`k` closers as its rest starts, and keys every meeting value with that
set. That gives `(2 k)^2 4^k (k - 1)` entries against `N ≤ 5 · 4^k`. It
is more than `C (2 k + 1)^2 N` once `k ≥ 12 C + 25`.

### `OppositeRest.lean`

The opposite-rest value's distinct B contents (`startkey_value`, mode
'opposite'). At each value's turn, take each forward two-step value `y2`
of its fat walk over the live tuples, and each rest start `x5`. Then
`B(y2, x5)` contains the pairs `(z, R(z, x5))` over the meeting values
after `y2` with `R(z, x5)` not empty. `bEntries` sums the sizes of the
distinct contents.

### `ClusterRows.lean`

R9 refuted. The cluster family follows
`multi_base_hexagon_startkey.py cluster` in spirit, its chain cover
stated directly in `2 k + 1` chains. It has:

- `2 k` chains of `R2`, and segments;
- `(2 k)^2` holders, each reaching every two-step value through a band
  of `2 k` shared values `y1`;
- two-step values `(s, p)` for `p < 2^k`, which meet in segment `s` the
  chains picked one from each pair by the bits of `p`;
- `2 k` private rest starts per holder, with one value of the fourth
  domain per chain joined thin there.

In any order non-increasing in degree, every holder has a B content of
its own with `k` entries at each rest start, segment and set. That gives
`(2 k)^4 2^k k` entries against `N ≤ 13 k^2 2^k`. It is more than
`C (2 k + 1)^2 N` once `k ≥ 8 C + 22`.

### `O5Cuts.lean`

O5's entries in cuts of two or more values:

- In one chain of `R2`, cut the two-step values' runs to the meeting
  values `Z`. The cuts that have two or more values have at most `2 |Z|`
  entries, counted per two-step value. This is because a meeting value
  lies in at most two such cuts (Lemma B). So there are at most
  `2 w |Z(x5)|` per rest start over the `w` chains.
- At most `|Z|` two-step values have such a cut in one chain. So the open
  contents with one number at most `w |Z(x5)|` per rest start.
- At most two two-step values are the first or last of a meeting value's
  in-run in a chain. So those single cuts number at most two per rest
  start, chain and meeting value.

### `O5Transversal.lean`

O5's count of contents over several chains:

- In a chain, a later nonempty cut lies wholly above an earlier one. So a
  chain's cut never returns to a value it has left. It is fixed by how
  many distinct nonempty cuts have appeared so far.
- Those counts move along a monotone path and take at most `1 + Σ R b`
  values.
- Add the set of chains whose cut is not empty. Then the distinct
  contents of the two-step values number at most
  `2^w (1 + Σ R b) ≤ 2^w (1 + 3 Σ |Z b|)` per rest start, with
  Corollary R. This is O5's `O(2^w w^3 N)`.

### `KeyedHeads.lean`

O1's keyed wedge phase ('two-phase keyed backward'), apart from its
stored contents:

- A wedge's forward head is its first level twice, and each second-level
  state with its predecessors. It costs at most twice the tuples its
  forward walk pays for in its first two steps. That is the per-wedge
  quantity Theorem K sums over the high wedges (`headF_le`).
- Re-index to Theorem K's form (`sum_wedges_outRun`). Then sum the
  forward heads over the high wedges, each with the high wedges before it
  done. They cost at most `2 (w N + 4 w^2 N)` (`sum_headF_le`).
- Theorem K read backward through the reversed relations
  (`theoremK_back`) bounds the backward heads the same way (`headB_le`,
  `sum_headB_le`). It bounds the backward two-step states, one reference
  each, by `w N + 4 w^2 N` (`card_wb2_le`, `sum_card_wb2_le`).
- There are at most `w N` high wedges (`card_highWedges_le`). One per
  wedge, plus each wedge's two heads and its references, cost at most
  `w N + 5 (w N + 4 w^2 N)` (`keyed_heads_refs_le`).

### `O1Popular.lean`

O1's popularity split:

- Take wedges with meeting values in `Z`. The meeting values met by at
  most `W^2` wedges add at most `W^2` each. The rest add at most `C W L`
  per wedge. So the meeting values summed are at most
  `W^2 |Z| + C W ∑ L` (`sum_meet_popularity_le`).
- Over the high wedges, each with the high wedges before it done, that is
  at most `(2 + 2 C) W^2 N` for `w ≤ W`. This uses that a meeting value
  has a tuple (`deg_pos_of_mem_meetVals`, `sum_meetVals_popularity_le`).
- A wedge's products are at most `w` times its backward third steps
  (`card_products_le`).
- A value whose wedges through one in-chain stay below `T` has out-degree
  at most `w (T - 1)` (`outdeg_le_of_low`).

### `O4Pairs.lean`

O3's and O4's start-keyed R part, split by holders:

- At a meeting value, take the rest tuples from the heavy starts, those
  with more than `2 W` holders. They are at most `2 W` times the holders
  that have one: Lemma A against each heavy start's own `2 W + 1`
  (`heavy_part_le`). So over the meeting values they are at most `2 W`
  times the (holder, meeting value) pairs in heavy pairs
  (`heavy_part_sum_le`).
- The light pairs cost at most `2 W w |R3|` counted per `x4` joining them
  (`light_x4_le`). Counted per holder they cost `2 W (w N)`
  (`light_pairs_le`).
- Keying start-wise the rest starts with at most `W` holders pays at most
  `W (w N)` (`multiplicity_le`).
- Case (c), by Lemma A, is at most `W (|Y| + |Z| - 1)` (`casec_le`). The
  `Y(x5)` total at most `w` times the holders' frontiers
  (`casec_Y_sum_le`).
- Fat-thin's heavy rest class is at most `W` times the pairs plus `W k`
  times the degrees (`fatthin_heavy_le`). There are at most `w d` values
  behind `w` starts of in-degree at most `d` (`card_behind_starts_le`).

### `O4Separated.lean`

O4's case (c) pairs:

- Holders with nonempty, pairwise disjoint witness sets inject into them
  (`card_le_of_disjoint`). So a heavy separated pair has at most
  `indeg(z)` holders.
- A meeting value reaches at most `W` times its `R3` out-degree rest
  starts through `x4` joined thin (`card_reached_starts_le`).
- So the case (c) pairs are at most `W ∑ |Y z| o z`
  (`separated_pairs_le`).
- Per rest start, heavy meeting values with more than `2 W` tuples from
  `Y` take at most `2 W |Y|` of them, by Lemma A (`heavy_in_le`).

### `O4Cover.lean`

O4's case (c) triples `(h, z, x5)`, split by a vertex cover. Join each
triple's `(h, z)` to its `(y h z, x5)`.

- For any cover `CU`, `CV` of these joins, the triples number at most
  `2 W |Pc| + W |CU| + W |CV|` (`triples_le_cover`). Those covered at
  `(h, z)` are distinct `R5` tuples between `z`'s rest starts and covered
  holders (`triples_at_z_le`). The rest are distinct `R2` tuples between
  `x5`'s covered two-step values and meeting values, since separation
  makes `y h z` determine `h` (`triples_at_x5_le`).
- Fibers of a set over any keys total at most its size
  (`sum_fiber_card_le`).
- Off the double hubs, the triples are at most `c W^2` times the sum of
  `R3` out-degrees and `R2` in-degrees (`triples_off_double_hubs_le`).
  Off the double hubs means at meeting values with at most `c W`
  in-neighbors or at most `c W^2` heavy separated rest starts.
- Fact A: holders with disjoint two-step witnesses built from their first
  steps have disjoint first steps (`first_steps_disjoint`).
- Double counting: at least `m` first steps per rest start and at most
  `M` rest starts per first step give `m |X| <= M |Fs|`. So a meeting
  value with `|X|` heavy separated rest starts is fed by at least
  `(2 W + 1) |X| / (2 W^2)` first steps (`hub_first_steps_le`).

### `O4Reach.lean`

O4's case (c) bounded:

- Through one chain of `R3` and one of `R4`, the pairs `(z, x5)` reached
  through an `x4` joined thin at `x4` form a chain (`thinReach`,
  `mem_thinReach`, `thinReach_isChain`). So `W3 W4` chains cover the thin
  reachability over `W3` and `W4` chains (`thinReach_cover`).
- Lemma A weighted by layers: over a relation covered by `K` chains, the
  sum of `min (a x) (b y)` is at most `K` times the sums of `a` and `b`
  (`sum_min_le`, with `sum_layers_eq`, `sum_layers_le`).
- So take heavy separated pairs, each with at most as many holders as
  `z`'s `R2` in-degree and `x5`'s `R5` out-degree. They have at most
  `W3 W4 (|R2| + |R5|)` holders in all (`casec_reach_le`).

### `TheoremV.lean`

Theorem V, the per-pair keyed value `O(w^2 N)`:

- A value has at most two out-tuples per chain fat at their second value
  (`card_fat_from_le`, Lemma B read backward). So it has at most `2 w^2`
  fat-headed joining pairs (`card_fat_thin_from_le`).
- The opposite-wise pairs' B nodes are stored as lists ordered by when
  their entries die. They contain exactly the live paths (`bPaths_eq`).
  Each version is a suffix or a stack top, since an entry is present over
  a window of time the order fixes (`rF_eq_pre`, `rF_eq_post`,
  `mem_fPre_iff`, `mem_fPost_iff`, `mem_sCells_iff`).
- Key per pair by holders against two-step values, times one plus the
  fat-headed joining values (`Opp`, `pair_cost_le`). Then the rest
  class's start entries and list cells are at most `8 w^2 N`
  (`theoremV_rest`). The proof goes through `sum_pairMin_le` per domain,
  with `casec_reach_le`, `sum_pairY_pairS_le` and `sum_sCellCount_le`.
- The whole value is at most `59 w^2 N + 18 w N` (`theoremV`, with
  Theorem N, `sum_uses_le` and Theorem Q).
- Both are also proved read backward (`theoremV_rest_reverse`,
  `theoremV_reverse`).

### `TakenOnce.lean`

The value property every hexagon value rests on. A hexagon is a value per
domain, joined by tuples of the pass.

- In the fat-thin order, a hexagon that uses a fat tuple is taken at
  exactly one of its values. That value is the first in the order at
  which it uses one, with all six tuples live there (`taken_once`). It is
  taken in exactly one of the two products (`taken_iff_products`).
- A hexagon that uses no fat tuple is taken nowhere. It belongs to the
  all-thin remainder: thin at both ends and live at every turn
  (`not_taken_of_thin`, `thin_iff`, `live_of_thin`).
- So the size of any set of hexagons is the number taken at each value,
  summed over the values, plus its all-thin hexagons
  (`card_hexagons_eq`, the checkers' `held == cycle_count`).
- In the per-pair keyed value, a hexagon taken in the first product
  follows exactly one route (`routes_partition`). It lies in `B(y2, x5)`
  at a turn using it exactly when its rest pair is keyed opposite-wise
  (`mem_bPaths_of_taken`, `taken_of_mem_bPaths`).

### `CountW2.lean`

Theorem W, counting 6-cycles in `O(w^2 N)` time (`w2_count`). One
product's work is:

- its walks and 2-paths;
- the forward meeting edges (Lemma E);
- full reads behind fat backward starts (Lemma F);
- full reads at endpoint values (`sum_endReads_le`): at most `2 w^2`
  unprocessed values of degree at most `d(v)` per value, `4 w^2 N`;
- full reads behind starts thin at both ends (`sum_thinReads_le`), each
  tuple read at most `w^2` times;
- at most `w` reads per rest 2-path;
- the S lists (`sum_sLists_le`, `2 w^2 N` by fat heads), built and passed
  once;
- one S read per forward two-step value and thin backward start
  (Theorem Q).

That is at most `2 N + 10 w N + 27 w^2 N` (`countSideW2_le`). Add the
thin-forward product read backward and the all-thin remainder. The total
is at most `6 N + 22 w N + 56 w^2 N` (`countW2_le`).

### `CountW2Exact.lean`

Theorem W's counter is exact. Take any tuples `A` and any filter on the
backward starts.

- The fat-forward product's hexagons at `v` are a sum over the five other
  values (`prodCount`). They factor along the path into `g`, then `f`,
  then the reads at `x4` (`prodCount_eq_reads`).
- Each 2-path's reads are the counter's, plus, on a rest 2-path, those fat
  at `x4` (`reads_split`).
- Those regroup by two-step value as `g(y2)` times the S paths of
  `(y2, x5)` (`fat_reads_regroup`).

So the counter's sum equals the product's hexagon count
(`prodCount_eq_counted`).

### `CountW2Total.lean`

Theorem W's counter returns the number of hexagons:

- Read from `v = x i`, a hexagon is `v` and its five values after it
  (`tail5`). Five values closing a path through `v` rebuild one
  (`ofTail`), each value one domain on (`dom_ofTail`).
- So the hexagons taken at `v` in the fat-forward product are the
  counter's paths at `v` (`card_takenFat_eq`). Those in the thin-forward
  product are its paths on the relations read backward, with the backward
  starts thin at `v` (`card_takenThin_eq`).
- Summed over the values, these are the hexagons using a fat tuple
  (`sum_taken_eq`, `card_hexagons_eq_counted`).
- The all-thin remainder is counted in its own injective order, by
  meeting 3-paths of tuples thin at both ends (`remCount_eq_card`). It
  counts each all-thin hexagon once, at its first value
  (`card_thinHexagons_eq`, `card_thinFirst_eq`).

So the counter's total is the number of hexagons
(`card_hexagons_eq_w2count`).

### `ValueSets.lean`

Corollary W1's x4-joined value at the set level. Each node stands for a
set of partial paths, built from its children's by unions and products
(`gSet`, `fSet`, `xSet`, `sSet`, `rootSet`):

- `G(y2)` is the first steps;
- `F(z)` is `y2` times `G(y2)`;
- `X(x4)` is `z` times `F(z)` over the in-tuples a backward 2-path reads;
- the S cells are the pairs `(z, x4)` of the S paths of `(y2, x5)`;
- the root is a product per backward 2-path and per S read.

Then:

- The root stands for exactly the product's paths, over any tuples and
  start filter (`rootSet_eq`).
- Every union is disjoint: its entries include their index
  (`pairwiseDisjoint_of_key`), and no 2-path entry contains an S entry's
  path (`disjoint_rootPath_rootS`). So each node's size is the counter's
  number there (`card_gSet`, `card_fSet`, `card_xSet`, `card_sSet`,
  `card_rootSet`).
- At a turn no later than `x5`'s, the S cells are a suffix of one list
  ordered by death (`mem_sSet_liveAt_iff`, `pos_le_of_restStart`).
- The all-thin remainder's value meets backward and forward walks at `z`
  the same way (`remRoot_eq`, `card_remFwd3`, `card_remBwd3`,
  `card_remRoot`).
- Take the roots over every value and tag, both products' and the
  remainder's, as one disjoint union (`roots`, `card_roots`). Read as
  hexagons through `ofTail`, they are exactly the hexagons, each once
  (`roots_bijOn`).

### `TheoremQValue.lean`

Theorem Q whole:

- The opposite-rest value's parts other than its B contents are at most
  `31 w^2 N + 16 w N` (`theoremQ`). These parts are Theorem N's bounded
  parts, less the U nodes' R entries, with the G nodes' rest entries.
- Its B contents of one entry, a meeting value with a version of
  `R(z, x5)`, number at most `4 w N` (`oneEntryContents`,
  `card_oneEntryContents_le`, through `card_Rnode_versions` and
  `sum_card_Rbase_le`).

### `O5Bounds.lean`

O5's coarser bounds on the opposite-rest value's B contents:

- The meeting values `Z(x5)` reaching a rest start through an `x4` joined
  thin total at most `w N` (`Zset`, `sum_card_Zset_le`).
- The B entries for `x5` from any two-step values `Y` lie in one
  relation. By Lemma A they are at most `w (|Y| + |Z(x5)|)` (`bTuples`,
  `card_bTuples_le`).
- The pairs `(y2, x5)` the value uses number at most `5 w^2 N` (`Yused`,
  `sum_card_Yused_le`). So the first contents are at most
  `5 w^3 N + w^2 N` (`sum_bTuples_le`).
- Counted per occurrence, they are at most `4 w^3 N` by Lemma E (`bLive`,
  `sum_bLive_le`).

### `JointClosers.lean`

R17 refuted: the joint value is not `O(w^2 N)`.

- Its `U(z)` at a value contains each `x4` after `z` that reaches one of
  the value's starts, with the node of the starts it reaches
  (`startsFrom`, `jointU`, `jointContents`, `jointDistinct`).
- On R8's subset closers family, every value of the fourth domain reaches
  exactly alpha `a`'s closers (`startsFrom_alpha`). So each of a meeting
  value's `2 k` values comes with `a`'s closer set (`mem_jointU_alpha`,
  `jointU_snd`, `card_jointU_alpha`). That is a distinct content per
  alpha and meeting value.
- That gives at least `2 k (2 k)^2 r M` entries (`joint_ge`). It is more
  than `C (2 k + 1)^2 N` once `k ≥ 12 C + 25` (`joint_not_quadratic`).

### `MixedKeying.lean`

R18 refuted: the value keyed per value is not `O(w^2 N)`. At each value,
the file counts the contents each keying makes that no value before it
can have made (`preds`), at one plus two per entry (`startNew`,
`jointNew`, `oppNew`):

- start-keyed U contents under their key;
- B contents;
- joint U contents whose starts feed no earlier value.

Over the values it takes the cheapest of the three (`mixedLB`).

The family has `M = Q (2 l)^2` holders. They are at once R8's alphas over
`k` pairs of closers and the holders of `Q` disjoint copies of R9's
cluster family. Its cover is stated directly in `2 k + 2 l + 1` chains
(`ch`, `ch_chain`).

- In any order non-increasing in degree the holders come first
  (`deg_le`, `deg_holder`, `mem_live_holder`).
- At holder `a`, start-keying keys each of R8's meeting values with `a`'s
  closer set (`rset_holder`, `mem_ukeys_holder`).
- Joint keying pairs each of its `2 k` values of the fourth domain with
  that set (`startsFrom_holder`, `mem_jointU_holder`,
  `jointU_snd_holder`).
- Opposite-rest has a B content of `l` entries per private rest start,
  segment and set (`Bc`, `card_Bc`, `Bc_inj`).
- Only holder `a` takes all its closers or any of its private rest starts
  (`owns_S`, `owns_Bc`). So each keying adds at least
  `(2 k)^2 r (2 k + 1)`, `(2 k)^2 r (4 k + 1)` and
  `(2 l)^2 2^l (2 l + 1)` (`startNew_ge`, `jointNew_ge`, `oppNew_ge`,
  `mixedLB_ge`).

With `k = l`, `Q = k^2` and `r = 2^k`, that is more than
`C (4 k + 1)^2 N` once `k ≥ 24 C + 30` (`card_N_le`,
`mixed_not_quadratic`).

### `LockIn.lean`

R19 refuted: the values keyed per value and per rest start are not
`O(w^2 N)`. The file models the checker's join on a value's backward side
under any keying of its rest starts: `0` start, `1` opposite, `2` joint.
The model has:

- its frontier nodes, start- and opposite-keyed R nodes, U nodes, B nodes
  and joins by content (`KNode`, `kept`, `opp`, `reach`, `uCont`, `gU`,
  `gB`, `kNodes`);
- the price of a keying over the nodes already shared (`kCost`);
- the nodes the values before a turn have added (`kStore`).

A second model covers an alpha's nodes under a keying of its closers
(`Content`, `made`, `cost`). In it, while no B node exists, keying a
closer opposite-wise costs more than joint keying (`cost_ops_gt`,
`cost_joint_le`). So take any run in any order where each choice costs at
most joint keying's. No alpha keys a closer opposite-wise, and each alpha
adds `H r (2 k + 1)` (`lockIn`).

The family is R8's subset closers, with each meeting value reached from
three hubs (`band`, `sum_band_ge`) and each value of the fourth domain
feeding one closer. Its cover is stated directly in `2 k + 1` chains
(`ch_chain`).

- In any order non-increasing in degree, only alphas come before an alpha
  (`deg_le`, `deg_alpha`, `before_alpha`).
- At an alpha's turn its rest starts are its closers, and its two-step
  values are the hubs. Each R node is the one value between its ends, and
  each B node is its hub's band (`restStarts_alpha`, `fwdTwo_alpha`,
  `rIn_alpha`, `bnode_alpha`).
- The join's nodes there are the model's under a translation (`tr`,
  `tr_inj`, `tr_size`, `kNodes_alpha`, `kStore_alpha`). The translation
  is one to one on the nodes alphas add, and preserves their entries. So
  the price is the model's cost (`kCost_alpha`).

With `2^k` alphas and `r = 2^k`, that is more than `C (2 k + 1)^2 N` once
`k ≥ 6 C + 25` (`run_ge`, `bound_lt`, `keyed_not_quadratic`).

### `MultKeying.lean`

The value keyed by multiplicity is not `O(w^2 N)`. The file models the
opposite-rest pass. For each rest start, the pass records the values
holding it on a backward side that runs at their turn (`holders`). The
file counts the B contents the value adds for rest starts held by more
values than its threshold (`multB`), and their entries (`multEntries`).

The family is R9's cluster family as `ClusterRows` states it, with
`2 k + 1` idle values after each holder. Each idle value is joined to the
holder's rest starts, and runs fat into dead ends of its own. The cover
is stated directly in `2 k + 1` chains (`rel`, `ch`, `ch_chain`). No
antichain of a relation exceeds the cover (`antichain_card_le`).

- In any order non-increasing in degree, only holders come before a
  holder (`deg_le`, `deg_holder`, `before_holder`).
- Every idle value comes before its holder's rest starts (`deg_idle`,
  `deg_restStart`). At its turn it holds each of them by a tuple thin at
  it, with its dead-end run fat at it and thin at the dead end
  (`hi_unique`, `idle_mem_holders`). So every rest start is held by
  `2 k + 2` values (`card_holders`).
- At each holder the B contents are R9's (`mem_restStarts_holder`,
  `mem_fwdTwo_holder`, `mem_rIn_holder`, `Bc`, `card_Bc`, `Bc_inj`,
  `mem_multB_holder`). That gives at least `(2 k)^2 (2 k) (2 k) 2^k k`
  entries (`multEntries_ge`).

This is more than `C (2 k + 1)^2 N` once `k ≥ 8 C + 22`, for any
threshold the size of an antichain of a relation (`card_N_le`,
`mult_not_quadratic`).

### `ContentKey.lean`

O2's subset construction for the content key. The content key is the
checker's unions of Q references keyed by content (`qTrace`, `qRefs`,
`qContents`, `qAll`, `contentKey`). The forward side is the backward side
read backward (`qContentsF`).

The family has `B` blocks of `2 h` chains. Each block has one meeting
value per set of the second `h` chains, and one value per set of the
first. Each value is padded past the block's two-step hub. The cover is
stated directly in `2 h + 2` chains (`rel`, `ch`, `ch_chain`).

- In any order non-increasing in degree, only values come before a value
  (`deg_le`, `deg_value`, `before_value`, `mem_live_value`).
- No value makes a nonempty union on its forward side, and none outside
  the values makes one on its backward side (`qContentsF_empty`,
  `qContents_other`).
- At value `b 2^h + t`, the unions are exactly the contents at its
  block's meeting values, one entry per chain of either set
  (`mem_restStarts_value`, `mem_fwdMeet_value`, `mem_qTrace_value`,
  `qRefs_value`, `qContents_value`, `content`).
- A nonempty union names its block and its two sets (`card_content`,
  `content_inj`). Each of the `h` bits is set in half the sets
  (`two_mul_sum_popc`).

So the content key is exactly `B (4^h (h - 1) + 1)` for `h ≥ 2`
(`sum_pairs`, `sum_kset`, `contentKey_eq`). The padding adds more than
`3 4^h` tuples a block, so the key is at most `(h - 1) N / 3 + B`
(`card_N_ge`, `contentKey_le`).

### `SharedWedge.lean`

O1's shared wedge phase (`hybrid_value share_halves`): its reduction,
with two corrections.

- A wedge with a product pays, for each half, one reference or the head
  in full (`sharedHeads`, `sharedHeads_le`). So over the high wedges,
  each with the high wedges before it done (`highW`, `doneAt`), the heads
  cost at most `4 (w N + 4 w^2 N)`, whatever is shared
  (`shared_heads_le`).
- An interior walker is one whose out-run in its chain is one value `u`.
  Its second level is `u`'s out-tuples in the chains still allowed there
  (`contAllowed`, `mem_wf2_single`), at most `u`'s out-degree
  (`card_wf2_single_le`). For one in-chain, those sets shrink as the
  wedges are done, and there are at most `w + 1` of them
  (`card_nested_le`, `card_allowedIn_le`).
- Take a value's wedges of equal local degree in one order of their
  out-chains for every in-chain. Then its done sets are closed downward
  in one order of its out-chains (`doneAt_down`). So the sets still
  allowed there are nested, at most `w + 1` (`allowedSets`,
  `card_allowedSets_le`). Second levels stored once per value and allowed
  set total at most `(w + 1) N` (`sum_stored_le`).
- Lemma A on each pair of chains and each relation bounds a step's
  predecessors from `U`, summed over `M`, by `w |U| + w |M|`
  (`predPairs`, `outClass`, `inClass`, `sum_fpreds_eq`,
  `sum_card_outClass_le`, `sum_card_inClass_le`, `sum_fpreds_le`).
- With merged products, a meeting value is one product unless a done
  chain pair splits it (`Split`, `mergedProducts`). So a wedge's products
  are at least its meeting values and at most its chain-pair products.
  They are exactly its meeting values when none is split
  (`card_meetVals_le_merged`, `merged_le_card_products`,
  `merged_eq_of_noSplit`).
- A half's needed states have the meeting values as their values, one
  grouped node each (`needF_image_fst`, `needB_image_fst`).

### `StaggeredShift.lean`

No key per (value, meeting value) bounds the rest class by itself, with
no subsets. The family is R16's staggered shift lattice:
`shift_lattice(w, n, stagger=True)` in `ShiftLattice.lean`'s indexing,
with `w` meeting values per base and chain.

- A value `q` of the fourth domain joins the rest starts
  `q / w + e (w + 1)`. Holder `i` holds `i / w + w^2 + a`, one more once
  `w ≤ i % w + a` (`start`, `rel`, `ch`, `ch_chain`). So the holders of a
  run each miss a different start of their window.
- The degrees are the shift lattice's. In any order non-increasing in
  degree the holders come first (`deg_le`, `deg_holder`, `deg_idle`,
  `before_holder`, `mem_live_holder`).
- At holder `i`'s turn it meets every base from `i` to `i + w^3 - 1`
  (`mem_fwdMeet_holder`). The joint value's `U(z)` contains each value
  after `z`, with the holder's starts it reaches
  (`mem_startsFrom_holder`, `mem_after_holder`, `mem_jointU`).
- A run meets the window once, and a base's runs meet it at `w` different
  values (`tw`, `tw_spec`, `tw_inj`, `exists_start`, `start_ne`). So an
  interior content has at least `w - 1` entries (`card_jointU_ge`).
- Two holders with one content there have runs at most two apart, and are
  one holder within a run (`run_le`, `miss_notMem`, `same_run`). So there
  are at most five indices per content (`key_fiber`, `card_fiber_le`).

So `(w - 1) |idx| ≤ 5` times the distinct U contents' entries
(`joint_ge`). That is more than `C (w + 1)^2 N` once `w ≥ 80 C + 8` and
`n ≥ w^3` (`card_N_le`, `card_N_le8`, `joint_not_quadratic`).

### `StaggeredStartKeyed.lean`

The same refutation keyed per rest start, with no subsets, on R16's
staggered shift lattice in the `StaggeredShift.lean` indexing.

- The start-keyed value's `U(z)` contains each rest start before `z` that
  reaches it through a thin `x4` (`rset`, from `restStarts` filtered by
  `FatOut` and `rIn`).
- At an interior holder `i`'s turn, every one of its `w` rest starts
  `6 (start w i a) + 5` runs fat and thin the right way into it (`k5`,
  `exists_shared_holder`, `fatOut_rest`, `notFatIn_rest`). The joining
  `x4` is thin, because a fat one would reread the holder's own
  fourth-domain value (`k4`, `rel4_thin_of_edge`).
- Index the interior holders `(p + w, c)` with their windows, so that
  every index has such a holder (`sidx`, `sidx_facts`, `card_sidx`). A
  run meets the window once at `w` values (`mem_rset_tw`). So a content
  has at least `w - 1` entries (`card_rset_ge`).
- A content reads back only rest starts `6 (start w i' a) + 5`
  (`rset_start`). So two holders with one content have runs at most two
  apart, and are one holder within a run (`run_le_rset`,
  `miss_notMem_rset`, `same_run_rset`). There are at most five indices
  per content (`skey_fiber`, `card_sfiber_le`).

So `(w - 2) |sidx| ≤ 5` times the distinct U contents' entries
(`skey_mem`, `skey_card`, `startKeyed_ge`). That is more than
`C (w + 1)^2 N` once `w ≥ 80 C + 8` and `n ≥ w^3` (`card_N_le8`,
`cubic_lt2`, `startKeyed_not_quadratic`).

### `StaggeredStartTree.lean`

The `log w` of O2's start-keyed tree is reached on the staggered variant.
The lower bound matches `O2Tree.lean`'s `sum_sweep_tree_nodes_le`.

- Take a persistent depth-`k` tree storing `S` marked positions. Each
  position has a leaf `leaf t < 2^k` whose value no other marked version
  repeats. The tree has at least `(k + 1) |S|` distinct nodes: one per
  level on each marked leaf's root path, distinct across levels and
  across `S` (`card_sweep_nodes_ge`).
- So over the meeting values, when each `z`'s marked positions have
  patterns new within `z`, the stored tree nodes number at least
  `(k + 1) ∑_z |Smk z|` (`sum_sweep_tree_nodes_ge`).
- At `Θ(w^2 N)` new patterns this reaches the `O(w^2 N log w)` upper
  bound. Every holder's pattern is new, so hash-consing shares nothing
  more.

### `FlatCycles.lean`

Width does not bound the flat `k`-cycle output for `k ≥ 4`:

- The `k`-cycles through relations `R 0, …, R (k - 1)` are the value
  tuples with `(x i, x (i + 1)) ∈ R i` around the cycle (`cycles`).
- The rectangle relations are `R 0 = {(a, 0)}`, `R 1 = {(0, c)}`,
  `R 2 = {(c, 0)}`, `{(0, 0)}` between, and `R (k - 1) = {(0, a)}`, for
  `a, c < m` (`rel`).
- Each is one monotone chain (`chain_image`, `chain_rel`), with at most
  `m` tuples (`card_rel_le`).
- They have the `m^2` cycles `(a, 0, c, 0, …, 0)` (`cyc`, `cyc_mem`,
  `card_cycles_ge`). That is more than `C` times their tuples once
  `m = C k + 1` (`width_not_bound`).

### `BandCycles.lean`

Flat `k`-cycle output tracks `N w^(k - 2)` on bands:

- A relation's width is the fewest chains covering it (`CoveredBy`,
  `width`, `coveredBy_width`, `width_le`).
- The band on `m` values is the pairs with `|i - j| < w` (`band`,
  `mem_band`). It has width exactly `w` (`width_band`). Its diagonals
  taken two by two give `w` chains (`bandChain`, `band_coveredBy`), and
  its anti-diagonal is an antichain of `w` pairs (`band_width_ge`). It
  has between `(m - w) w` and `2 m w` pairs (`card_band_ge`,
  `card_band_le`).
- A cycle through it is fixed by its first value and `k - 1` steps of
  `2 w` offsets each. So there are at most `m (2 w)^(k - 1)` cycles
  (`step_mem`, `card_bandCycles_le`).
- Every start below `m - k w`, with steps below `w / (k - 1)`, closes
  one. So there are at least `(m - k w) (w / (k - 1))^(k - 1)` (`stepAt`,
  `climb`, `card_bandCycles_ge`).
- Take `N = k |band|`, `w ≥ k - 1` and `m ≥ 2 k w`. Then the output lies
  between `N w^(k - 2) / (4 k (2 (k - 1))^(k - 1))` and
  `2^k N w^(k - 2) / k` (`band_tracks`).

### `UniformCycles.lean`

Flat `k`-cycle output tracks `N W^(k - 2)` on uniform data. Each relation
is a uniformly drawn set of `s` of the `m^2` pairs (`pairs`, `fams`,
`count`).

- The draws' outputs sum to `m^k C(m^2 - 1, s - 1)^k` (`count_eq`,
  `sum_fams_prod`, `card_filter_superset`, `card_mem`, `sum_count`). So
  the mean output is `m^k (s / m^2)^k` (`mean_eq`).
- A set contains two given pairs at most as often as independent draws
  would (`card_mem2`, `bt_le`). The tuple pairs sharing a position's pair
  number `k m^(2 k - 2)` (`card_fix2`, `card_shared`). So the squared
  outputs exceed the squared mean by at most
  `k m^(2 k - 2) C(m^2 - 1, s - 1)^k` per draw (`sum_count_sq`,
  `var_bound`).
- By Chebyshev (`chebyshev`), the draws outside half to one and a half
  times the mean (`bad`) are at most a `4 k / (m^2 ρ^k)` share,
  `ρ = s / m^2` (`card_bad_le`).
- Every draw's width `W` is its widest relation's. It has `W ≤ m` by the
  rows, and `s ≤ W (2 m - 1)` by Lemma A (`coveredBy_rows`, `famWidth`,
  `famWidth_le`, `card_le_famWidth`).
- On every other draw,
  `ρ^(k - 1) N W^(k - 2) / (2 k) < output < 3 · 2^(k - 2) N W^(k - 2) / (2 k)`
  with `N = k s` (`good_tracks`).

### `RandomWidthBurke.lean`

A discrete Burke theorem for the last-passage value of chains strictly
increasing in both coordinates among Bernoulli sites. It is the exactly
solvable step behind the width paragraph's `1.3 sqrt(N)`.

- Expectations over independent bits are finite sums (`Eb`, `Ev`, `Er`,
  `Ev_lin`, `Ev_Eb`, `Er_lin`).
- A cell computes its increments above and to its right from those below
  and to its left and its weight (`cell`). Suppose the bits below and to
  the left are independent with means `a` and `b`, and the weight has
  mean `p`. Then the bits above and to the right are too, when
  `a b = p (1 - a) (1 - b)` (`cell_burke`).
- A row of cells preserves that law (`row`, `row_burke`), and so does a
  stack of rows (`top`, `top_burke`).
- So the stationary value, its left boundary bits plus its top
  increments, has mean `m a + n b` (`stat`, `Ev_cnt`, `Er_cnt`,
  `expect_stat`).

### `RandomWidthUpper.lean`

The exact upper bound:

- The last-passage value with no boundary is computed row by row
  (`incr`, `rowv`, `nextRow`, `topv`, `lastL`).
- Over running counts, its rows are the running counts of the increments
  the cells pass up (`cell_max`, `cell_sum`, `rowv_incr`, `topv_incr`).
  So the stationary value is the corner value (`stat_eq`).
- The values are monotone in the bottom row and the left boundary bits
  (`rowv_mono`, `nextRow_mono`, `topv_mono`, `getLastD_mono`). So the
  value with no boundary is at most the stationary one (`lastL_le_stat`).
- Its mean is at most `m a + n b` for every `a`, `b` in `[0, 1]` with
  `a b = p (1 - a) (1 - b)` (`Ev_mono`, `Er_mono`, `Er_snd`,
  `expect_lastL_le`). That is `(m + n) s / (1 + s)` at `p = s^2`
  (`expect_lastL_le_sq`), and `2 m / 3` on the square at `p = 1 / 4`
  (`expect_lastL_le_quarter`).

### `RandomWidthVariance.lean`

The value's variance is linear in the rows, by Efron-Stein over rows:

- Expectations over rows are linear and monotone (`Ew_lin`, `Ew_const`,
  `Ew_add_const`, `Ew_mono`).
- Variances are mean square deviations (`VarB`, `VarV`, `VarW`,
  `Ev_sq_dev`, `Ew_sq_dev`, `VarV_nonneg`, `VarW_nonneg`).
- A function whose values lie within one of each other has variance at
  most one (`VarB_le_one`, `VarV_le_one`).
- So take a function that one replaced bit or row raises by at most one.
  Its variance is at most the number of bits or rows (`BitLip`, `RowLip`,
  `varV_le`, `varW_le`).
- A chain takes at most one site from a row. The values show this as one
  row of any weights adding at most one above it, with a slack passed up
  unchanged (`rowv_slack`, `rowv_unit`, `nextRow_slack`, `nextRow_unit`,
  `topv_append`, `topv_slack`, `getLastD_slack`). So the value with no
  boundary on `n` rows has variance at most `n` (`rowLip_lastL`,
  `varW_lastL_le`). The count of the first `k` bits has variance at most
  `m` (`bitLip_cnt_take`, `varV_cnt_take_le`).
- The left boundary bits alone are independent bits (`Er_fst`).
- The mean absolute deviation is at most the square root of the variance
  (`Ev_abs_le_sqrt`, `Ew_abs_le_sqrt`).

### `RandomWidthExit.lean`

The stationary value against its exits:

- Take a function on lattice points that obeys the last-passage
  recursion on a box (`Recur`, `Recur_congr`, `ZeroBd`, `recur_mono_i`,
  `recur_mono_j`). It is at most the best, over its exits, of the
  boundary's sum up to the exit plus the value with no boundary beyond
  it. The proof is by induction on the lattice, with the exits dominating
  each branch of the recursion (`exits`, `sup_add_le`, `exits_mono_i`,
  `exits_mono_j`, `exits_step`, `exit_le`).
- A value with no boundary on a box is at least the one on any box from a
  column or row on (`sub_le_cols`, `sub_le_rows`).
- The values of a stack of rows obey the recursion, with the weight at
  `(i + 1, j + 1)` the `i`-th of row `j` (`rowv_length`,
  `rowv_getD_succ`, `nextRow_getD_succ`, `topv_length`, `topv_head`,
  `gv`, `gv_succ_succ`, `Recur_gv`, `gL`, `ZeroBd_gL`, `Recur_gL`,
  `lastL_eq_gL`).
- So the stationary value is at most its best exit (`stat_le_exits`). The
  value on fewer columns or rows is at most the full one
  (`lastL_mapDrop_le`, `lastL_drop_le`).
- Weights a function leaves out do not change its mean (`Ev_drop`,
  `Ew_mapDrop`, `Ew_drop`).

### `RandomWidthJoint.lean`

Means over the stationary square and its exits, in blocks:

- The mean over the bottom bits and the rows together is linear. It sums
  over finite sets and is monotone on lists of the right lengths (`Ej`,
  `Ej_lin`, `Ej_const`, `Ej_add`, `Ej_sum`, `Er_mono_len`, `Ew_mono_len`,
  `Ej_mono`).
- It reads the bottom bits, the left bits and the weights each alone
  (`Ej_xs`, `Ej_fst`, `Ej_snd`). It gives the stationary value `2 m a`
  (`Ej_stat`).
- The first `K` of `m` bits are `K` bits, with count of mean `K q`
  (`Ev_take`, `Ev_cnt_take`, `cnt_take_mono`).
- Exits are taken in blocks of `b`. Block `j` is read at the count up to
  its last exit and the box from its first (`drop_drop'`,
  `map_drop_drop`, `block_facts`, `exits_blocks_bot`,
  `exits_blocks_left`).
- The largest of some naturals is at most a bound on their centers plus
  their distances to them (`cast_sup_le`).
- A block's distance to its mean has mean at most `2 sqrt m`
  (`Ej_absX_le`, `Ej_absY_le`).

### `RandomWidthLower.lean`

The lower bound, with no limit taken:

- At density `s^2`, the boundary mean `s / (1 + s)` and the shifted odds
  `s + kap s ε` satisfy the Burke condition (`aStar`, `kap`, `aShift`,
  `gap`, `burke_star`, `burke_shift`).
- Exits a fraction `ε` or more along fall short of `2 m aStar` by
  `m gap s ε`. The proof uses the identity
  `f - 2 aStar = (a' - s) / ((1 + s) (1 + a')) ((a' - s) (1 - s) / (a' + s^2) - ε)`
  (`tangency`). The bound is linear in the fraction, so one shifted
  parameter serves every far block.
- A block's mean is at most that far bound or, near the corner, its count
  plus the full value (`block_center_le`, `lam_le_full`, `mu_le_full`).
- So `2 m aStar` is at most the larger of the two plus `4 J sqrt m` over
  `J` blocks (`Ej_three`, `lower_key`).
- Once `m gap` exceeds `b aStar + 4 J sqrt m`, the value's mean is at
  least `2 m aStar - (ε m + b) aStar - 4 J sqrt m` (`lower_bound`).

### `RandomWidthLimit.lean`

The limit at density `s^2`, `0 < s < 1`:

- On the `m` by `m` square, the value with no boundary, per column, has
  mean tending to `2 s / (1 + s)` (`tendsto_mean`). The upper bound is
  true at every `m`. The lower bound takes blocks of `m / K + 1` exits,
  so at most `K` of them. Every error term is a fixed share of the
  tolerance once `1 / m + 4 K / sqrt m` is small.
- By Chebyshev (`Ew_chebyshev`), with variance at most `m`, the value per
  column tends to `2 s / (1 + s)` in probability (`tendsto_prob`). That
  is `2 / 3` at `p = 1 / 4`.

### `RandomWidthChains.lean`

The last-passage value is the longest chain:

- Take a function that obeys the recursion with weights in `{0, 1}` and
  vanishes on the axes. At `(i, j)` it is the most weight-one sites in
  `[1, i] × [1, j]` strictly increasing in both coordinates
  (`StrictChain`, `InBox`).
- Every such chain has at most that many. A chain avoiding the last
  column or row lies in a smaller box; otherwise its sites there are the
  corner (`card_le_recur`).
- One chain has exactly that many, along the branch attaining the maximum
  (`recur_attained`).
- So the value with no boundary is the longest chain of set bits
  (`siteW`, `lastL_chain`).

### `RandomWidthDilworth.lean`

Dilworth's theorem in the plane:

- Two sites are incomparable in the product order exactly when one is
  north-west of the other (`NW`, `NWChain`, `not_comparable_iff`,
  `NW_trans`). So a north-west run has at most `width R` sites, at most
  one in each chain of a cover (`card_le_width`).
- Group the sites by the longest run ending at them (`ht`, `ht_attained`,
  `ht_pos`, `ht_le`). A site north-west of another ends a shorter run
  (`ht_lt`). So the levels are `nwLen R` monotone chains covering `R`
  (`nwLen`, `card_le_nwLen`, `coveredBy_nwLen`).
- So `width R = nwLen R` (`width_eq_nwLen`).

### `RandomWidthGrid.lean`

The width of a relation as a last-passage value:

- Reflecting the second coordinate within `m` values is an involution of
  the relations on `m` values that preserves their size (`mem_pairs`,
  `flipPt`, `flipRel`, `flipPt_flipPt`, `flipRel_subset`,
  `flipRel_flipRel`, `card_flipRel`). It turns north-west runs into
  chains increasing in both coordinates (`incLen`, `card_le_incLen`,
  `incLen_attained`, `nwLen_attained`, `nwLen_eq_incLen`).
- Read a relation as `m` rows of `m` bits (`grid`, `grid_length`,
  `grid_rows`, `siteW_grid`). Its longest increasing chain is the
  last-passage value of the rows, with the sites shifted up by one
  (`incLen_eq_lastL`).
- So the width of a relation on `m` values is the last-passage value of
  its reflection's rows of bits (`width_eq_lastL`).

### `RandomWidthSubsets.lean`

The Bernoulli rows as a sum over relations:

- The means over bits and rows are sums over all lists of bits and all
  stacks of rows. Each is weighted `q` per set bit and `1 - q` per clear
  one (`bw`, `allRows`, `allGrids`, `rowWt`, `gridWt`, `mem_allRows`,
  `mem_allGrids`, `Ev_eq_sum`, `Ew_eq_sum`).
- `grid` and the relation read off a stack (`relOf`) are inverse
  bijections between the relations on `m` values and the stacks of `m`
  rows of `m` bits (`relOf_subset`, `relOf_grid`, `grid_relOf`).
- A relation's rows weigh `q^|S| (1 - q)^(m^2 - |S|)` (`rowWt_eq_prod`,
  `gridWt_eq_prod`, `prod_map_range`, `gridWt_grid`).
- So the mean over `m` rows of `m` bits is the sum over the relations on
  `m` values (`Ew_eq_subsets`).

### `RandomWidthLevels.lean`

Uniform relations of one size against the Bernoulli sum:

- The Bernoulli sum is over the relations on `m` values, each weighted
  `q^|S| (1 - q)^(m^2 - |S|)` (`bern`, `bern_grid`, `bern_one`). It is a
  sum over sizes of the level sums (`lev`, `bern_levels`, `lev_one`,
  `lev_nonneg`, `lev_le_one`, `lev_size`).
- Removing a pair from the relations of size `k + 1`, and adding one to
  those of size `k`, reach the same pairs (relation, pair)
  (`double_count`).
- So for a function growing with the relation, `m^2 - k` times the level
  sum at `k` is at most `k + 1` times the one at `k + 1`
  (`lev_mono_step`). The mean over size `k` (`av`) grows with `k`
  (`av_le_succ`, `av_mono`, `lev_eq_av`, `av_nonneg`, `av_le_one`).
- For such a function with values in `[0, 1]`, the mean over size `N` is
  at least the Bernoulli sum less the weight of size above `N`
  (`bern_le_av`). It is at most the Bernoulli sum plus the weight of size
  below `N` (`av_le_bern`).

### `RandomWidthOnes.lean`

How many pairs a Bernoulli relation has:

- The set bits of a stack of rows (`ones`, `cnt_le_length`,
  `ones_append_cons`) have mean `n m q` over `n` rows of `m` bits
  (`Ew_ones`).
- Replacing one row moves the count by at most `m` (`rowLip_ones`). So by
  Efron-Stein and Chebyshev, the count per row is `t` or more from `m q`
  with weight at most `m / t^2` (`Ew_ones_far`).
- A relation's rows contain its pairs (`cnt_eq_sum`, `sum_map_range`,
  `ones_grid`, `bern_congr`). So take the relations with more than
  `N ≥ (q + δ) m^2` pairs, or fewer than `N ≤ (q - δ) m^2`. Their
  Bernoulli weight is at most `1 / (δ^2 m)` (`bern_card_gt_le`,
  `bern_card_lt_le`).

### `RandomWidthUniform.lean`

The width of a uniformly random relation:

- The width grows with the relation (`width_mono`).
- The reflection preserves the Bernoulli sum (`bern_flip`). So the
  Bernoulli sum of a function of the width is the Bernoulli mean of the
  same function of the last-passage value (`bern_width`).
- For a function falling as the relation grows, the mean over size `N` is
  at most the Bernoulli sum plus the weight of size above `N`
  (`bern_one_sub`, `av_one_sub`, `av_le_bern_anti`).
- The mean of an indicator over size `N` is the share of the relations of
  size `N` in the event (`av_indicator`, `av_le_of_le`, `av_add`). The
  last-passage tails and the size tails bound it (`av_width_ge_le`,
  `av_width_le_le`).
- `s ↦ s / (1 + s)` moves no faster than `s` (`aStar_sub_le`).
- So draw a relation of `N` pairs uniformly on `m` values, with `m`
  growing and `N / m^2 → ρ` in `(0, 1)`. Its width per value tends to
  `2 √ρ / (1 + √ρ)` in probability (`tendsto_width`).
- On `2 ⌊√N⌋` values, its width per `√N` tends to `4/3`
  (`tendsto_width_sqrt`).

### `ThinCycles.lean`

Cycles of thin tuples, for every length:

- The paths of `L` tuples of a set (`paths`, `mem_paths`), through tuples
  with at most `w` out of each value, number at most `w^(L-1)` times the
  tuples (`card_paths_one_le`, `dropLast`, `card_paths_succ_le`,
  `card_paths_le`).
- Take a closed path of `a + b` tuples (`cyc`), split at its value `a`
  steps along. It is a path of `a` tuples and one of `b` back (`fwd`,
  `bwd`, `glue`, `mid`, `glue_fwd_bwd`, `fwd_glue`, `bwd_glue`,
  `glue_mem_paths`, `fwd_mem_paths`, `bwd_mem_paths`).
- So, keyed by its first value and split value, each closed path lies in
  exactly one product of the two path sets (`pathsFrom`,
  `sum_card_pathsFrom`, `sum_card_pathsFrom_swap`, `card_cyc_eq`).
- That value has size at most `(2 w^(a-1) + w^(b-1))` times the tuples
  (`valueSize`, `valueSize_le`). Split at the middle, it is at most
  `3 w^(⌈k/2⌉ - 1)` times them (`valueSize_half_le`).
- The tuples thin at both ends leave each value at most `w` going out
  (`ChainGraph.thinT`, `ChainGraph.thinT_subset`,
  `ChainGraph.card_out_thin_le`, Lemma C).
- So the fat-thin order's all-thin remainder of `k`-cycles has a value of
  size at most `3 N w^⌈(k-2)/2⌉` for every `k ≥ 2`
  (`ChainGraph.thin_valueSize_le`).

### `TakenOnceK.lean`

Each cycle of any length is taken exactly once. This is the value
property of `TakenOnce.lean` over `k` domains `ZMod k`.

- Joined by tuples of the pass, a cycle's values step through the
  domains, so they are distinct (`FatVertK`, `TakenK`, `dom_cycleK`,
  `cycleK_injective`).
- In an injective order, a cycle using a fat tuple is taken at exactly
  one value. That value is the first at which it uses one, with all `k`
  tuples live there (`takenK_once`). It is taken in exactly one of the
  two products (`takenK_iff_products`).
- A cycle using no fat tuple is taken nowhere. Its tuples are thin at
  both ends and live at every turn (`not_takenK_of_thin`, `thinK_iff`,
  `liveK_of_thin`). This is the all-thin remainder that `ThinCycles.lean`
  prices.
- So the size of any set of `k`-cycles is the number taken at each value,
  summed, plus its all-thin cycles (`takenAtK`, `mem_takenAtK`,
  `thinCyclesK`, `card_cyclesK_eq`).

### `ProductsK.lean`

The two products at the taker, for cycles of every length:

- Closed paths whose halves satisfy predicates number the sum, over first
  value and split value, of the products of the filtered path sets
  (`ThinCycles.card_cyc_filter_eq`).
- A cycle over `ZMod (a + b)`, read from its value in `v`'s domain, is a
  closed path from `v`, and back (`rot`, `unrot`, `unrot_rot`,
  `unrot_add`, `rot_unrot`, `dom_path`, `rot_zero`, `rot_one`,
  `rot_pred_last`, `rot_last`). So the cycles through `v` with every
  tuple in a set, starting in domain 0 (`cyclesAt`), are the closed paths
  from `v` (`card_cyclesAt_filter_eq`).
- So the fat-thin order's two products at `v` are sums over split values
  of forward path sets times backward path sets (`ChainGraph.card_prod1_eq`,
  `ChainGraph.card_prod2_eq`). Product 1 has the tuple out of `v` fat at
  `v`. Product 2 has the tuple out of `v` thin and the tuple into `v`
  fat.

### `LemmaEK.lean`

Lemma E for cycles of every length, over `k ≥ 3` domains `ZMod k` and any
relation names:

- Two steps along `k ≥ 3` domains never return (`zmodK_add_two_ne`).
- With `MeetsK`, the file proves the domain steps (`dom_succK`,
  `dom_tail_eqK`, `dom_head_eqK`). It proves the middle case's fat tuple
  into the two-step value (`fatIn_of_middleK`), and its uniqueness per
  chain pair (`middle_uniqueK`).
- The live out-degrees of the fat forward two-step values (`FF2K`,
  `mem_FF2K`) sum to at most `4 w^2 N` in any order non-increasing in
  degree (`lemmaEK`). These are the last-level frontier edges of a half
  of three tuples, for every `k`.

### `LemmaFK.lean`

Lemma F for cycles of every length. This is Lemma E over every `k`, read
on the relations backward (`ChainGraph.reverse`) with the domains
negated.

- The values two steps behind `v` along a last tuple fat at `v` (`BF2K`,
  `mem_BF2K`) are the reversed graph's fat forward two-step values
  (`reverse_FF2K`).
- So their live in-degrees sum to at most `4 w^2 N` in any order
  non-increasing in degree (`lemmaFK`). These are the backward half's
  last-level frontier edges, for every `k ≥ 3`.

### `PinchFamily.lean`

The pinch family, on which the three-step frontiers' live out-degrees
grow as `N^1.5` at width 1. `FF3K v` contains the values three live steps
from `v` along a first tuple fat at `v`. `S3` sums their live out-degrees
(`liveOut`, `mem_FF3K`).

- Values are in blocks (`D`, `oB`, `mc`, `oY`, `oZ`, `oP`, `pc`, `n`).
  The five relations are one predicate on codes (`isEdge`). Each tuple's
  relation is read off its first value (`relOf`, `relOf_pc`, `relOf_v`,
  `relOf_b`, `relOf_m`, `relOf_y`).
- Two tuples of one relation are comparable (`Cmp`, `cmp_rel0`,
  `cmp_rel4`, `cmp_of_edge`), so each relation is one chain. Two tuples
  into one value lie in one relation (`relOf_tail`).
- Each tuple steps one domain forward (`domOf`, `domOf_succ`), and the
  relation is the domain modulo five (`relOf_val`, `relOf_of_domOf`).
- `graph L` is the family as a chain graph of width one on `Fin (n L)`,
  and `pos L` is its degree order (`pos_injective`, `deg_le_of_pos_lt`,
  `deg_le_two_card`).
- Takers have degree at least `D + 2` (`deg_tk`). The other values on
  their paths have at most `2 L + 1` (`deg_b`, `deg_m`, `deg_y`,
  `deg_z`). So their paths stay live (`live_of_ends`).
- So `S3 ≥ L^2 (D - 1)` (`S3_ge`), while `N ≤ n + 2 L + L (D - 1)`
  (`card_E_le`).

So no `C` bounds `S3` by `C N` over the degree order, with the domains of
a `k`-cycle for any `k ≥ 6` (`domZ`, `S3_not_linear`).

### `ForwardCheap.lean`

Cycles cheap to extend forward. A tuple is cheap to extend forward when
it is thin at its first value or fat at both ends (`cheapT`,
`mem_cheapT`, `cheapT_subset`).

- A value strictly inside an out-run has the run's value as its only
  in-neighbor there (`out_run_inside_single`, Lemma B on out-runs).
- So each value has at most two such tuples per chain
  (`card_out_cheap_chain_le`). It has one if it has a single tuple of the
  chain, and otherwise only its run's two ends. In all it has at most
  `2 w` (`card_out_cheap_le`).
- So the cycles all of whose tuples are cheap to extend forward have a
  value of size at most `3 N (2 w)^⌈(k-2)/2⌉`, keyed by their first and
  split values (`cheap_valueSize_le`). This is the all-thin bound of
  `ThinCycles.lean` with `2 w` for `w`.
- Read on the reversed relations, the same bound is true for the cycles
  all of whose tuples are cheap to extend backward: thin at their second
  value or fat at both ends (`mem_reverse_cheapT`,
  `cheapBack_valueSize_le`).
- From any one value, at most `w^L` paths of `L` tuples leave through a
  tuple set with at most `w` tuples out of each value
  (`ThinCycles.pathsOut`, `card_pathsOut_succ_le`, `card_pathsOut_le`).
  So at most `(2 w)^L` paths are cheap to extend forward
  (`card_cheap_pathsOut_le`).

### `LightCycles.lean`

Cycles without a heavy fat end. A value is heavy when its degree is at
least `T`. A tuple has no heavy fat end when neither end is a heavy value
at which it is fat (`lightT`, `mem_lightT`, `lightT_subset`).

- A light value has fewer than `T` tuples out of it. A heavy value has at
  most one tuple per chain thin at it (Lemma C). So once `w ≤ T`, each
  value has at most `T` such tuples out of it (`card_out_light_le`).
- So the cycles all of whose tuples have no heavy fat end have a value of
  size at most `3 N T^⌈(k-2)/2⌉` (`light_valueSize_le`). That is
  `3 N (4 w)^⌈(k-2)/2⌉` at `T = 4 w`. These are the cycles that a cut at
  every heavy fat end leaves whole.
- Take paths of one tuple of `S` and then `L` of a set with at most `w`
  tuples out of each value. They number at most `w^L |S|`
  (`ThinCycles.pathsVia`, `mem_pathsVia`, `card_pathsVia_zero_le`,
  `card_pathsVia_succ_le`, `card_pathsVia_le`). So the pieces between
  cuts number at most `T^L N` (`card_pieces_le`). A piece is one tuple of
  any kind and then `L` with no heavy fat end.
- One side is enough. The tuples leaving their first value light or thin
  there number at most `T` out of each value (`lightOutT`,
  `mem_lightOutT`, `lightOutT_subset`, `card_out_lightOut_le`). So take
  the cycles whose heavy fat ends are all fat on the way in only, or on
  the way out only (read on the reversed relations). They also have the
  bound `3 N T^⌈(k-2)/2⌉` (`lightOut_valueSize_le`,
  `lightIn_valueSize_le`).

### `FVal.lean`

Factorized values as terms. A value is a leaf, the empty union `zero`,
the empty product `one`, a binary union `add` or a binary product `mul`
(`FVal`).

- A value stands for a set of leaf sets (`exp`, `exp_add`, `exp_mul`).
- It is valid for keys `κ` when every union is disjoint and every product
  joins leaf sets with disjoint keys (`Valid`, `valid_add`, `valid_mul`,
  `disjoint_of_image`). So unions count by sums and products by products
  (`card_exp_add`, `card_exp_mul`).
- Its size is its number of distinct subterms, each shared node once
  (`nodes`, `size`, `nodes_add`, `nodes_mul`, `size_leaf`, `size_zero`,
  `size_one`, `size_add_le`, `size_mul_le`).
- The file defines unions over lists and finite sets (`sumList`,
  `mem_exp_sumList`, `valid_sumList`, `size_sumList_le`, `sumOver`,
  `mem_exp_sumOver`, `valid_sumOver`, `size_sumOver_le`,
  `card_exp_sumOver`). It defines products over lists, whose leaves with
  distinct keys stand for the list's one set (`prodList`,
  `exp_prodList_leaf`, `valid_prodList_leaf`, `size_prodList_le`,
  `size_prodList_leaf_le`).
- In a valid value, a set's leaves have distinct keys
  (`injOn_of_mem_exp`).
- Replace each leaf by a value (`leaves`, `subst`). The nodes are the
  term's images and the replacing values' (`nodes_subst_subset`,
  `size_subst_le`). The sets are the unions, over a set of the term, of
  one set of each leaf's replacing value (`mem_exp_subst`). The result is
  valid when the replacing values have their keys in disjoint regions,
  one per leaf key, and each of their sets is nonempty and names its leaf
  (`filter_biUnion_eq`, `valid_subst`).
- A value's leaves number at most its size (`leaf_mem_nodes`,
  `card_leaves_le_size`).

### `CutValue.lean`

Cycles cut into arcs, for every `k`:

- A `k`-cycle of a tuple set `A` is a value per position `ZMod k`, joined
  by tuples of `A` (`cycles`). It is read as its tuple set (`tupleSet`).
- A cycle set has one tuple of `A` at each position, each starting where
  the one before ends (`IsCycSet`). The cycle sets are exactly the
  cycles' tuple sets, each from one cycle (`dom_of_mem_cycles`,
  `isCycSet_tupleSet`, `exists_of_isCycSet`, `mem_image_tupleSet_iff`,
  `tupleSet_injOn`).
- A cut plan splits the positions into `m` windows of consecutive
  positions, each from a cut to the next (`CutPlan`, `window`,
  `mem_window`, `cut_mem_window`, `window_disjoint`, `exists_window`,
  `c_injective`, `pred_cut_mem_window`). A position leaving a window
  steps to the next cut (`cross`).
- Arc sets over a window (`IsArcSet`) come from restricting a cycle set
  (`isArcSet_restrict`), and glue back into one (`isCycSet_biUnion`).
- The center pairs are the two ends of an arc set over a window
  (`IsArcFrom`, `arcSets`, `mem_arcSets`, `cdom`, `cdom_eq`,
  `dom_of_isArcFrom`, `centerE`, `mem_centerE`, `cdom_centerE`). An arc
  set has one window, one start and one end (`nonempty_of_isArcSet`,
  `injOn_dom_of_isArcSet`, `eq_of_isArcFrom`, `eq_window_of_isArcSet`).
- Each pair's fiber, the union of its arc sets, is valid (`fiber`,
  `exp_fiber`, `valid_fiber`).
- Substitute the fibers into any valid value of the center cycles. The
  result is a valid value standing for exactly the cycles, each once
  (`valid_subst_fiber`, `exp_subst_fiber`). Its size is at most twice the
  center value's plus `2 k + 2` per arc set (`card_le_of_isArcSet`,
  `size_fiber_le`, `size_subst_fiber_le`). The arc sets over all pairs
  number at most those over all windows (`arcsOver`,
  `sum_card_arcSets_le`).

### `CutArcs.lean`

The file counts arc sets over a run of `L` consecutive positions (`run`,
`mem_run`, `arcsFrom`, `mem_arcsFrom`). A cut plan's window is such a run
(`window_eq`).

- Removing the first tuple leaves an arc set over the run from the next
  position (`run_succ`). The removed tuple enters the start of the rest.
  So with at most `T` tuples into each value at every position before the
  last, the arc sets number at most `T^(L-1) |A|`
  (`card_arcsFrom_one_le`, `card_arcsFrom_succ_le`, `card_arcsFrom_le`).
- Removing the last tuple instead (`run_succ_last`) gives the same bound,
  with at most `T` tuples out of each value at every position after the
  first (`card_arcsFrom_succ_le_fwd`, `card_arcsFrom_le_fwd`).

### `CutPlans.lean`

Cut plans from sorted cuts:

- Cuts at `v 0 < … < v (m-1) < k` give windows from each cut to the next.
  The last window wraps past `k` to the first cut (`idx`, `lenOf`,
  `lenOf_lt`, `lenOf_last`, `lenOf_pos`).
- The lengths sum to `k` (`sum_lenOf`), and the windows cover every
  position (`val_natCast_of_lt`, `idx_natCast`, `exists_window_ofSorted`).
  So by counting, each position lies in exactly one window at one offset
  (`CutPlan.ofSorted`).
- A position strictly inside a window is not a cut
  (`CutPlan.not_cut_of_lt`).
- Any nonempty set of positions, sorted, gives a plan whose cuts are
  exactly the set (`exists_cutPlan`).
- A window has at most `k` positions (`CutPlan.len_le`).

### `CenterGraph.lean`

The center pairs as a chain graph of bounded width:

- A tuple's in-run is the tuples into its second value in its chain and
  relation, ranked from below or above (`tupleRun`, `mem_tupleRun`,
  `rankLo`, `rankHi`). A rank names the tuple (`eq_of_rankLo`,
  `eq_of_rankHi`).
- Take a tuple that does not enter a heavy value thin at its first value
  and fat at its second. It lies fewer than `4 w` places from one end
  (`rank_lt`, Lemma B on in-runs).
- Such tuples number at most `4 w` into each value. The tuples that do
  not leave a heavy value fat there and thin at their second number at
  most `4 w` out of each (`card_into_cheap_le`, `card_out_cheap4_le`).
- A selector is a tuple's chain and capped rank (`selOf`). It names the
  tuple within one value and relation (`eq_of_selOf`).
- An arc follows a pattern of its last tuple's chain and earlier tuples'
  selectors (`Pat`, `HasPat`, `exists_hasPat`).
- Two arcs over one window with one pattern are ordered at every position
  once their last tuples are (`le_of_hasPat`). So the center pairs with
  one least pattern code over one window are comparable (`pats`,
  `patCode`, `exists_pat_of_mem`, `centerE_isChain`). They form a chain
  graph whose width depends only on `k` and `w` (`centerGraph`).

### `LinearValue.lean`

Factorized `k`-cycle values linear in the number of tuples, at every
fixed width:

- An entry enters a heavy value thin at its first value and fat at its
  second. An exit leaves one fat there and thin at its second (`Entry`,
  `Exit`).
- A cycle's events mark them per position (`events`). The tuples matching
  a pattern form its class (`classSet`, `classSet_subset`). Each cycle
  lies in exactly the class of its own events (`mem_cycles_classSet_iff`).
  The cycles are the disjoint union of the classes' cycles
  (`image_cycles_eq_biUnion`, `disjoint_classes`).
- The listing value stores one product of leaves per cycle set. It is
  valid, stands for the cycles, and has size at most `2 k + 2` per cycle
  plus one (`listVal`, `injOn_dom_of_isCycSet`, `exp_listVal`,
  `valid_listVal`, `size_listVal_le`). Over two positions the cycles
  number at most the tuples (`card_cycles_two_le`).
- A cut plan's value substitutes each window's arcs into a center value
  (`exists_cut_value`, `card_centerE_le`). With no exit the arcs are
  counted forward. With every entry at a cut they are counted backward.
  Either way there are at most `4 w` choices a step
  (`card_arcsOver_le_fwd`, `card_arcsOver_le_bwd`). So the windows have
  at most `k (4 w + 1)^k |A|` arcs (`sum_arcsOver_le`).
- Two cuts list the center (`exists_two_cut_value`). More cuts leave a
  shorter center cycle (`exists_cut_value_of`).
- A class with no exit is cut at `0` and `k / 2`. Otherwise it is cut at
  its entries, padded to two cuts. With three or more entries, the center
  is valued through the center chain graph (`exists_class_value`,
  `classConst`, `le_classConst_mul`).
- Sum the `4^k` classes, by strong induction on `k`. Then every `k ≥ 2`
  and width `w` have a `C` with a factorized value of size at most
  `C (N + 1)` for the `k`-cycles of every width-`w` chain graph
  (`LinBound`, `exists_linBound`).

### `NoExitClasses.lean`

Cycles with no exit, or no entry, meet the exponent:

- A plan cutting at `0` and `k / 2` has windows at most `k - k / 2` long
  (`len_le_of_two_cuts`). So a per-window arc bound of
  `(4 w)^(len - 1) |A|` gives a value of size at most
  `(2 k + 14) 2 (4 w)^((k-1)/2) |A| + 2` (`exists_half_cut_value`). With
  no exit the arcs are counted forward (`exists_noExit_value`). With no
  entry they are counted backward (`exists_noEntry_value`).
- Take a window with a split offset, with no entry before it and no exit
  after it. It has at most `(4 w)^(len - 1) |A|` arc sets
  (`card_arcsFrom_le_peak`, `card_arcsOver_le_peak`). So a two-window
  plan with a split in each window gives a value of size at most
  `2 k + 14` times their sum, plus two (`exists_peak_cut_value`).
- A plan cutting at `q` and `q + k / 2` has windows exactly `k / 2` and
  `k - k / 2` long (`window_of_shift_cuts`). Take a tuple set in which,
  read from `q`, no entry comes before an exit (one valley at most). It
  has a value of size at most `(2 k + 14) 2 (4 w)^((k-1)/2) |A| + 2`
  (`exists_oneValley_value`).
- Cut at `q` and `q + d`, with windows exactly `d` and `k - d` long
  (`window_of_cuts`). Take a tuple set with no entry before an exit inside
  either window, its two valleys at the cuts. It has a value of size at
  most `(2 k + 14) 2 (4 w)^(max d (k - d) - 1) |A| + 2`
  (`exists_twoCut_value`).

### `OneValleyClasses.lean`

Event classes with one valley meet the exponent:

- Take a class of `LinearValue.lean` marking no entry before an exit,
  read from some `q`. It has a value of its cycles of size at most
  `(2 k + 14) 2 (4 w)^((k-1)/2)` times its tuples, plus two
  (`exists_oneValley_class_value`).
- Take one marking no entry before an exit inside each window of the cuts
  `q` and `q + d`. It has one of size at most
  `(2 k + 14) 2 (4 w)^(max d (k - d) - 1)` times its tuples, plus two
  (`exists_twoValley_class_value`).
- Sum over the one-valley patterns (`OneValley`), which are disjoint by
  `disjoint_classes`. The cycles of all one-valley classes have a value
  of size at most
  `4^k + 1 + 4^k ((2 k + 14) 2 (4 w)^((k-1)/2) |E| + 2)`
  (`exists_oneValley_cycles_value`).

### `PeakChains.lean`

The ends of arcs over a window with a labeled split form few chains.
Label every tuple from a finite set. Before the split, every tuple is the
only one of its chain and label into its second value. After the split,
it is the only one out of its first value.

- So two arc sets that share a chain and a label at every position are
  ordered everywhere once ordered at the split (`le_of_split`).
- The ends of the arc sets that follow one sequence of chains and labels
  form a chain (`isChain_chainClass`). Every pair of ends lies in one of
  `(w * #labels)^len` classes (`mem_chainClass`).
- Lemma A weighted bounds the sum, over the pairs of ends, of the smaller
  of two weights. The bound is `(w * #labels)^len` times the weights'
  sums (`sum_min_le_of_split`).
- A tuple thin at an end is the only one of its chain there
  (`eq_of_not_fatIn`, `eq_of_not_fatOut`). So a thin split under the
  one-point label gives `w^len` (`sum_min_le_of_thin_split`).
- A tuple fat at one end is the first or the last of its chain's run at
  the other (`runLabel_in_of_fatOut`, `runLabel_out_of_fatIn`). So take
  the four run labels (`runLabel`). A tuple not fat at its second value
  alone is the only one of its chain and label into it. The same is true
  out of its first value (`eq_of_runLabel_in`, `eq_of_runLabel_out`).
- This gives `(16 w)^len` for any window with no tuple fat at its second
  value alone before the split, and none fat at its first value alone
  after it (`sum_min_le_of_peak`).

### `PeelValue.lean`

A four-cycle value peeled pair by pair. The value is over pairs `E`
stepping one position at a time (`peelVal`, `longPeel`, `twoPath`). It
takes each pair at position `0` times its closing paths. Each closing
path is peeled at its first or last pair, as a given choice picks, and
the two-step paths are shared.

- It is valid and stands for the four-cycles (`valid_peelVal`,
  `exp_peelVal`).
- Its size is at most `4 |E| + 1`, plus three per peeled pair, plus two
  per two-step path from positions `1` and `2`, with shared nodes counted
  once (`size_peelVal_le`, `FVal.nodes_sumOver_subset`).

### `TwoValleyPeel.lean`

Two unbalanced valleys meet the exponent when the short peak has no tuple
fat at its second value alone before a split, and none fat at its first
value alone after it.

- Cut at the short peak's ends, and at depth `a = k - d - 1 - e` from
  both ends of the long window, where `e = floor((k-1)/2)` (`fourPlan`).
- Each center pair peels at the end with fewer pairs (`cost_choose`).
- Lemma A over the short window's center pairs, under the run labels,
  charges those minima to the depth-`a` windows (`sum_min_le_of_peak`).
- The two-step center paths glue into arc sets of runs of `e + 1`
  positions (`isArcSet_glue`, `card_twoSteps_le`).
- Runs of the long window are peak runs (`card_arcsFrom_le_sub`).

The result is a value of size at most `(8 k + 60) 4^d (4 w)^e |A| + 2`
(`exists_twoValley_peel_value`). The same is true for the event classes
whose short peak is exits then entries around one split
(`exists_twoValley_peel_class_value`).

### `AloneClasses.lean`

Event classes with no degree condition:

- A tuple fat at its second value and thin at its first marks a position
  (`FatInAlone`, which every entry is). So does the mirror (`FatOutAlone`,
  which every exit is).
- The cycles are the disjoint union of the classes of these patterns
  (`aloneSet`, `mem_cycles_aloneSet_iff`, `image_cycles_eq_biUnion_alone`,
  `disjoint_alone_classes`).
- A class with at most one valley of these events has the one-valley
  value (`exists_oneValley_alone_value`).
- A class with two valleys (`TwoValleys`) has the cut value when both
  windows are at most `floor((k-1)/2) + 1` long
  (`exists_twoCut_alone_value`). Otherwise it has the peel
  (`exists_peel_alone_value`). The peel splits its short window at its
  last tuple fat at its first value alone, and its long window at its
  first tuple fat at its second value alone.
- The size is `(8 k + 60) 4^k (4 w)^((k-1)/2)` per tuple plus two
  (`exists_twoValleys_alone_value`). It is summed over all classes with
  at most two valleys in `exists_atMostTwo_cycles_value`.

### `CutFilter.lean`

Cut values of a filtered set of center cycles:

- A glued cycle's value at each cut is the first value of the arc set
  leaving it. So it projects back to its center cycle.
- Take a value standing for the center cycles that meet a predicate, and
  substitute its fibers. It stands for the cycles whose values at the
  cuts meet the predicate (`exp_subst_fiber_filter`). Its cost is that of
  the unfiltered cut value (`exists_cut_value_filter`).

### `TopPeel.lean`

The three-valley top peel's center:

- Values rank by degree, with ties broken by value (`Below`).
- Keep the center pairs from position `0` whose second value ranks below
  their first. Keep those from position `3` whose first value ranks below
  their second (`topE`). This leaves exactly the center cycles with their
  top at cut `0` (`topQ`, `cycles_topE`).
- So the four-cycle peel of the kept pairs, always from position `1`,
  stands for them (`exp_topPeel`, `valid_topPeel`). With the fibers
  substituted, it stands for the cycles with their top at cut `0`
  (`exists_topPeel_cut_value`).
- The mirror has the top at cut `1`, peeled into position `0` (`topQ1`,
  `topE1`, `cycles_topE1`, `exp_topPeel1`, `valid_topPeel1`,
  `exists_topPeel1_cut_value`).
- Center pairs out of a value that are graph tuples number at most its
  degree (`card_outOf_le_deg`).
- Take two-step paths from a position whose pairs are tuples thin at
  their second value. They number at most `w` per pair from the next
  position (`card_pathsFrom_le_of_thin`).
- The root pays each kept pair's smaller degree. By Lemma A over the
  first window, that is at most `(16 w)^len` times four per tuple
  (`sum_root_le`). The mirror pays the pairs into the root's first value
  (`card_inTo_le_deg`, `sum_root1_le`).
- Arc sets over a run, counted from their end, number at most `T^(L-1)`
  times the tuples at its last position (`card_arcsFrom_one_le_at`,
  `card_arcsFrom_le_last`). So a window's center pairs into one value
  number at most `T^(len-1)` times its tuples into that value at the last
  position (`card_inTo_centerE_le`). Counted from the start, its center
  pairs out of one value number at most `T^(len-1)` times its tuples out
  of that value at the cut (`card_arcsFrom_le_first`,
  `card_outOf_centerE_le`).
- Take the two-step paths from position `2`, grouped by closing pair
  `(z, x)` with `z` below `x`. By Lemma A over the closing window they
  number at most `T^(len 2 - 1) (16 w)^(len 3)` times four per tuple
  (`card_pathsFrom_two_le`). The mirror groups the paths from position
  `1` by first pair `(x, y)` with `y` below `x`, by Lemma A over the
  second window (`card_pathsFrom_one_le`).
- Take two-step paths from a position whose pairs are tuples not fat at
  their second values alone. They number at most `16 w` per pair from the
  next position (`card_pathsFrom_le_of_notInAlone`). Dually, they number
  that per pair from the position itself when the next position's pairs
  are tuples not fat at their first values alone
  (`card_pathsFrom_le_of_notOutAlone`).
- So take the second window as one position of such tuples
  (`mem_of_centerE_len_one`). The cycles with their top at cut `0` have a
  value of size
  `O(U w + (16 w)^(len 0) |E| + T^(len 2 - 1) (16 w)^(len 3) |E| + k U)`,
  where `U` bounds the arc sets (`exists_topPeel_value`). The mirror has
  the top at cut `1`, and a last window of one position of tuples not fat
  at their first values alone (`exists_topPeel1_value`).

### `ValleyCuts.lean`

Valley exits of an alone pattern, read by offsets:

- The file defines tuples fat at their second value alone (`inAt`) or
  first value alone (`outAt`). It defines free windows, with none of the
  first kind before one of the second (`FreeOn`). It defines valley
  exits: a tuple fat at its first value alone whose last marked
  predecessor is fat at its second (`ValleyAt`).
- A window with no valley exit is free (`freeOn_of_no_valley`).
- Consistent patterns space valley exits two apart (`Consistent`,
  `valley_gap`).
- A pattern without one valley, read from a valley exit, wraps a valley
  at offset `0` (`WrapValley`, `exists_wrapValley`). From there, no
  further valley exit gives one valley (`oneValley_of_wrap`), and exactly
  one gives two (`twoValleys_of_wrap`).
- Further valley exits lie in `[2, k - 2]`, two apart (`valley_bounds`,
  `valley_sep`). So over at most seven positions, a consistent pattern
  with neither one nor two valleys has exactly two
  (`exists_three_valleys`).

### `SevenCycles.lean`

The cycles of a three-valley alone class with a given top:

- Read from the valley at offset `0`, with valleys at `b1` and `b2` and
  the windows `[0, b1)` and `[b2, k)` free. A peel values the cycles
  whose values at `b1` and `b2` rank below their value at `0`
  (`exists_top0_value`). It is the forward peel from `0` when `[b1, b2)`
  has no tuple fat at its second value alone strictly inside. It is the
  mirrored peel from `b2` when it has none fat at its first value alone
  after its first.
- Over seven positions, a consistent alone class with neither one nor two
  valleys has three. They cut free windows of lengths two, two and three.
  Rebase at each valley and sum the three tops' values. This gives a
  value of all its cycles of size `O(w^3 |E|)` (`natCast_ne_of_lt`,
  `exists_threeValley7_value`).
- Sum over all alone patterns, with the one- and two-valley classes and
  the empty inconsistent ones. This values the 7-cycles of every
  width-`w` chain graph at `4^7 + 1` plus `4^7` per-class bounds, each
  `O(w^3 N)` (`classBound7`, `exists_seven_cycles_value`).

### `DiagValue.lean`

The diagonal value of a four-cycle center:

- Take each pair `(v, u)` from position `0` to position `2` joined both
  ways by two-step paths that a filter keeps (`diagPairs`,
  `mem_diagPairs`). The value takes the two-step paths there times those
  back (`diagVal`).
- Its expansion is exactly the tuple sets of the center four-cycles whose
  values at `0` and `2` the filter keeps (`mem_exp_diagVal`,
  `exp_diagVal`). It is valid for the tuples' positions
  (`valid_diagVal`).
- It has at most `|E| + 1` nodes, plus four per kept diagonal pair, plus
  two per two-step path from positions `0` and `2` (`card_diagPairs_le`,
  `size_diagVal_le`).
- Kept below the top, with a filter on its diagonal pairs, it stands for
  some cycles of a four-cut plan (`exp_diagTopF`, `valid_diagTopF`,
  `exists_diagTopF_cut_value`). Their values at cuts `1` and `3` rank
  below cut `0`, and the filter keeps their values at cuts `0` and `2`.
  It also stands for those whose top among the four cuts is cut `0`
  (`topQ4`, `exp_diagTop`, `valid_diagTop`).
- Its two-step paths from `0` are charged by Lemma A over the first
  window (`card_pathsFrom_zero_le`). So those cycles have a value of size
  `O(U + T1^(len 1 - 1) (16 w)^(len 0) N + T2^(len 2 - 1) (16 w)^(len 3) N + k U)`
  (`exists_diagTopF_value`, `exists_diagTop_value`).

### `DiagAlone.lean`

The diagonal value of an alone class cut at offsets `0`, `a`, `a + b` and
`a + b + c` from `q`. The first and last windows are split. The second
window has no tuple fat at its first value alone after its first. The
third has none fat at its second value alone before its last.

Take the cycles whose values at `a` and `a + b + c` rank below the value
at `q`, and whose values at `q` and `a + b` a filter keeps. They have a
value of size
`O(k U + (4 w)^(b - 1) (16 w)^a |E| + (4 w)^(c - 1) (16 w)^(k - a - b - c) |E|)`,
where `U = 4 (4 w)^M |A|` (`exists_diagAlone_value`).

### `DiagSecond.lean`

The diagonal value charged through its far pairs:

- Keep the center pairs from position `1` whose first value ranks below
  their second, or those from `2` whose second ranks below their first.
  This keeps the center cycles with those rankings (`below12`,
  `below32`, `cycles_below12`, `cycles_below32`, `mono_pathsFrom`).
- The two-step paths from `0`, grouped by their second pair, number at
  most `T^(len 0 - 1) (16 w)^(len 1)` times four per tuple. Those from
  `2`, grouped by their first pair, number at most
  `T^(len 3 - 1) (16 w)^(len 2)` (`card_pathsFrom_zero_le_by_second`,
  `card_pathsFrom_two_le_by_first`).
- The diagonal value of any kept set of center pairs values the cycles
  whose cut values the matching predicate and a diagonal filter keep
  (`exists_diagCut_value`).

### `ThreeValleys8.lean`

Tops of three-valley classes over eight positions:

- A free window splits at its last tuple fat at its first value alone
  (`exists_mark_split`).
- Read from a valley at `q`, the diagonal values the cycles with a given
  top in three cases. The size is at most `topBound8` =
  `2 (16 (4 w)^2 |A| + 1 + 8 (16 w)^3 4 |E|) + (2 k + 2) 4 (4 w)^2 |A|`
  (`pow_mix_le`). The cases are:
  - windows two, then three, then three long, with the middle tuple of
    the opposite window not fat at its first value alone
    (`exists_top8_two`);
  - the window out of `q` three long, with the opposite window's middle
    tuple, if three long, not fat at its second value alone
    (`exists_top8_three`);
  - four windows of two, with the tuple at offset `3` not fat at its
    first value alone and the one at `4` not fat at its second
    (`exists_top8_four`).
- Windows two, three, three sum three tops. Windows two, two, four, cut
  at the even offsets, sum four (`exists_shape233_value`,
  `exists_shape224_value`).
- So take a consistent class read from a wrap valley with exactly two
  further valley exits. It has a value of its cycles of size at most four
  per-top bounds plus three, outside the corners `NonCorner8` excludes
  (`FreeOn.mono`, `natCast_add_pos`, `outAt_shift_wrap`,
  `inAt_shift_wrap`, `not_outAt_before_valley`, `not_outAt_before_wrap`,
  `exists_threeValley8_value`).

### `EightCycles.lean`

The 8-cycles up to the three-valley corners:

- Take a consistent pattern over eight positions with neither one nor two
  valleys. Read from a wrap valley, it has two further valley exits, or
  three at `2`, `4` and `6` (`exists_valleys8`).
- Value the one-, two-, three- (outside `NonCorner8`'s corners) and
  four-valley classes. Suppose the corner classes have values of size at
  most `B`. Then the 8-cycles of every width-`w` chain graph have a value
  of size at most `4^8 + 1 + 4^8 (classBound8 + B)`, each class bound
  `O(w^3 N)` (`classBound8`, `exists_eight_cycles_value_of_corners`).

### `DiagAloneMixed.lean`

The alone diagonal value with each half charged at either end:

- Take kept center pairs, with the two-step paths from `0` and `2` at
  most `B0` and `B2`, and the arc sets at most `U`. They give a value of
  size `2 (U + 1 + 6 B0 + 2 B2) + (2 k + 2) U`
  (`exists_diagCut_bound_value`).
- Take the center pairs below the top. Keep them at position `1` by the
  ranking of their values if `l2`, and at position `2` if `r2`. This
  keeps the center cycles with those rankings (`mixE`,
  `mixE_subset_topE`, `cycles_mixE`).
- Take an alone class cut at offsets `0`, `a`, `a + b`, `a + b + c`, with
  every window split. Each half is charged at its top end, or at its far
  end by keeping the value at `a` (or `a + b + c`) below the one at
  `a + b`. The far end is used when the window across from the charged
  end has no tuple fat at the wrong value alone. The size is
  `O(k U + w^(a + b - 1) |E| + w^(c + d - 1) |E|)`
  (`exists_diagAloneMixed_value`).

### `Corners8.lean`

The 8-cycles up to the corners' residues:

- Take the values of the cycles two predicates keep, when between them
  they keep each cycle a third keeps exactly once. These values sum
  (`exists_filter_split`, `cond_le`, `freeOn_shift_by`).
- A three-valley class over eight positions, read from a valley `p`, has
  windows two, three, three (`Shape233`) or two, two, four (`Shape224`).
- At a corner, the failing half is charged at its far end, at size at
  most `topBound8` (`exists_top8_two_far`, `exists_top8_three_far`,
  `exists_top8_four_far`). This leaves three residues:
  - `res233a`: top `p`, value at `p + 4` below the one at `p + 2`;
  - `res233b`: top `p + 2`, value at `p + 6` below the one at `p`;
  - `res224`.
- A three-valley class has a value of its cycles whenever each shape it
  takes has one (`exists_threeValley8_value_of_shapes`).
- So suppose the residues have values of size at most `B`. Then every
  three-valley class has a value of its cycles
  (`exists_shape233_res_value`, `exists_shape224_res_value`,
  `exists_threeValley8_res_value`). The 8-cycles of every width-`w` chain
  graph have a value of size at most
  `4^8 + 1 + 4^8 (classBound8 + 4 (topBound8 + B + 1) + 3)`
  (`exists_eight_cycles_value_of_residues`).

### `FourValleys9.lean`

Four valleys over nine positions:

- Take an alone class cut at offsets `0`, `a`, `a + b`, `a + b + c`.
  Each window is free and at most three long, and each half is at most
  five long. Then the cycles with their top among the four cuts at `q`
  have a value, with each half charged at its chosen end. Its size is at
  most `topBound9` =
  `2 (16 (4 w)^2 |A| + 1 + 8 (16 w)^4 4 |E|) + (2 k + 2) 4 (4 w)^2 |A|`
  (`pow_mix_le_gen`, `exists_top9_value`).
- Take a class read from a valley `p` with windows two, two, two and
  three long (`Shape2223`). It meets a corner only at the top `p + 4` or
  `p + 2`. At `p + 4`, the middle tuple of the three-long window is fat at
  its first value alone. At `p + 2`, it is fat at its second value alone.
  This leaves the residues `res2223a` (value at `p` below the one at
  `p + 6`) and `res2223b` (the reverse).
- Given values of size at most `B` of the residues, the class has a value
  of its cycles (`exists_shape2223_res_value`).
- So does every consistent class over nine positions read from a wrap
  valley with three further valley exits and no other. This needs values
  of its shape (`exists_fourValley9_value_of_shapes`) or of its residues
  (`exists_fourValley9_res_value`). The size is at most
  `4 (topBound9 + B + 1) + 3`.

### `ThreeValleys9.lean`

Three valleys over nine positions, windows three long:

- Take an alone class cut at offsets `0`, `a`, `a + b`, `a + b + c`.
  Each window is free and at most four long, and each half is at most
  five long. Then the cycles whose values at `a` and `a + b + c` rank
  below the one at `q` have a value, with each half charged at its chosen
  end. Its size is at most `topBound9v` =
  `2 (16 (4 w)^3 |A| + 1 + 8 (16 w)^4 4 |E|) + (2 k + 2) 4 (4 w)^3 |A|`
  (`exists_top9v_value`).
- With free windows three, three and three long (`Shape333`), each top's
  opposite window has its middle tuple not fat at both values alone. So
  cutting one or two places into it charges both halves at the top
  (`exists_top333_value`). The three tops sum (`exists_shape333_value`).
- So every consistent class over nine positions, read from a wrap valley
  with valley exits at `3` and `6` and no other, has a value of its
  cycles. Its size is at most `3 topBound9v + 2`, with no residue
  (`exists_threeValley9_333_value`).

### `ThreeValleys9b.lean`

Three valleys over nine positions, windows two, three and four:

- A top's cycles, valued on one side of a ranking and given on the other,
  sum (`exists_top_corner_value`).
- Take a class read from a valley `p` with free windows two, three, four
  (`Shape234`) or two, four, three (`Shape243`). It is charged at the
  top, with two exceptions:
  - at the top `p`, when the tuple at offset `3` is fat at its first
    value alone;
  - at the top `p + 2`, when the tuple at `7` is fat at its second value
    alone.

  Their far-end halves leave the residues `res234a`, `res234b`,
  `res243a`, `res243b`.
- Given values of size at most `B` of them, both shapes have values of
  their cycles (`exists_shape234_res_value`, `exists_shape243_res_value`).
- So does every consistent class over nine positions read from a wrap
  valley with exactly two further valley exits and every window at most
  four long. This needs values of both shapes
  (`exists_threeValley9_value_of_shapes`) or of their residues. The size
  is at most `3 (topBound9v + B + 1) + 2` (`exists_threeValley9_res_value`).

### `ThreeValleys9c.lean`

Three valleys over nine positions, windows two, two and five. Take a
class read from a valley `p` with free windows two, two, five long
(`Shape225`). Cut it at its valleys, and two places into the five-long
window. The four cut values' tops are charged at the top, with two
exceptions:

- the top `p + 2`, when the tuple at `5` is fat at its first value alone,
  or the tuple at `6` or `7` is fat at its second (both at once are
  possible);
- the top `p + 4`, when the tuple at `7` is fat at its first value alone.

Their far-end halves leave the residues `res225a` and `res2223a`. Given
values of size at most `B` of them, the class has a value of its cycles
of size at most `4 (topBound9 + B + 1) + 3` (`exists_shape225_res_value`).

### `NineCycles.lean`

The 9-cycles up to the corners' residues:

- Take a consistent pattern over nine positions with neither one nor two
  valleys. Read from a wrap valley, it has exactly two or three further
  valley exits (`exists_valleys9`).
- A three-valley class with windows at most four long, or rebased to
  `Shape225`, has a value given values of its shapes
  (`exists_threeValley9_any_value_of_shapes`) or of its residues
  (`exists_threeValley9_any_res_value`).
- So, with the one-, two- and four-valley classes, the 9-cycles of every
  width-`w` chain graph have a value given values of the three- and
  four-valley classes (`classBound9c`,
  `exists_nine_cycles_value_of_corners`).
- Given values of the residues, its size is at most
  `4^9 + 1 + 4^9 classBound9`, each class `O(w^4 N)` plus the residues'
  bound (`classBound9`, `exists_nine_cycles_value_of_residues`).

### `NineCyclesValue.lean`

The 9-cycles valued with no residue:

- Take an alone class read from `q` with free windows `[0, 2)`,
  `[2, 4)`, `[4, 6)` and `[6, 9)`. It has a value of its cycles of size
  at most `4 planTopBound + 3`. Every two consecutive windows run at most
  five positions (`exists_free9_value`, by `exists_rot4_value`).
- Every corner class over nine positions has such windows. A `Shape243`,
  `Shape225` or `Shape2223` class is read from its valley `p`. A
  `Shape234` class is read from its valley `p + 5`
  (`exists_shape234_free_value`, `exists_shape243_free_value`,
  `exists_shape225_free_value`, `exists_shape2223_free_value`).
- So the 9-cycles of every width-`w` chain graph have a value of size at
  most `4^9 + 1 + 4^9 classBound9c`, with both corner bounds `O(w^4 N)`
  (`exists_nine_cycles_value`).

### `TenCycles.lean`

The 10-cycles' valley counts:

- Take a consistent pattern over ten positions with neither one nor two
  valleys. Read from a wrap valley, it has exactly two further valley
  exits, exactly three, or four at `2`, `4`, `6` and `8`
  (`exists_valleys10`). This is because every exit lies in `[2, 8]`, any
  two lie two apart, and halving the exits is injective into `[1, 4]`.
- With exits at `2`, `4`, `6` and `8`, no tuple at an odd offset is fat
  at its first value alone, and none at an even offset is fat at its
  second (`marks_of_fiveValleys10`).

### `FourValleys10.lean`

Four valleys over ten positions with windows two, three, two and three
long (`Shape2323`). `shape2323_shift` reads the same shape five on.

- Each top's diagonal to the cut five offsets on has both halves five
  long, so `exists_top9_value` values it. It is charged at the top,
  except on the half meeting the tuple at offset `3` fat at the wrong
  end. That half is charged at its far end, beside its residue:
  `res2323a` for the top at `p`, and `res2323b` for the top at `p + 7`
  (`exists_tops2323_value`).
- Given values of the residues, the four tops sum to a value of the class
  (`exists_shape2323_res_value`).
- Every class read from a wrap valley with valley exits two, three, two
  and three apart is such a class. It is valued given values of the
  residues (`exists_fourValley10_2323_res_value`), or of every
  `Shape2323` reading's cycles (`exists_fourValley10_2323_value_of_shapes`).

### `ThreeValleys10.lean`

Three valleys over ten positions with windows two, four and four long
(`Shape244`). Each valley's diagonal to the offset five on has both
halves five long, and every window at most four. So `exists_top9v_value`
values each top.

- The top at `p + 6` is charged at the top on both halves.
- The top at `p` is charged at its far end when a tuple at offset `3` or
  `4` is fat at its first value alone.
- The top at `p + 2` is charged at its far end when a tuple at offset `7`
  or `8` is fat at its second value alone.
- Each far-end charge comes with its residue (`res244a`, `res244b`).
  Given values of the residues, the class has a value
  (`exists_shape244_res_value`).
- So does every class read from a wrap valley whose windows are two, four
  and four long in some order (`exists_threeValley10_244_res_value`).
  Instead of the residues, a value of every `Shape244` reading's cycles
  is also enough (`exists_threeValley10_244_value_of_shapes`).

### `ThreeValleys10b.lean`

Three valleys over ten positions, windows three, three and four:

- Take a three-valley top's plan whose flags charge some halves at their
  far ends. It values all the top's cycles, given a value of the cycles
  the flags leave (`exists_top9v_left_value`).
- The shape is `Shape334`, with each top joined to the offset five on. A
  half is charged at the top when the window past its middle cut has no
  tuple fat at the wrong end. Otherwise it is charged at its far end,
  when the window before that cut allows it. When neither does, there is
  no plan.
- So each top leaves a leftover set by the tuples at offsets `1`, `4`,
  `7` and `8` (`lo334a`, `lo334b`, `lo334c`).
- Given values of the leftovers, the class has a value
  (`exists_shape334_res_value`).
- So does every class read from a wrap valley whose windows are three,
  three and four long in some order (`exists_threeValley10_334_res_value`).
  Instead of the leftovers, a value of every `Shape334` reading's cycles
  is also enough (`exists_threeValley10_334_value_of_shapes`).

### `ThreeValleys10c.lean`

Three valleys over ten positions, windows two, three and five:

- Take a four-cut top's plan whose flags charge some halves at their far
  ends. It values all the top's cycles, given a value of the cycles the
  flags leave (`exists_top9_left_value`).
- The shape is `Shape235`, cut once more at `p + 7`. So the four cuts lie
  two, three, two and three apart, and each top's diagonal to the cut
  five on has both halves five long.
- The tops at `p` and `p + 5` leave only far-end residues (`res235a`,
  `res235c`).
- The tops at `p + 2` and `p + 7` leave every cycle when the tuple at
  offset `3` is fat at its second value alone and the one at `6` at its
  first (`lo235b`, `lo235d`).
- Given values of these, the class has a value
  (`exists_shape235_res_value`).
- So does every class read from a wrap valley with windows two, three
  and five long in that cyclic order (`exists_threeValley10_235_res_value`).
  Instead, a value of every `Shape235` reading's cycles is also enough
  (`exists_threeValley10_235_value_of_shapes`).

### `ThreeValleys10d.lean`

The mirror of `ThreeValleys10c.lean`, with windows two, five and three
long (`Shape253`), cut once more at `p + 5`:

- The tops at `p + 2` and `p + 7` leave only far-end residues
  (`res253b`, `res253d`).
- The tops at `p` and `p + 5` leave every cycle when the tuple at offset
  `5` is fat at its second value alone and the one at `8` at its first
  (`lo253a`, `lo253c`).
- Given values of these, the class has a value
  (`exists_shape253_res_value`).
- So does every class read from a wrap valley with windows two, five and
  three long in that cyclic order (`exists_threeValley10_253_res_value`).
  Instead, a value of every `Shape253` reading's cycles is also enough
  (`exists_threeValley10_253_value_of_shapes`).

### `RunValleys10.lean`

Runs of three valleys two apart over ten positions. The shape is
`Shape2233`: free windows `[0, 2)`, `[2, 4)`, `[4, 7)` and `[7, 10)`, cut
at `p`, `p + 2`, `p + 4` and `p + 7`.

- The tops at the run's ends have no balanced diagonal. The half from
  either one to the offset five on has two valley exits. So their cycles
  are given (`run2233a`, `run2233c`).
- The top at `p + 7` is charged at the top. The top at `p + 2` leaves
  only far-end residues (`lo2233b`).
- Given these, the class has a value (`exists_shape2233_value`).
- So does every class read from a wrap valley with windows two, two and
  six long, or two, two, three and three long, in that cyclic order
  (`exists_threeValley10_226_value`, `exists_fourValley10_2233_value`).
  Instead, a value of every `Shape2233` reading's cycles is also enough
  (`exists_threeValley10_226_value_of_shapes`,
  `exists_fourValley10_2233_value_of_shapes`).

### `TenCyclesValue.lean`

The 10-cycles given their cores:

- Two further valley exits are at one of fifteen places
  (`exits_three10`). So every three-valley class is valued given a value
  of every reading of its shape (`exists_threeValley10_any_value_of_shapes`),
  or given what its tops leave (`exists_threeValley10_any_value`).
- Every four-valley class has windows two, three, two and three; two,
  two, three and three; or two, two, two and four long. The first two are
  valued by their shapes, and the last is given (`Valleys2224`,
  `exists_fourValley10_any_value_of_shapes`,
  `exists_fourValley10_any_value`). So is the five-valley class
  (`Valleys22222`).
- Sum over every alone pattern. Given values of the three-, four- and
  five-valley classes, the 10-cycles of every width-`w` chain graph have
  a value of size at most `4^10 + 1 + 4^10 classBound10c`
  (`classBound10c`, `exists_ten_cycles_value_of_corners`).
- Given what the tops leave, the size is at most
  `4^10 + 1 + 4^10 classBound10`, each class `O(w^4 N)` plus the given
  values' bound (`HasClassValue`, `classBound10`,
  `exists_ten_cycles_value_of_cores`).

### `SkeletonCharge.lean`

Charges through composite chains:

- Over a relation covered by `K` chains, take the pairs whose second
  value weighs at most their first, each paying at most its second
  value's weight. They pay at most `K` times the sums of the weights
  (`sum_le_of_below`, by Lemma A weighted).
- The composites of a chain from each of two covers cover the composite
  relation (`compose_subset_biUnion`). They are chains when every middle
  value has one tuple in the second chain (`compose_chains_isChain`,
  Lemma P), or, as a second value, in the first
  (`compose_chains_isChain_mirror`, `lemmaP_mirror` in `LemmaP.lean`). So
  two composed relations covered by `K` and `L` chains are covered by
  `K L` chains.
- A two-step center path from position `j` is a pair from `j` followed by
  a pair out of its second value (`card_pathsFrom_le_sum`). Suppose every
  pair from `j` has its second value weighing at most its first, and
  every value's pairs out number at most its weight. Then the paths
  number at most `K` times the weights summed over the pairs' values
  (`card_pathsFrom_le_of_below`). This is the skeleton charge of a
  diagonal half.
- Mirrored, a path from `j` is a pair from `j + 1` preceded by a pair
  into its first value. It is charged at the lighter first end
  (`sum_le_of_above`, `card_pathsFrom_le_sum_prev`,
  `card_pathsFrom_le_of_above`).
- A center pair over a window of two positions is two tuples chained
  through one value, the first at the window's cut
  (`mem_of_centerE_len_two`). When the first position's tuples are thin
  at their second value, `w * w` chains cover the window's center pairs
  (`exists_centerE_cover_of_thin`). When the second position's tuples are
  not fat at their first value alone, `w * (w * 16)` chains cover them,
  split by chain and run label (`exists_centerE_cover_of_notOut`).
- Conversely, two tuples chained through one value from such a window's
  cut are an arc set over it, so their ends are a center pair
  (`mem_centerE_of_len_two`). In a plan of windows all `L` long, the cut
  of window `n` lies `L n` past the first (`CutPlan.c_natCast`).
- Weight each value by its pairs out and in of a relation `S`. The
  weights over distinct values sum to at most twice the pairs of `S`
  (`sum_card_outOf_add_inTo_le`). So when `S` contains the center pairs,
  the two-step paths number at most `K` times four times the pairs of `S`
  (`card_pathsFrom_topE_zero_le`, `card_pathsFrom_topE_two_le`). These
  are the paths from position `0` of the pairs kept below the top, and
  from position `2` of those kept at position `3`.
- With two weights, the same charges are true when the middle pays its
  pairs into the other window, and the top's weight is at least the
  middle's (`card_pathsFrom_le_of_below_wt`,
  `card_pathsFrom_le_of_above_wt`).
- A center pair over a window of three positions is three chained tuples
  (`mem_of_centerE_len_three`). `(w * w) * (w * 16)` chains cover such
  pairs when the first tuples are thin at their second value and the last
  are not fat at their first value alone
  (`exists_centerE_cover_of_len_three`).
- Composing with at most `T` tuples into, or out of, each value gives at
  most `T` pairs per tuple (`card_compose_le_in`, `card_compose_le_out`).

### `Shape224Value.lean`

The `Shape224` classes valued through the skeleton:

- Cut at the four even offsets over eight positions. Windows splitting at
  their first or second tuple have at most `4 (4 w |A|)` arc sets
  (`sum_card_arcsOver_even_le`).
- Rank the values by their pairs out and in of a relation `S`. `S` has at
  most `4 (4 w |A|)` pairs, and contains the two ends of every two tuples
  chained from an even offset. Then the cycles with their top at `q` have
  a value of size at most `skelTopBound8`, which is `O(w^3 |A|)`
  (`skelTopBound8`, `exists_skelTop8_value`). The bound is
  `skelTopBound8` =
  `2 (4 (4 w |A|) + 1 + 8 w (16 w) 4 (4 (4 w |A|))) + (2 k + 2) 4 (4 w |A|)`.
  This
  needs a condition on the windows at the top's cut and before it: at
  their cuts they have tuples fat at their first value alone, or after
  them none.
- Every consistent `Shape224` class meets this at each of its cuts, with
  `S` the center pairs of the cut at `p`. The tuple at offset `5` is free
  to be fat at its first value alone. So the class has a value of its
  cycles of size at most `4 skelTopBound8 + 3`, with no residue
  (`exists_shape224_skel_value`).
- So suppose the `Shape233` residues `res233a` and `res233b` alone have
  values of size at most `B`. Then the 8-cycles of every width-`w` chain
  graph have a value of size at most
  `4^8 + 1 + 4^8 (classBound8 + 4 (topBound8 + B + 1) + 3 + 4 skelTopBound8 + 3)`
  (`exists_eight_cycles_value_of_res233`).

### `Shape233Value.lean`

The `Shape233` classes valued by a mixed rank, closing k = 8:

- Over a four-cut plan ranked by any `τ`, take the cycles whose values at
  cuts `1` and `3` rank below their value at cut `0`. They have a value,
  given bounds on the arc sets and the kept two-step paths
  (`exists_rankTop_value`).
- A window over a free stretch of at most three offsets has at most
  `(4 w)^2 |A|` arc sets (`card_arcsOver_le_of_freeOn`).
- A `Shape233` class's two-tuple paths from offsets `2` and `6` number at
  most `4 w |A|` each (`twoFrom`, `card_twoFrom_two_le`,
  `card_twoFrom_six_le`). Its rank `rank233` is a value's degree plus
  those paths out of and into it divided by `w`. It sums to at most
  `2 |E| + 8 |A|` (`sum_rank233_le`).
- Ranked so, each valley at `p`, `p + 2` and `p + 5` as top has a
  diagonal plan with both halves charged at the top. Over a three-long
  window the charge is at the middle's degree. Over the two-long window
  at `p` it is at the middle's two-tuple paths, fewer than `w` times one
  plus the top's rank.
- Each top is at most `top233Bound` =
  `2 (4 (4 w)^2 |A| + 1 + 8 (w w)(16 w) 2 (2 |E| + 8 |A|)) + (2 k + 2) 4 (4 w)^2 |A|`
  (`two_charge_le`, `top233_size_le`, `exists_top233_zero_value`,
  `exists_top233_two_value`, `exists_top233_five_value`).
- The three tops sum to a value of the class of size at most
  `3 top233Bound + 2`, with no residue (`exists_shape233_skel_value`).
- So the 8-cycles of every width-`w` chain graph have a value of size at
  most `4^8 + 1 + 4^8 (classBound8 + 3 top233Bound + 2 + 4 skelTopBound8 + 3)`,
  each part `O(w^3 N)` (`exists_eight_cycles_value`).

### `PlanRank.lean`

Tops ranked over a family of plans:

- A window's center pairs number at most its arc sets (`winPairs`,
  `card_winPairs_le`). Over a free stretch that is at most
  `(4 w)^(len - 1) |A|` (`card_arcsOver_le_of_freeOn_exp`). A center
  pair's ends start and end tuples of `A` (`fst_mem_of_centerE`,
  `snd_mem_of_centerE`).
- Over a window with a split, the two-step paths of kept center pairs are
  charged with run labels at `(16 w)^len` times two weights. This is at
  the top's cut, and mirrored at the cut before it
  (`card_pathsFrom_le_of_peak_wt`, `card_pathsFrom_le_of_peak_wt_three`).
- The rank `planRank` is a value's degree, plus, over every window of
  every plan, its center pairs out and in divided by `w` to the window's
  length less one. It sums to at most `2 |E| + 128 n |A|`. With every
  window having at most `w^(len - 1) c |A|` pairs, it sums to at most
  `2 |E| + 8 c n |A|` (`deg_le_planRank`, `out_div_le_planRank`,
  `in_div_le_planRank`, `sum_planRank_le`, `sum_planRank_le_c`).
- Rank the values so. Let every window be free and at most `L` long, and
  each half's two windows run at most `e + 1` positions. Take the cycles
  whose top among a plan's cuts is its cut `0`, with its cuts `0` and `2`
  kept by any filter. They have a value of size at most `planTopBoundL`
  (`exists_rankTopF_value`, `pow_charge_le_L`, `planTopBoundL`,
  `exists_planTop_valueL`).
  `planTopBoundL` =
  `2 (4 (4 w)^(L-1) |A| + 1 + 8 · 16^L 4^(L-1) w^e (2 |E| + 8 · 4^(L-1) n |A| + 2 |A|)) + (2 k + 2) 4 (4 w)^(L-1) |A|`.
- At `L = 3` this is `planTopBound` (`pow_charge_le`, `planTopBound`,
  `exists_planTop_value`). The bound is
  `planTopBound` =
  `2 (4 (4 w)^2 |A| + 1 + 8 · 65536 w^e (2 |E| + 128 n |A| + 2 |A|)) + (2 k + 2) 4 (4 w)^2 |A|`.
- Take a class read from `q` with free windows `a`, `b`, `c` and `d`
  long, each at most three, and every two consecutive ones at most
  `e + 1`. It has a value of its cycles of size at most
  `4 planTopBound + 3`, with each cut as top in turn (`exists_rot4_value`).
- Take a class read from `q` with free windows `g0`, `g1` and `g2` long,
  each at most `L`. Its window starts each have an offset `d` on strictly
  inside the next window, with `d` and `k - d` at most `e + 1`. It has a
  value of its cycles of size at most `3 planTopBoundL + 2`, ranked over
  the three plans cut at the starts and those offsets
  (`exists_tops3_value`).

### `TenCyclesPlan.lean`

The 10-cycles through the plan rank, given their run classes:

- An alone class read from `q` with free windows `[0, 2)`, `[2, 5)`,
  `[5, 7)` and `[7, 10)` has a value of its cycles of size at most
  `4 planTopBound + 3` (`exists_free10_value`, by `exists_rot4_value`).
  The `Shape2323`, `Shape235` and `Shape253` classes have such windows
  (`exists_shape2323_free_value`, `exists_shape235_free_value`,
  `exists_shape253_free_value`).
- A `Shape244` or `Shape334` class has its three valleys' offsets five on
  strictly inside the windows after their own, with every window at most
  four long. So it has a value of size at most `3 planTopBoundL + 2`
  (`exists_shape244_plan_value`, `exists_shape334_plan_value`, by
  `exists_tops3_value`).
- So suppose the `Shape2233`, `Valleys2224` and `Valleys22222` classes
  have values of size at most `B`. These are the classes with a run of
  three valleys two apart. Then the 10-cycles of every width-`w` chain
  graph have a value of size at most `4^10 + 1 + 4^10 classBound10p`,
  each class `O(w^4 N)` plus `B` (`classBound10p`,
  `exists_ten_cycles_value_of_runs`).

### `FourValleys.lean`

Four valleys valued from the diagonal:

- A cycle's values at four distinct positions have exactly one top, so
  the four tops' values sum (`exists_sum_tops4`).
- Over eight positions, take an alone class read from `q`, cut at the
  even offsets. It has no tuple fat at its first value alone at odd
  offsets, and none fat at its second value alone at offset `4`. Then its
  cycles with top at `q` are valued by the diagonal at size
  `O(w^3 |E|)` (`mark_out_iff`, `mark_in_iff`, `exists_fourTop8_value`).
- A consistent pattern read from a wrap valley with three further valley
  exits has them at `2`, `4` and `6`, with the entering witnesses at the
  odd offsets (`marks_of_fourValleys8`). So, rebased at each valley, the
  four tops sum to a value of the class's cycles of size `O(w^3 |E|)`
  (`exists_fourValley8_value`).

### `ThreeValleys.lean`

Three valleys of an alone class peeled from the top:

- The plan cuts at the three valleys and after the tuple leaving the
  second (`topPlan`, windows `l0`, `1`, `l1 - 1`, `k - l0 - l1`).
- Every window with no tuple fat at its second value alone before one fat
  at its first value alone splits at its last tuple fat at its first
  value alone (`exists_alone_split`).
- Suppose the middle window has no tuple fat at its second value alone
  before its last tuple. Then the cycles whose top is the first valley
  have a value of size
  `O(k U + U w + (16 w)^l0 |E| + (4 w)^(l1 - 2) (16 w)^(k - l0 - l1) |E|)`
  (`exists_topThree_value`). Here `U = 4 (4 w)^M |A|`.
- Ranking by degree, then value, is a strict total order (`below_asymm`,
  `below_trans`, `below_total`). So values of the cycles with each of
  three tops sum to a value of all the cycles (`exists_sum_tops`).
- Mirrored, the plan cuts before the tuple that enters the valley after
  the top (`mirPlan`). Suppose the middle window has no tuple fat at its
  first value alone after its first. Then the cycles with the top at the
  second cut have a value of size
  `O(k U + U w + (16 w)^l2 |E| + (4 w)^(l1 - 2) (16 w)^l0 |E|)`
  (`exists_topThree1_value`).

### `BalancedSplit.lean`

A large leaf set of a valid value splits at a product subterm. Every leaf
set `T` of more than `h ≥ 1` leaves passes through a product `mul s u`
with `T = A ∪ B ∪ C`. Here `A` is a leaf set of `s` and `B` one of `u`,
both with at most `h` leaves, and the context `C` has fewer than
`|T| - h`. Every leaf set of `s`, joined with every one of `u` and with
`C`, is again a leaf set of the value (`FVal.exists_split`).

### `DigitShifts.lean`

Digit shifts whose window sums determine them. Take `m = k / 2` digits in
base `4 w` (`dig`, `unit`, `coefs`, `vec`, `unit_eq_sum`):

- positions below `m` add `c (4 w)^i` for `0 ≤ c < w`;
- positions `m` to `2 m` add `c (4 w)^(i - m)` for `-2 w < c ≤ 0`;
- an odd `k`'s last position adds `c` times the all-ones digit vector.

Then:

- Two positions of a window of at most `m` read different digits
  (`dig_ne`, through `mod_eq_ite`). At most one lies past `2 m`
  (`eq_of_two_le`).
- Coefficients differ by less than `2 w` (`abs_sub_lt`).
- Base-`4 w` expansions with coefficients below the base vanish only when
  the coefficients do (`eq_zero_of_sum_mul_pow`).

So over any window of at most `m` cyclically consecutive positions, the
sum of the shifts determines every coefficient (`window_inj`).

### `DigitFamily.lean`

The digit family as a chain graph, and its cycles fixed by most of their
tuples:

- Values of `Fin (k Q)` are a position and a number (`domD`, `div_lt`,
  `eq_of_div_mod`, `div_eq_of_domD_eq`).
- A tuple steps to the next position and adds one of its digit shifts
  (`IsEdge`, `edges`, `mem_edges`, `coefOf`, `coefOf_eq`, `coefOf_mem`,
  `unit_pos`, `domD_succ`).
- The shifts by one coefficient form one chain. So the family is a chain
  graph of width `2 w` (`eq_of_natAbs_eq`, `natAbs_lt`, `graph`).
- A cycle's numbers step by its coefficients (`cyc`, `domD_cyc`,
  `div_cyc`, `edge_cyc`, `cc`, `step`, `val_add_natCast`), and sum over a
  run (`num_add`).
- Two cycles agreeing at both ends of a run of at most `k / 2` positions
  agree inside it (`eq_on_window`). Two agreeing on their tuples at all
  positions but at most `k / 2` are equal (`eq_of_agree`,
  `eq_of_mem_tupleSet`, `eq_of_shared`).
- A cycle has `k` tuples (`card_tupleSet`).

### `DigitBound.lean`

The digit family attains `N w^ceil((k-2)/2)` for every factorized value:

- Three swaps of split parts, each preserving at least `k - h` members,
  take a set to another splitting at the same factors (`eq_of_split`).
- Free coefficients below `w`, one per digit and one more for odd `k`,
  give a cycle from every start number at least `R` from both ends. The
  proof uses `fv`,
  `coefFree`, `pre`, `R`, `one_le_R`, `sum_range_split`, `pre_k`,
  `fv_nonneg`, `fv_lt`, `coefFree_mem`, `unit_le`, `abs_pre_le`,
  `mkCyc`, `mkCyc_div`, `mkCyc_num`, `val_succ`, `pre_succ`,
  `mkCyc_step`, `mkCyc_mem`, `cc_mkCyc`). The cycles are distinct for
  distinct parameters (`eq_of_coefFree`, `params`, `mem_params`,
  `mkCyc_injOn`).
- So the cycles number at least `(Q - 2 R) w^ceil(k/2)` (`card_cyc_ge`).
  The tuples number at least `Q - 2 R` and at most `2 k w Q`
  (`card_edges_ge`, `card_edges_le`).
- In a valid value, distinct cycles split at distinct product subterms
  (`card_cyc_le_size`).

So once `Q ≥ 4 R`, every valid factorized value of the `k`-cycles has
`N w^((k-1)/2) ≤ 4 k size`, in a chain graph of width `2 w` (`size_ge`).

### `HubDegree.lean`

The degree order meets `N^1.5` at width 2:

- Every chain graph on a finite type has an injective order
  non-increasing in degree (`exists_degree_order`).
- A chain graph on `ℕ` is read on `Fin M`, with its relation names sent
  through an injective map, here into `ZMod 6` (`restrict`,
  `SixDomains.rel_inj_zmod`). This preserves its tuples, degrees and size
  (`mem_restrict`, `restrict_deg`, `restrict_card`). So the hub of
  `HubWedge.lean` is a valid input of `degree_order_split` and Theorem V
  (`hub`, `hub_loopless`).
- Its alphas have degree at least `2 d + 2`. The middle's `x1`, `x2`, `z`
  have at most `2 d`, `d + 1`, `2` (`deg_alpha`, `deg_x1`, `deg_x2`,
  `deg_z`).
- So in any order non-increasing in degree, each alpha's meeting values
  include all `d^2` middle values (`mem_meet3`, `middle_mem_meet3`). That
  is at least `d^3` in all (`sum_meet3_ge`), against `N ≤ 12 d^2`
  (`card_rel_le`, `card_hub_E_le`).
- So `N^3 ≤ 1728 (∑ meet3)^2` (`hub_meets_rate`), with
  `degree_order_split`'s upper bound on the same graph
  (`hub_degree_order`).

### `HubProduct.lean`

The hub's best value is one product of about `1.1 N`:

- Its hexagons as raw value tuples (`hexagons`, `mem_hexagons`) are
  exactly the hub hexagons `(s, 0, j, j d + u, j, 0)` and each alpha's
  private ones, every step forced (`hubHex`, `privHex`, `hubHex_mem`,
  `privHex_mem`, `hexagon_cases`, `hexagons_eq`).
- So the hub hexagons are the product of the `d` alphas with the `d^2`
  middle paths (`hubSet`, `card_hubSet`), beside `d^2` private ones
  (`privSet`, `card_privSet`, `disjoint_hub_priv`).
- `N = 8 d^2 + 4 d` (`card_union_inj`, `card_rel0` … `card_rel5`,
  `card_hub_E`).
- The one-product value with the private hexagons listed costs
  `9 d^2 + d + 4` (`productCost`, `productCost_eq`), at most
  `1.125 N + 4` (`productCost_le`).
- Every tuple lies on a hexagon (`tuple_on_hexagon`).

### `ShortRuns.lean`

Short runs do not bound in-degree:

- Take `w` copies of a staircase whose in-runs have `R = r + 1` values,
  with copy `c` shifted by `c r` (`stair`, `stairs`, `mem_stair`). They
  are chains (`stair_chain`). Every in-run has `R` values, and every
  out-run at most two (`card_inRun`, `card_outRun_le`).
- They are a minimum cover of their union, whose width is exactly `w`
  once `R ≥ w`. The anti-diagonal `(w r - i, i)` is an antichain of `w`
  (`stairs_coveredBy`, `stairs_width_ge`, `width_stairs`).
- Yet every value takes in-tuples from all of `k r, …, (k + w) r`, so its
  in-degree is `w (R - 1) + 1` (`indeg_ge`). That is `139` at `w = 6`,
  with runs of `24`.

### `NestedKeying.lean`

Every fixed keying is superlinear at width 2, while the best value is
linear. The file transcribes `multi_base_hexagon_nested.py`.

- A value's live walk levels and meeting values (`dwF1` … `dwB3`,
  `dwMeet`) price the opposite-value keying (`costOpp`).
- Its outer pairs are grouped by the content of their middle 4-paths
  (`midL`, `midR`, `midContent`, `midContents`). Stored as rectangles of
  rows with equal partner sets, they price the middle-content keying
  (`rows`, `partners`, `rect`, `pairsCost`).
- Whatever the new middles cost, the opposite-value, middle-content and
  cheaper keyings' sizes are each at least the smaller of the two, summed
  over the values with meeting values (`oppSize`, `nestedSize`,
  `cheaperSize`, `keyFloor`, `keyFloor_le_opp`, `keyFloor_le_nested`,
  `keyFloor_le_cheaper`).

The hub fan is the hexagon hub's shared middle with each alpha's fan
`x1_{s,a} → x2_{s,a} → z_s → hub4_s → x5_{s,b}`. It has two chains per
relation (`HubFan.rel`, `ch_chain`) and `N = 7 d^2 + 5 d` (`card_fan_E`).

- Every order non-increasing in degree takes the alphas while all they
  reach is live (`deg_alpha`, `deg_X1` … `deg_x5`, `early`).
- Each alpha meets the `d^2` shared middle values (`middle_mem_dwMeet`,
  `costOpp_alpha`), and has `d` groups of `d` partners
  (`fan_midContent`, `pairsCost_alpha`).
- So `keyFloor ≥ d^3` (`keyFloor_ge`), and each keying's size has
  `N^3 ≤ 1728 size^2` (`fan_keyings`).
- Theorem V's per-pair keyed value of the same graph is at most `272 N`
  (`fan_hdom`, `fan_hrel`, `fan_best_linear`).

### `TightSharing.lean`

Sharing on the tight family:

- A value lists a tuple as a thin-start backward meeting edge when the
  tuple is live, runs from one of the value's meeting values, and ends
  behind one of its thin backward starts (`Lists`, `ffMeet`, `lists_iff`).
- On a finite graph, Theorem G's thin-start backward meeting edges are
  the sum over tuples of the values listing each (`listers`,
  `card_listers`, `sum_listers`).
- Read the family under any chain cover, with any number of chains
  (`cgraph`), that puts each run in one chain. A core R3 tuple is listed
  by exactly the alphas whose tuple from `x5 = 0` shares its chain with
  none of their private tuples (`live_at_alpha_cover`, `fatOut_run`,
  `fatIn_x5_iff`, `alpha_lists_cover`, `listers_core_cover`).
- With each alpha's private tuples in one chain, no value lists a private
  R3 tuple (`fatIn_priv_cover`, `listers_priv_cover`).
- So each core R3 tuple has `w^3` listers under the stated cover
  (`listers_core`, `ncard_listers_core`, `listers_priv`). It has
  `w^3 - 1` under `chK` (`chK_chain`, `chK_x5_iff`, `listers_core_K`,
  `ncard_listers_core_K`, `listers_priv_K`). `chK` is the stated cover
  with the last alpha's private tuples in the chain of `x5 = 0`. That is
  how the checker's greedy chain cover partitions R5 (`TightGreedy.lean`).
- Degrees do not read the cover, so both covers have the same fat-thin
  orders (`isOrder_iff_K`).

### `SquarePartitions.lean`

Every threshold partition of the square is quadratic at width 2. The
square's cycles (`cycles`, `mem_cycles`) are stored by `(alpha, gamma)`
or `(beta, delta)`, and priced as `block_size` prices them (`agSize`,
`bdSize`). Each key costs at least two (`agSize_ge`, `bdSize_ge`).

The file transcribes `multi_base_hub_hierarchy.py` and
`multi_base_hub_padding.py`:

- the one-variable hub partition, with hubs heavy on the cycles or by raw
  degree (`hubSplit`, `betaHubs`, `betaOnly`, `rawHubs`);
- alpha hubs before beta hubs (`alphaHubs`, `twoLevel`);
- big blocks first (`bigAg`, `agCells`, `restAg`, `bdCells`, `bigBd`,
  `bigBlocksFirst`). Its loop order does not matter, by
  `disjoint_bdCells`.

Three instances show the partitions are quadratic:

- On the alpha-gamma hub instance with `c ≥ 8`, every beta is a hub both
  ways. The `m^2` hub cycles take `m^2` `(beta, delta)` keys
  (`AGHub.beta_hub`, `AGHub.raw_hub`, `AGHub.hubSplit_ge`,
  `AGHub.betaOnly_ge`, `AGHub.rawHubs_ge`).
- On the cross instance with `s ≥ 8`, every alpha is a hub. The `L^2` hub
  cycles take `L^2` `(alpha, gamma)` keys (`Cross.alpha_hub`,
  `Cross.twoLevel_ge`).
- On the overlap instance with `L ≥ 8`, the hub block is big
  (`Overlap.big00`). It takes each diagonal block's shared cell
  (`Overlap.taken_hub`). So every diagonal block is refused, and its
  `k^2` private cycles stay flat (`Overlap.pp_flat`,
  `Overlap.bigBlocksFirst_ge`).

Every relation of each instance is two chains (`width_le_two`), and
`N ≤ 4 (n + n p)` (`N_le`).

- So at `c = s = L = 8`, each partition is at least `N^2` over a constant
  (`betaOnly_quadratic`, `rawHubs_quadratic`, `twoLevel_quadratic`,
  `bigBlocksFirst_quadratic`). It is above every `C N`
  (`betaOnly_not_linear`, `rawHubs_not_linear`, `twoLevel_not_linear`,
  `bigBlocksFirst_not_linear`).
- Keying every cycle by one fixed pair is quadratic too: `(beta, delta)`
  on the alpha-gamma hub instance, and `(alpha, gamma)` on the cross
  instance (`AGHub.betaDeltaKey_ge`, `Cross.alphaGammaKey_ge`,
  `fixedKey_quadratic`).

### `JoinSide.lean`

The side a join expands from. The square's join work is counted as
`multi_base_pyramid.py` counts it (`out`, `inn`, `mem_out`, `mem_inn`).
With alpha and beta bound, the gamma side is `viaGamma` and the delta
side `viaDelta`. The file defines:

- the adaptive join, which takes the smaller side at each pair (`pairs`,
  `adaptiveWork`);
- the fixed sides (`gammaSideWork`, `deltaSideWork`);
- the fixed variable orders (`genericWork`, `closingWork`,
  `closing_ge_of`).

The input is ordered. Beta idles while alpha and gamma advance, then
alpha idles while beta and delta advance (`Phases.R1` … `Phases.R0`).
Each relation is one chain (`Phases.width_le_one`), and `N = 8 n`
(`Phases.card_N`).

- Beta `0`'s gamma side and alpha `n`'s delta side have `n` steps
  (`Phases.viaGamma_zero`, `Phases.viaDelta_n`). So each fixed side and
  order is at least `n^2` (`Phases.gammaSide_ge`, `Phases.deltaSide_ge`,
  `Phases.generic_ge`, `Phases.closing_ge`).
- Every pair has a side of one step (`Phases.viaDelta_lo`,
  `Phases.viaGamma_hi`). So the adaptive join is at most `4 n`
  (`Phases.adaptive_le`).

So the fixed choices are at least `N^2 / 64` and above every `C N`, while
the chosen side is at most `N / 2` (`Phases.fixed_quadratic`,
`Phases.fixed_not_linear`, `Phases.adaptive_linear`).

### `QueryRoute.lean`

Routing a query through stored pieces:

- A route lists its cut points. Each step is a Pyramid node or a stored
  span (`Piece`, `IsRoute`, `plan_route` in `multi_base_pyramid.py`).
- Under the Cut law, every route reads the span's value (`routeVal`,
  `routeVal_eq`).
- Unit nodes give a route to every later cut (`exists_route`). So the
  fewest pieces are defined (`shortest`, `exists_shortest`), and never
  exceed any route (`shortest_le`).
- A tiling by Pyramid nodes is a route with one piece per node
  (`route_of_reads`). So the Pyramid's dyadic route has at most
  `2 ⌈log2 n⌉` pieces, and bounds the shortest (`dyadic_route`,
  `shortest_le_log`).
- Storing more spans never lengthens it (`shortest_mono`), and a stored
  span is one piece (`shortest_kept`).

### `BipartiteWidth.lean`

A complete bipartite block is as wide as its smaller side, in any order:

- A relation is at least as wide as each part (`Bipartite.coveredBy_mono`,
  `Bipartite.width_mono`).
- An antichain of `t` tuples needs `t` chains (`Bipartite.le_of_antichain`).
- The rows or the columns of `A ×ˢ B` cover it. The `i`-th smallest of
  `A` with the `i`-th largest of `B` are an antichain. So its width is
  `min |A| |B|` (`Bipartite.coveredBy_rows`, `Bipartite.coveredBy_cols`,
  `Bipartite.width_product`). Relabeling both domains by injections does
  not change it (`Bipartite.width_product_relabel`).
- Glue `w + 2` copies of R9's cluster family at the backward hubs and
  rest starts, each with its own meeting values (`GluedR9.R3`). The
  result contains `K(w (w + 2), w^3)` (`GluedR9.block_sub`,
  `GluedR9.card_Z0`). So `R3` is at least `w (w + 2)` wide in any order.
  It is exactly that wide in its own order, one chain per copy and offset
  (`GluedR9.le_width_relabel`, `GluedR9.width_R3`).
- Take the cluster half of R18's both-kinds family,
  `cluster_instance(2 k, 2^k)` (`ClusterR1.R1`). It has two-step values
  `2 k` per set of at least two of `2 k` chains (`ClusterR1.card_sets`).
  It contains the values `y1` of residue `0` against a whole block, and
  its laps are chains. So its `R1` is exactly
  `t = ⌈(2^k + 4 k - 3) / (4 k - 2)⌉` wide (`ClusterR1.block_sub`,
  `ClusterR1.coveredBy_laps`, `ClusterR1.width_R1`,
  `ClusterR1.width_bothKinds`). It widens any relation that contains it,
  under any relabeling (`ClusterR1.le_width_union`).
- `t` is `2, 2, 3, 3, 4` for `k = 2` to `6` (`ClusterR1.t_small`). It is
  above `2 k + 1` exactly from `k = 10` on (`ClusterR1.lt_t_iff`).
  `(4 k - 2) t` is between `2^k` and `2^k + 8 k - 5`
  (`ClusterR1.t_rate`).

### `GridProduct.lean`

The hub grid's best value is linear, one product per hub:

- Its hexagons as raw value tuples (`hexagons`, `mem_hexagons`) are
  exactly of two kinds, every step forced (`hubHex`, `privHex`,
  `hubHex_mem`, `privHex_mem`, `hexagon_cases`, `hexagons_eq`). For each
  hub `(c, c2)`, there are the hexagons through an alpha's two run values
  in chain `c` and a value of the hub's block. And there are each alpha's
  private ones.
- Each hub's hexagons are the product of its `4 M` alpha sides with its
  `D = 2 M` block values (`hubProd`, `card_hubProd`).
- Distinct hubs' products are disjoint (`disjoint_hubProd`), so there
  are `M · 4 M D` hub hexagons (`card_hubSet`). None meets the `M P`
  private ones (`privSet`, `card_privSet`, `disjoint_hub_priv`).
- Store one product per hub, each side by its three values, four entries
  per product, and the private hexagons by their six tuples. Then the
  value costs `18 M^2 + 4 M + 6 M P` (`productCost`, `productCost_eq`),
  at most `9 N / 4` (`productCost_le`).
- Every tuple lies on a hexagon (`tuple_on_hexagon`).

### `BandSharing.lean`

Sharing on bands. All six relations are the band of width `w` on `m`
values (`rels`).

- A value listing a tuple has a thin tuple into it whose first value is a
  partner of the tuple's second value `x4`.
- So take any chain cover whose thin tuples `(x, a)` lie on the lowest
  diagonal `x = a + w - 1`, or in the corner `x + a ≤ w - 2`
  (`ThinShape`). The listers are values from `x4 + 2 - 2 w` to
  `max x4 (w - 2)` of one domain (`lists_mem`). There are at most
  `2 w - 1` of them in every order (`ncard_lists_le`).
- The cover `bandLab`, `min (min i ((i + w - 1 - j) / 2)) (m - 1 - j)`,
  has chains for classes and thin tuples of that shape (`bandLab_chain`,
  `bandLab_thin`, `bandCov_cover`, `bandCov_thinShape`,
  `ncard_lists_band_le`).
- With only domain-`0` values before each lister, the tuple `(x4, x4)` of
  relation `3` is listed by exactly the values `x4 + 2 - 2 w, …, x4`
  (`live_dom0`, `lists_of_dom0`, `lists_diag`). There are `2 w - 1` of
  them once `2 w - 2 ≤ x4 ≤ m - w` (`ncard_lists_diag`).
- Interior values have the largest degree, `4 w - 2` (`card_row_le`,
  `card_col_le`, `card_row_eq`, `card_col_eq`, `deg_eq`, `deg_le`,
  `deg_interior`, `deg_far`, `deg_pos`).
- So take an injective order non-increasing in degree that takes values
  of one degree by domain (`IsCanon`, `canon_before`). The checker's
  order `canonPos` is one (`canonPos_isCanon`). It lists each such tuple
  with `3 w - 3 ≤ x4 ≤ m - w` exactly `2 w - 1` times
  (`ncard_lists_canon`). Its most values listing one tuple is exactly
  `2 w - 1` once `m ≥ 4 w - 3` (`max_lists_canon`).

### `GreedyCover.lean`

The checker's greedy chain cover, `chain_partition`. The file models the
pass:

- tuples in lexicographic order (`LexLt`, Python's `sorted`);
- each step on the tails in ascending order, paired with their chains
  (`gstep`). Python's `bisect_right` and `bisect_left` are read on the
  sorted tails as counts;
- the pass over a tuple list (`grun`, `grun_append`).

What a step does:

- A step on tails below, at most and above the tuple's second value joins
  the middle chain. On tails all above it, the step opens a new one
  (`gstep_mid`, `gstep_none`).
- When the tails fall strictly as the chain number rises (`stateOf`,
  `stateAbove`, `stateOf_split`, `stateOf_congr`, `stateAbove_congr`), a
  step joins the first chain whose tail is at most the tuple's second
  value, or opens a new chain (`gstep_join`, `gstep_new`).
- On any sorted tails, a step joins the chain of the last tail at most
  the tuple's second value, ties included. The tails stay sorted, and the
  step replaces that tail (`gstep_tie`, `split3`, `gstep_sorted`,
  `mem_gstep`).

What the pass does, over a list in strictly increasing lexicographic
order (`LexLe`, `sortedList`, `sortedList_lexLt`):

- The tails stay sorted, with distinct chains. Each chain's tuples are at
  most its tail in the second value, and pairwise comparable. Each tail
  is a second value of its chain (`GInv`, `grun_snoc`, `ginv`).
- So `chain_partition` makes a chain cover with fewer chains than tuples
  (`chainIn`, `mem_zip_chainIn`, `chainIn_eq_of_mem`, `chainIn_comparable`,
  `chainIn_lt`, `chainIn_of_map`).
- Neighbors whose second values leave no earlier tuple's second value
  between or at the first go in one chain (`exists_split_adj`,
  `chainIn_next`).
- A relation whose second value never falls along the lexicographic order
  is one chain, chain `0` (`grun_one`, `grun_mono`,
  `chainIn_eq_zero_of_mono`).
- Take a later tuple whose second value is at least an earlier one's.
  Every tuple between them is below the earlier one in the second value.
  No tuple before the earlier one is at its second value or between the
  two. Then the later tuple joins the earlier one's chain, and none of
  the tuples between joins it (`grun_length`, `grun_below`,
  `chainIn_jump`).
- Sorted lists with the same members are equal (`eq_of_lexLt`).

### `GreedyBand.lean`

The checker's greedy chain cover of the band is `bandLab`:

- On the band, the state before `(i, j)` has `nch w i j` chains with
  tails `tail m w i j`. These are built from
  `H m w r c = min (r + w - 1 - 2 c) (m - 1 - c)` (`bandLab_spec`,
  `bandLab_le_nch`).
- The tails fall strictly (`tail_anti`). The first tail at most `j` is
  the label's (`tail_label_le`, `lt_tail_below`).
- The step takes them to the next tuple's state (`tail_next`,
  `tail_end`, `tail_start`, `gstep_band`, `stateAt_start`).
- So take the band in lexicographic order (`bandList`). It is the only
  strictly increasing list of the band's tuples (`mem_bandList`,
  `sorted_bandList`, `eq_bandList`). The pass puts every tuple in chain
  `bandLab` (`grun_row`, `grun_rows`, `grun_band`).

### `TightGreedy.lean`

The checker's greedy chain cover of the tight family gives each core R3
tuple `w^3 - 1` listers:

- `chain_partition` of each relation in lexicographic order is a chain
  cover (`tlist`, `gcov`, `gcov_chain`, `graphG`). Its chain number is
  capped at the family's size `NE` (`card_rel_le`, `gcov_val`).
- No two tuples of R0 share a second value (`rel0_snd`). So each alpha's
  two run tuples, neighbors in the order, go in one chain (`gcov_runs`).
- R5 in order is the tuples from `x5 = 0`, then each alpha's private
  tuples (`zerosFrom`, `privFrom`, `privsFrom`, `list5`, `mem_list5`,
  `sorted_list5`, `list5_eq`).
- The pass puts the first in chain `0`, every other alpha's private
  tuples in chain `1`, and the last alpha's in chain `0` (`st0`,
  `grun_zeros`, `stP`, `cP`, `stP_two`, `gstep_priv`, `grun_privFrom`,
  `grun_privsFrom`, `g5`, `grun_list5`, `gcov5_val`, `gcov5_zero`,
  `gcov5_priv`).
- So each alpha's private tuples share a chain (`gcov_privs`). Its tuple
  from `x5 = 0` shares that chain exactly for the last alpha
  (`gcov_x5_iff`). The partition of R5 is `chK`'s (`gcov5_iff_chK`).
- So the values listing a core R3 tuple are exactly the alphas other than
  the last, `w^3 - 1` of them. A private R3 tuple has none
  (`listers_core_G`, `ncard_listers_core_G`, `listers_priv_G`).

### `Konig.lean`

Kőnig's theorem, and start-keying's case (c) by a matching:

- The file defines matchings and covers of a finite set of edges
  (`IsMatching`, `IsCover`). Every matching is at most every cover
  (`matching_le_cover`), and at most its left and right ends
  (`card_matching_le_fst`, `card_matching_le_snd`).
- Some matching is as large as some cover (`nbrs`, `mem_nbrs`,
  `exists_matching_cover`). The proof takes the left ends of largest
  deficiency, and applies Hall's theorem with that many dummy right ends.
- So the case (c) triples are at most `2 W |Pc|`, plus `W` times a
  matching of the joins from `(h, z)` to `(y h z, x5)`
  (`triples_le_matching`).
- The heavy separated pairs are at most `W |R3|` (`card_Pc_le`).

### `StaircaseFunnel.lean`

The staircase funnel's widths. Value `i`'s two-step values `(i, j)`,
`j < s`, join meeting value `i + j`.

- Numbered value-major, R2 is exactly `⌈s / 2⌉` wide: one chain per
  `j / 2`, against an antichain at `j = s - 1 - 2 i` (`r2Value`,
  `mem_r2Value`, `coveredBy_r2Value`, `width_r2Value`).
- Numbered by meeting value first, R1 from the first steps `2 i + e` is
  exactly `s` wide: one chain per `j`, against the antichain of one
  meeting value (`r1Meet`, `mem_r1Meet`, `coveredBy_r1Meet`,
  `width_r1Meet`).

### `PooledCaseC.lean`

The pooled case (c) family's six relations and widths. There are
`k = w^2` rest starts with `s = 2 w + 1` holders each. Holder `(i, a)` is
at `pos w i a = (i / w) (s w) + a w + i % w` in Lemma G's block order, a
place of its own (`s`, `pos`, `inner_lt`, `pos_inj`).

- From first steps to two-step values the family is exactly `w` wide:
  one chain per block, against the antichain `a = 2 w - b` across blocks
  (`r1`, `coveredBy_r1`, `width_r1`).
- From rest starts to holders it is exactly `w` wide: one chain per
  `i % w`, against the antichain of the first block (`r5`,
  `comparable_r5`, `coveredBy_r5`, `width_r5`).
- The complete blocks from two-step values to meeting values, and from
  meeting values to `x4` values, are exactly `w` wide (`r2`, `r3`,
  `width_r2`, `width_r3`).
- From holders to first steps, and from `x4` values to rest starts, the
  family is one chain (`r0`, `r4`, `width_eq_one`, `width_r0`,
  `width_r4`).
- The six relations (`rel`) have `N = 9 w^3 + 7 w^2 + w` tuples
  (`card_r0` to `card_r5`, `card_rel`).

### `CaseCPairs.lean`

The checker's case (c) classification, `start_share_split`. The file
defines:

- out-runs and in-runs under a chain function per relation (`outRun`,
  `inRun`);
- the holders of a rest start, thin at the holder and fat at the rest
  start (`holders`, `mem_holders`);
- the two-step values through which a value reaches a meeting value by a
  first tuple fat at it (`witness`, `mem_witness`);
- the reached pairs `(z, x5)` and their users (`Reach`, `users`,
  `mem_users`);
- the largest width `W` (`maxWidth`);
- case (c), as more than `2 W` users with pairwise disjoint two-step
  values (`CaseC`);
- the separated pairs: each user of a case (c) pair with its meeting
  value (`sepPairs`, `mem_sepPairs`);
- the heavy pairs, which drop the disjointness (`heavyPairs`,
  `mem_heavyPairs`);
- the joins the matching reads: each case (c) triple's `(h, z)` to
  `(y2, x5)`, with `y2` its least two-step value (`leastWitness`,
  `joins`, `mem_joins`).

### `PooledPairs.lean`

The pooled family's case (c) pairs (`mem_r0` to `mem_r5`, `pos_lt`,
`pos_lt_pos_iff`). Here `W = w` (`maxWidth_rel`).

- Under any cover, a case (c) pair's users are holders of a rest start
  more than `2 w` of whose holders hold. So the separated pairs are at
  most `w^3 (2 w + 1)` (`caseC_users_imp`, `card_sepPairs_le`).
- Put each holder's two first tuples in one chain. Then holder
  `pos w i a` reaches each meeting value through two-step value `a` alone
  (`witness_pos`), and each `x4` is thin (`outRun_r4`).
- A holder holds when another holder of its rest start shares its chain
  (`inRun_r5`, `two_le_outRun_r5`, `mem_holders_pos`, `holders_subset`,
  `card_image_pos`).
- Take a rest start whose `2 w + 1` holders all hold. Every holder of it
  is a user of a case (c) pair at every meeting value (`caseC_users_of`).
- The separated pairs are those of such rest starts,
  `|fullStarts| (2 w + 1) w` of them (`fullStarts`, `sepPairs_eq`,
  `card_sepPairs`).
- The case (c) triples join `(pos w i a, z)` to `(a, i)`. So their
  largest matching has `|fullStarts| (2 w + 1)` joins
  (`leastWitness_pos`, `joins_eq`, `matching_le`, `exists_matching`).

Under a cover that puts each rest start's holders in one chain, every
rest start is full. The separated pairs are `w^3 (2 w + 1)`, and the
largest matching `w^2 (2 w + 1)` (`fullStarts_rest`,
`card_sepPairs_rest`, `max_matching_rest`). The probe's cover by rest
start is a chain cover among them (`restCh`, `restCh_comparable`,
`restCh_r0`, `restCh_r5`, `card_sepPairs_restCh`, `max_matching_restCh`).

Under the checker's greedy cover (`greedyCh`, `greedy_r0`), the rest
starts `i % w = 0` have their holders in one chain. Every other rest
start's last holder joins the previous rest start's last holder's chain
alone (`lexLt_asymm`, `lexLt_irrefl`, `greedy_zero`, `greedy_split`,
`pos_pred`, `pos_mid_lt`). So the greedy cover sees `w^2 (2 w + 1)`
(`fullStarts_greedy`, `card_starts_zero`, `card_sepPairs_greedy`).

Against `W N`:

- `w^3 (2 w + 1)` is `w (2 w + 1) / (9 w^2 + 7 w + 1)`. It rises, stays
  below `2/9`, and tends to it. `2/9` bounds every cover's separated
  pairs.
- The holders `w^2 (2 w + 1)` are `(2 w + 1) / (9 w^2 + 7 w + 1)`, which
  falls.
- The values are `0.196` and `0.215` at `w = 2` and `8`, and `0.098`,
  `0.068`, `0.052` and `0.027` at `w = 2`, `3`, `4` and `8`.

These facts are `restRatio`, `holderRatio`, `cube_ratio`, `square_ratio`,
`ratio_rest`, `ratio_greedy`, `ratio_lt`, `restRatio_lt_succ`,
`restRatio_lt`, `tendsto_restRatio`, `holderRatio_succ_lt`,
`restRatio_two`, `restRatio_eight`, `holderRatio_two`,
`holderRatio_three`, `holderRatio_four` and `holderRatio_eight`.

### `GroupReach.lean`

Complete thin reachability:

- Suppose every meeting value of `Z` reaches every rest start of `X`
  thin, through `W3` chains of R3 and `W4` of R4. Lemma A on the thin
  reachability's `W3 W4` chains gives
  `|Z| |X| <= W3 W4 (|Z| + |X| - 1)` (`complete_reach_le`).
- So with `W` chains each, at most `W^2 + W + 1` meeting values reach
  `W^3` rest starts, for `W >= 2` (`complete_reach_cube`).
- The group construction attains `W^2` of them. Meeting value `j W + i`
  is joined to its group's `W^3` values `j W^3 + x`, and each of those to
  rest start `x` alone. R3 and R4 are exactly `W` wide, under one chain
  per `i` and one per group. Every `x4` is thin in its chain, and every
  meeting value reaches every rest start (`gR3`, `gR4`, `gC3`, `gD`,
  `gR3_subset`, `gC3_chain`, `gR4_subset`, `gD_chain`, `width_gR3`,
  `width_gR4`, `group_reach`).

### `PerHolder.lean`

No bound per holder on the case (c) pairs:

- Holder `0` of rest start `0` steps along a run of R1 to two-step values
  `t (2 W + 1)`, `t < q`. Each is the only way in for meeting value `t`.
  `2 W` private holders of the same rest start reach `t` through
  two-step values of their own (`H`, `priv`, `r0` to `r5`, `rel`,
  `mem_r0` to `mem_r5`, `priv_inj`, `priv_lt`, `H_two`, `holder_cases`).
- Every relation is one chain, except R1, which is two (`isChain_r0`,
  `isChain_r2` to `isChain_r5`, `coveredBy_r1`, `maxWidth_le`).
- Take any cover that puts each holder's first tuples together, and the
  rest start's tuples together, as the greedy cover does (`fat_r0`,
  `outRun_r4`, `mem_holders_iff`, `greedyCh`, `greedyCh_r0`,
  `greedyCh_r5`). Then each pair `(t, 0)` is in case (c) through its
  `2 W + 1` users, for `W >= 2` (`mem_witness_zero`, `mem_witness_priv`,
  `users_eq`, `caseC_iff`).
- The separated pairs are holder `0` with each meeting value, and each
  private holder with its own (`mem_sepPairs_iff`, `sepPairs_eq`).

So holder `0` is in `q` of them, beyond any bound. They total
`(2 W + 1) q` against `N = 10 W q + 3 q + 4` (`card_pairs_zero`,
`card_pairs_zero_greedy`, `no_bound_per_holder`, `card_sepPairs`,
`card_sepPairs_greedy`, `card_r0` to `card_r5`, `card_rel`).

### `PooledForward.lean`

Pooled copies of R9's forward block:

- Copy `i` of a value is placed copy-major, or interleaved in blocks of
  `s` with the copy minor. Both orders compare as the triples they encode
  (`placeC`, `place`, `major`, `inter`, `radix_le_iff`, `placeC_le_iff`,
  `place_le_iff`, `place0_le_iff`).
- `R0` joins `c (w + 1)` to the `2 (w - 1)` first steps from `c` (`r0`,
  `mem_r0`, `r0_lt`, `scale_le_iff`, `scale_lt_iff`). It has one chain
  per gap or pair of gaps, with the gap falling along an antichain. So it
  is `w - 1` wide copy-major, and `2 (w - 1)` interleaved from two copies
  on (`chainC0`, `chainI0`, `width_major_r0`, `width_inter_r0`).
- `R1` joins first step `k` to block `k % band` of `w (2^w - w - 1)`
  two-step values (`band`, `kc`, `part`, `y1c`, `G`, `r1`, `mem_r1`,
  `consts`). It has one chain per run of the band, against one first step
  per run in descending blocks. So it is `⌈(w + 3) / 2⌉` wide
  copy-major, and `s` times that interleaved, `s <= part`
  (`comparable_r1`, `anti_mem`, `chainC1`, `chainI1`, `width_major_r1`,
  `width_inter_r1`).
- For the probe's `w^2` copies in blocks of `w` (`probe_s`,
  `pooled_widths`), the file gives its table at `w = 3, 4, 5`
  (`poolwidth_table`).

### `HeadKey.lean`

Keying the wedge phase's state groups below the forward head is not a
value:

- A group stands for the paths from the head's first steps through R1
  (`headPaths`). Their second values are its two-step level (`twoLevel`).
- With a path from every first step, the paths give back the first steps
  (`fst_headPaths`). So heads with different first steps have different
  path sets, even at one two-step level (`headPaths_ne`).
- So no key that reads only R1 and the two-step level gives every head
  its paths (`no_key_below_head`).

### `R16Heavy.lean`

R16's heavy pairs are not `O(w N)`:

- Under the shift lattice's design cover (`chN`), its largest width is at
  most `w + 1` (`width_rel_le`, `maxWidth_le`).
- A holder with a full block is held by each of its `w` rest starts.
  Holder `i` reaches meeting value `β s + u` through a hub when
  `i ≤ β < i + w^3`. And `β s + u` reaches rest start
  `(β + c w) / w + e w` thin (`chN0`, `chN4`, `chN5`, `mem_holders_of`,
  `witness_ne`, `reach_of`).
- For `w^3 ≤ β < n` and `w ≤ t < w^2`, the `w^2` holders of rest start
  `β / w + t` all use the pair (`mem_users_of`, `users_card`). So each
  such meeting value is in heavy pairs with `w (w^2 - 1)` holders
  (`heavy_ge`).
- At `w = 8 C + 10`, `n = 2 w^3` and `s = w^2`, the heavy pairs exceed
  `C (w + 1) N` (`heavy_not_linear`).

### `TightHeavy.lean`

The tight family's heavy pairs are not `O(w N)`:

- Under its stated cover (`chT`, `off_pos`), its largest width is at most
  `w + 1` (`maxWidth_le`).
- Rest start `0` holds every alpha (`chT5_core`, `chT5_priv`,
  `chT0_core`, `mem_holders_alpha`).
- Every alpha reaches every block value through its block's forward hub
  (`witness_ne`).
- Every block value reaches rest start `0` thin, through its block's
  first backward hub (`reach_zid`).
- So every pair of an alpha and a block value is heavy, `2 w^8` of them
  (`heavy_ge`). At `w = 8 C + 8` they exceed `C (w + 1) N`
  (`heavy_not_linear`).

### `R8Heavy.lean`

R8's heavy pairs are not `O(w N)`:

- Under its stated cover (`chS`, `chS0`, `chS4`, `chS5`), its largest
  width is at most `2 k + 1` (`maxWidth_le`).
- Alpha `a` is held by its closer of each pair. Every alpha reaches every
  meeting value through its hub. Every meeting value reaches every closer
  thin (`mem_holders_closer`, `witness_ne`, `reach_closer`).
- With `M = 2^k`, the `2^(k-1)` alphas sharing a bit use each pair. That
  is more than `2 (2 k + 1)` from `k = 20` (`users_ge`, `pow_ge`). So
  every pair of an alpha and a meeting value is heavy (`heavy_ge`).
- At `k = 3 C + 20` and `r = 2^k`, they exceed `C (2 k + 1) N`
  (`heavy_not_linear`).

### `BandCaseC.lean`

The band family's case (c) pairs are not `O(w N)`:

- Meeting value `j` joins the `K` two-step values from
  `floor (j (K - W) / (W - 1))`.
- A class is a window of `P K` and a color (`cls`). Each rest start holds
  one holder per class (`hold`).
- A class's holders from a group of `σ` share its first step, fat with a
  dead end before or after it (`step`, `dead`).
- Within the design's constraints (`Valid`), at most `W` chains cover
  every relation (`maxWidth_le`). For `R2`, the proof uses the antichain
  ending at each tuple (`coveredBy_r2`).
- Every pair of a meeting value and a rest start is in case (c), with `K`
  users through distinct two-step values (`caseC`). So the case (c) pairs
  are exactly `m n K` (`card_sepPairs`), against
  `N = 3 m C + G L + n K + n B + m` (`card_N`).
- They are at most `W sqrt (K / 2) N` (`sqrt_upper`). At the doc's
  scaling they are at least `sqrt(W) W N / 4` (`sqrt_lower`). They exceed
  `C W N` for every `C` (`casec_not_linear`).
- The greedy cover makes `R4` one chain, and sees none (`greedy_none`,
  `greedy_heavy_none`).

### `BandMatching.lean`

The band family's triples and matchings:

- Each holder reaches a meeting value through one two-step value
  (`witness_eq`). So the case (c) triples are the pairs, `m n K`
  (`joins_eq`, `card_joins`).
- Their pairs `(y2, x5)` are every two-step value with every rest start,
  `L m` (`win_spec`, `owned_eq`). The largest matching takes each once
  (`max_matching`), and they are at most `σ N` (`Lm_le`).
- For every in-degree `K > 2 W`, the triples are at most `2 W^2 N / σ`
  (`triples_le`). A meeting value's case (c) rest starts are the
  `m ≤ W^2` rest starts (`caseC_iff`, `m_le`).

### `BandConflict.lean`

The order conflict caps the band family's rest starts:

- Take any chain cover of `R0` that leaves every holder fat (`CoverR0`,
  `KeepsFat`). A chain contains at most two holders of one class and
  group: an even place, then an odd (`parity_of_lt`). It climbs in block
  and class (`cell_mono`).
- So a chain contains at most `2 (b / σ) (B + C - 1)` holders
  (`card_chain_le`, Lemma A). The cover needs
  `B C σ / (2 (B + C - 1))` chains (`fat_cover_le`).
- `R5` contains an antichain of `min b C` (`le_width_r5`).
- So with every cover within `W`, `m σ C ≤ 2 W^2 (B + C - 1)`
  (`rest_starts_cap`). The design's cover is among them
  (`design_cover`).

### `CloneCaseC.lean`

The clone family. There are `D` bases of `E` clones on the band of
`BandCaseC.lean` (`band`). Each base is one holder per class (`hold`),
held by every clone. One first step per class is shared by every base,
with a dead end after it.

- Under the design's cover (`R0` by base, `R5` by clone), at most `W`
  chains cover every relation (`maxWidth_le`). `R5` is exactly `E` wide
  (`width_r5`).
- Every pair of a meeting value and a rest start is in case (c)
  (`caseC`).
- The triples number `m n K` (`card_joins`), and the separated pairs
  `D n K` (`card_sepPairs`). This is against
  `N = 2 D C + L + n K + n X + m + m C` (`card_N`).

### `CloneMatching.lean`

The clone family's largest matching:

- The triples' pairs `(y2, x5)` are all `L m` (`owned_eq`). So a matching
  has at most `L m` joins (`matching_le`).
- With `K = 2 W + 1`, an interior two-step value lies in the windows
  `win y - c` for every `c < E` (`window_back`). This gives a matching of
  `m |interior|` joins (`exists_matching`), with
  `|interior| ≥ L - 2 E - K` (`card_interior`).
- So the largest matching lies between `m (L - 2 E - K)` and `L m`
  (`maxMatching`, `maxMatching_bounds`).

### `CloneLimits.lean`

The doc's clone family as `n` grows. The family is `docClone`: `W` bases
of `W` clones, with `K = 2 W + 1`.

- `N` is within a constant of `λ n`, where `λ = (W + 3) a + 3 W + 1` and
  `a = (W + 1) / (W - 1)` (`st_real`, `N_near`).
- The largest matching is within a constant of `W^2 a n` (`M_near`,
  `tendsto_div_of_near`).
- The triples tend to `(2 W + 1) (W - 1) / (4 W^2 + 2 W + 2)` of `W^2 N`
  (`tendsto_triples`).
- The largest matching tends to `W (W + 1) / (4 W^2 + 2 W + 2)` of `W N`
  (`tendsto_matching`).
- These are `27/74` and `10/37` at `W = 4` (`limit_values`).

### `ShiftWedges.lean`

R16: every wedge on a hexagon is low.

- The shift lattice's only high wedges are its holders' padding runs
  (`highAt_holds`). Their private first steps have no out-tuple
  (`pad_dead`).
- So every wedge whose out-tuple leads on has local degree below every
  threshold from `max (s + 3) (2 w + 1) 4` (`wedge_low`).
- So every wedge on a hexagon is low (`hexagon_wedges_low`). That
  includes the checker's `4 W`, whenever `s ≤ 4 w + 1`
  (`hexagon_wedges_low_4W`).

### `StaircaseFamily.lean`

The staircase funnel as six relations (`rel`, `r0` to `r5`), with R2
being `StaircaseFunnel.lean`'s `r2Value`:

- Its largest width is at least `⌈s / 2⌉` (`le_maxWidth`), in every
  rotation (`le_maxWidth_rot`).
- With `1 ≤ b`, `2 b ≤ s` and `4 ≤ s`, every value's degree stays below
  `2 s` (`deg_lt`). So under any chain cover, no wedge reaches `4 W`
  (`no_high_wedge`).
- Under any cover, in each of the six rotations (`rot`), a pair has at
  most `s` users (`users_rot0`, `users_rot1`, `users_rot2`,
  `users_rot345`, `users_card_le`). So there are no heavy pairs
  (`no_heavy_pairs`).
- The doc's `s = 3 w`, `b = w` meets these conditions from `w = 2`
  (`doc_conditions`).

### `StackConstraints.lean`

R18's two constraints on stacking R9 on R16's staggered variant:

- Where every key is shared by `k` holders, the keys number at most a
  `k`-th of the incidences (`keys_mul_le`). The staggered variant shares
  each rest start among exactly `w^2` holders (`staggered_holders`).
- Each of R9's meeting values meets half of a segment's `2^k` chain
  sets, at least `2^(k-1)` two-step values (`cluster_meeting_ge`).
- R16's mechanism gives a holder at most `w^4 s` backward meeting edges
  (`holder_meet_le`). That is at most `2 w s` per unit of degree, once
  holders are padded to `w^3 / 2` (`holder_meet_le_deg`).
- A value whose wedges stay below `T` has out-degree below `T` per chain
  (`outdeg_lt_of_low`). So a hub of out-degree at least `T` per chain has
  a high wedge (`high_wedge_of_outdeg`).
- With `w` chains at `T = 4 w`, a hub padded to out-degree `w^3 / 2` has
  one from `w = 8` on (`past_eight`, `hub_high_past_eight`). Below `8`,
  that out-degree stays under `4 w^2` (`below_eight`).

### `FunnelFamily.lean`

Proposition J's funnel, with `M` alphas, blocks of `L` and `P` private
hexagons per alpha (`Shape`). It is `Tight.lean`'s six relations with
`w + 1` chains each (`graph`). It has
`N = 6 M P + (w + 1)^2 M + w^2 (w + 1) L + w^3` tuples (`card_N`). Its
degree orders take every alpha first, once `P` lifts the alphas above
every other value (`Valid`, `alpha_before`).

### `FunnelSize.lean`

The funnel's fat-thin size:

- In every fat-thin order the size is exactly
  `M (w^2 L (w + 7) + 16 P + 2 w^3 + 2 w^2 + 4 w + 3)` (`funnel_size`).
- So `(w + 1)` times it is at most `((w + 7) M + 6 (w + 1)) N`
  (`ratio_le_M`). Once `M = L`, six times it is at most
  `(w^3 + 7 w^2 + 34) N` (`ratio_le_cube`).
- The funnel is made of bicliques (`bicliques`). Where no wedge reaches
  `T`, Lemma S (`lemmaS_low`) bounds `M + w` and `L + w` below
  `T (W + 1)` under any cover by `W` chains (`bicliques_low`).
- So the size is then `O(w^2) N`. `(w + 1)` times it is at most
  `((w + 7) T (W + 1) + 6 (w + 1)) N` (`ratio_le_of_low`). At `T = 4 W`
  and `W = w + 1`, it is at most `(4 (w + 7) (w + 2) + 6) N`
  (`ratio_quadratic_of_low`).
- `Tight.lean`'s parameters form a valid shape (`valid_tight`). So does
  `P = (M + L + w^3) / 2 + 2`, for every `w, M, L ≥ 1` (`valid_lift`).

### `LemmaTAttained.lean`

Lemma T's bound is attained up to a constant:

- On R9's family (`ClusterRows.lean`, `W = 2 k + 1` chains), all
  `(2 k)^2` holders reach all `2 k 2^k` two-step values through first
  steps fat at the holder (`cluster_frontier`). They do so over
  `(2 k)^2 + 2 k - 1` first steps (`cluster_Y1`, `cluster_cards`). So
  `|P| |Q| / (2 W^2 (|Y1| + |Q|))` tends to `1 / 2` (`tendsto_cluster`).
- The held family's `R0` and `R1` (`held0`, `held1`) have width `w` on
  zig-zag and lap chains (`held_chain0`, `held_chain1`). All its
  `2 w (w - 2)` values reach all `w (2^w - w - 1)` two-step values
  (`held_frontier`), over `2 w (w - 2) + 2 (w - 1) - 1` first steps
  (`held_Y1`, `held_cards`). The ratio tends to `1` (`tendsto_held`).
- Lemma T's bound is true on both (`cluster_lemmaT`, `held_lemmaT`).

### `WalkerProducts.lean`

A wedge's products, and R11's walker wedges:

- A wedge's products are at most `w` times its backward third steps
  (`card_products_le`, `O1Popular.lean`).
- On R11's fanned walkers, a walker wedge's backward second level is the
  `w` block hubs `x4` (`wb2_walker_sub`). Its backward meeting states are
  those blocks' meeting values (`wb3_walker_sub`), each one step from its
  hub (`x4_of_mem`, `bpreds_walker_le`).
- So there are at most `w k` backward third steps (`backThird_walker_le`),
  and at most `w^2 L` products per walker, where `L` is its local degree
  (`products_walker_le`).

### `FanExact.lean`

R11 exactly. The fanned walker family has `k` walkers, `r_u = p z` values
`y2` per `y1` and chain, and meeting values taking `r_z = z` consecutive
`y2` (`rel`, `graph`, `card_N`).

- Once `z ≥ w^2`, only walker wedges precede a walker wedge in any order
  non-increasing in local degree (`localDeg_walker`, `localDeg_le`).
- Each walker wedge's halves are known exactly (`wf2_eq`, `wf3_eq`,
  `wb2_eq`, `wb3_eq`, `needF_eq`, `needB_eq`, `fpreds_eq`, `bpreds_eq`).
  So each pays exactly `w^2 r_u + w^2 r_u / z` third steps
  (`third_walker_eq`), and all of them `k w^3 r_u (1 + 1 / z)`
  (`third_in_order_eq`).
- With `r_u = k = m w^2` and `z = w^2`, that is `(w^3 + w) k^2` against
  `N = 2 k^2 + k (w^3 + w^2 + 3 w + 1)` (`doc_third`, `doc_N`).
- Its ratio to `w^2 N` tends to `(w + 1 / w) / 2` (`tendsto_doc`). At
  `k = w^3` it lies between `w / 3 - 1 / 9` and `w / 3`
  (`near_third_at_cube`).

### `MergedExact.lean`

R12 exactly. The merged walker family has `k` walkers and `u = r_u`
values `y2` per `y1` and chain (`rel`, `graph`), with
`N = 2 w k + 2 w^2 u + w u + k^2 + k u + k` (`card_N`).

- Once `w ≤ k + u`, only walker wedges precede a walker wedge in any
  order non-increasing in local degree (`localDeg_walker`,
  `localDeg_le`).
- Each walker wedge meets exactly the `w u` meeting values (`walk_meet`,
  `meetVals_sub`, `meetVals_walker_eq`). That is `k w^2 u` meeting values
  over all (`meet_in_order_eq`).
- With `k = u = n`, `N = 2 n^2 + n (2 w^2 + 3 w + 1)` (`doc_N`), and the
  sum over `w N` tends to `w / 2` (`tendsto_doc`).

### `MergedThird.lean`

R12's products and third steps:

- A walker wedge's forward meeting states lie in its out-chain, and its
  backward ones in chain `0` (`wf2_sub`, `wf3_chain`, `wb2_sub`,
  `wb3_chain`). So its products are one per meeting value
  (`card_products_walker`).
- Each meeting state has at most one predecessor either way
  (`fpreds_le_one`, `bpreds_le_one`). So a walker wedge pays at most
  `2 w u` third steps (`third_walker_le`), and the walker wedges at most
  `2 k w^2 u` (`third_in_order_le`).
- That is below `w^2 N` once `k = u = n` (`third_lt_doc`).

### `EnteredExact.lean`

R13's meeting states exactly, on the entered walker family
(`EnteredWalker.lean`, `n = w s`):

- A walker wedge `(i, b)`'s forward second level is its times in their
  windows' chains (`wf2_sub`).
- It needs exactly the forward meeting states `(t - 2 d, d)` of its times
  `t = b s + t'` and chains `d` with `2 d ≤ t` (`wf3_sub`, `needF_eq`,
  `card_FS`).
- With `s ≥ 2 w`, there are `w n` of them when `b ≥ 1` (`card_PT_pos`),
  and `w n - w (w - 1)` when `b = 0` (`card_PT_zero`). That is
  `w (w n - w + 1)` per walker (`needF_walker_sum`).

### `EnteredMeet.lean`

R13's meeting states over the walker wedges. A walker's `w` wedges have
`w (w n - w + 1)` forward meeting states (`sum_PT`). With `w^2 ≤ k` and
`s ≥ 2 w`, in any order non-increasing in local degree, the walker wedges
need exactly `k w (w n - w + 1)` (`needF_in_order`).

### `EnteredValues.lean`

R13's meeting values:

- A walker wedge `(i, b)` meets exactly the values of its forward meeting
  states (`MV`, `meetVals_eq`). That is the interval
  `[b s - 2 (w - 1), b s + n)` (`MV_eq`).
- It has `n + 2 (w - 1)` values when `b ≥ 1`, and `n` when `b = 0`
  (`card_MV_pos`, `card_MV_zero`). That is `w n + 2 (w - 1)^2` per walker
  (`sum_MV`).
- With `w^2 ≤ k` and `s ≥ 2 w`, in any order non-increasing in local
  degree, the walker wedges meet exactly `k (w n + 2 (w - 1)^2)`
  (`meetVals_in_order`).

### `EnteredSize.lean`

R13's size and limits:

- Take `s ≥ 2 (w - 1)`. Then the entered walker family has exactly
  `N = k w + w^2 s + w^3 s - w (w - 1) + (2 w - 1) s + w k + k r`
  tuples (`card_rel2`, `card_N`). Here `r = k + B + 1`. That is the
  probe's `N` less its `2 w` sentinels.
- At `k = 2 w^3` and `n = w^4` that is
  `9 w^6 - w^5 + 6 w^4 + w^3 - w^2 + w` (`blk_doc`, `doc_N`,
  `doc_N_real`). There, as `w` grows, the meeting values over `w^2 N`
  and the meeting states over `w^3 N` tend to `2 / 9`
  (`tendsto_values_doc`, `tendsto_states_doc`). The states over `w`
  times the values tend to `1`, and are never above it
  (`tendsto_states_values_doc`, `states_le_values`).
- Regrown at fixed `w` with `k = 2 m` and `n = w m`, `N / m^2` tends to
  `4 + 2 (2 w - 1) / w` (`tendsto_blk`, `tendsto_card_regrown`). The
  states over `w N` tend to `w^3 / (4 w - 1)`, and the values over
  `w^2 N` to `w / (4 w - 1)` (`tendsto_states_regrown`,
  `tendsto_values_regrown`).

### `ConveyorExact.lean`

R14 exactly:

- Whatever is done, a wedge at a walker meets only the `T r` hub-bound
  values (`zhub`, `card_zhub`, `meetVals_sub`). So with only walkers'
  wedges done, a walker wedge meets exactly those (`meetVals_walker_eq`).
- In any order non-increasing in local degree, the walker wedges meet
  exactly `k w T r` summed (`card_walkers`, `done_at_walkers`,
  `meetVals_in_order`, `meet_in_order_eq`).
- The family's hexagons are one per walker wedge and hub-bound value
  (`hexagons`, `hex`, `hexagons_eq`, `card_hexagons`). There are as many
  as those meeting values (`card_hexagons_eq_meet`).
- With `k = r` growing at fixed `w`, `N / k^2` tends to `2`, and the
  meeting values summed over `w^2 N` tend to `(w + 1) / 4`
  (`tendsto_card_diag`, `tendsto_meet`).
- Once `k > w`, each walker wedge's `T r` meeting values are all met by
  more than `w^2` of the wedges (`popular_in_order`). That is
  `(w + 1) r / (2 (r + k + w + 1))` times `w L` (`popular_ratio`). It is
  more than `C w L` once `w ≥ 4 C + 1` and `r = k > 2 C (w + 1)`
  (`popular_unbounded`).

### `PlainWalker.lean`

Theorem K's bound attained, on Theorem K's walker family. The family is
`walker_instance(w)`, with four blocks and its chain cover stated
directly. `N = 12 w^4 + 36 w^3 + 4 w^2 + 4 w + 4` (`card_N`).

- Every walker wedge has local degree `L + 1`, and every other wedge at
  most `L` (`localDeg_walker`, `localDeg_le`).
- So in any order non-increasing in local degree, each walker wedge walks
  exactly the `w Q` two-step states of its `y1` (`twoStep`,
  `card_twoStep`, `wf2_walker`). That is `4 w^4 Q` summed
  (`twoStep_in_order`), which over `w^2 N` tends to `1 / 3`
  (`tendsto_twoStep`).
- Only one of them is useful (`usefulF_walker`, `usefulF_in_order`).
- The hexagons are one per walker and out-chain, through its `y1`'s
  first two-step state (`hexagons`, `hex`, `hexagons_eq`,
  `card_hexagons`).

### `ConveyorOrder.lean`

R14's order and the minimum cover:

- The anti-diagonal blocks give `w` pairwise incomparable tuples of R14's
  relation 3 (`anti`, `anti_mem`, `anti_incomparable`). So every chain
  cover of it has at least `w` chains (`cover_ge`).
- Its cover by the chains `p` is a minimum one. It gives hub `j` a run of
  exactly `r` in each chain `p < w - j`, and nothing in the others
  (`inRun_hub`, `card_inRun_hub`, `card_inRun_hub_zero`).
- If instead each hub's in-tuples come from consecutive meeting values,
  the relation is a single chain (`consec`, `consec_chain`). Then hub 0's
  `w r` in-tuples are in one in-run (`card_consec_hub0`). Walkers whose
  out-degree is at least that run's length, `P ≥ w r`, meet at most
  `w^2 k P` summed (`sum_back`).

### `SubsetSizes.lean`

The subset family's counts:

- The subsets of `w` closers contain `w 2^(w-1)` closers (`sum_card`),
  and `w 2^(w-1) - 2^w + 1` R entries beyond the first
  (`sum_card_sub_one`).
- `w^3` alphas fit on distinct subsets of size `⌈w/2⌉` from `w = 14` on
  (`two_pow_le_choose_half`, `cube_mul_le_two_pow`,
  `cube_le_choose_half`). They do not fit at `w = 12` or `13`
  (`choose_half_lt_twelve`, `choose_half_lt_thirteen`).

### `ClusterLaps.lean`

R9's `R1` in laps, and R8's count against `R3`:

- R9's `R1` is the lap relation (`rel1_eq`), with `2 k + 1` laps
  (`laps_P0`). So `2 k + 1` chains cover it (`width_rel1_le`), and from
  `k = 3` no fewer do (`width_rel1`).
- More holders add a lap per `2 k` (`laps_add`), and the width follows
  the laps (`width_holders`).
- R8's `R3` has `(2 k)^3 r` tuples, all in `N` (`card_rel3`,
  `card_rel3_le_N`).
- Its count `(2 k)^2 r (k - 1)` per alpha is at most `M / 2` times them
  (`count_le_half`). It passes `C W^2 N` only with `M > 2 C W^2`
  (`count_needs_M`, `count_needs_M_R8`).

### `TwoDimensions.lean`

Two dimensions:

- Two joins with identities and the interchange law coincide, with their
  identities, and commute (`joins_eq`, `ids_eq`, `join_comm`, Mathlib's
  Eckmann-Hilton). So a monoid whose join does not commute admits no
  second direction (`no_second_direction`).
- A commutative monoid's join interchanges with itself
  (`comm_two_directions`).
- Commutative readings of two tracks that share nothing extend to their
  product by multiplying (`extend_comm`, `extend_comm_apply`).

### `TrackConsistency.lean`

Global consistency:

- Tracks over `{a, b}`, `{b, c}`, `{c, a}` with the words `ab`, `bc`,
  `ca` agree on every pair (`proj`, `pairwise_ok`). But no word projects
  onto all three (`no_global`).
- With any number of further empty tracks, every pair still agrees
  (`pairwise_more`), and no word projects onto all (`no_global_more`).

### `ConsistentCuts.lean`

Consistent cuts:

- A consistent cut is one cut per track, with every letter of two tracks
  on the same side in each (`pos`, `len`, `Consistent`).
- The cut below both of two consistent cuts is consistent, and so is the
  cut below either (`Consistent.inf`, `Consistent.sup`). So the
  consistent cuts are a sublattice of `ι → ℕ` (`cuts`, `mem_cuts`).
- They are a distributive lattice (`cuts_distrib`) embedded in `ℕ^k`,
  from the empty to the full cut (`consistent_bot`, `pos_lt_len`,
  `consistent_top`).

### `Containment.lean`

Containment:

- For a surjective homomorphism, the congruences above its kernel
  correspond to the target's congruences (`conCongr`, `containment`,
  Mathlib's correspondence theorem). A reading of the target, with all
  its rungs, is a reading of the source in that filter (`ker_le_lift`,
  `lift_comp`).
- Track `i`'s projection onto its free monoid is onto (`proj`,
  `proj_surjective`).
- The combined base is the words up to equal projections (`projAll`,
  `base`). It embeds in the product of the tracks' free monoids
  (`toProduct_injective`).
- Each track's lattice is the filter above its projection's kernel
  (`bproj`, `bproj_surjective`, `track_containment`).

### `SharedReadings.lean`

Shared readings:

- Words over two tracks that agree on their shared letters come from one
  word over both (`merge`).
- A track's projection keeps its letters (`filterHom`,
  `filterHom_toList`, `ker_rel_iff`). So the join of two tracks' kernels
  is the shared letters' kernel (`sup_ker`).
- A congruence lies above both kernels exactly when it lies above that
  one (`both_filters_iff`).
- A reading lies there exactly when it factors through the shared
  projection (`factors_iff`).

### `ProjectionLemma.lean`

The projection lemma: the combined base is the trace monoid.

- Swap two adjacent letters when no track contains both. Every projection
  stays the same (`Indep`, `Swap`, `swap_proj`). So trace-equivalent
  words have equal projections (`proj_of_equiv`).
- Conversely, over the tracks' letters, words with equal projections are
  trace-equivalent (`first_split`, `indep_before`, `move_front`,
  `equiv_cons`, `equiv_of_proj`).
- So the two notions coincide (`equiv_iff_proj`).

### `CoupledTracks.lean`

Coupled tracks. In the semidirect product, a letter of the acting track
moved past one of the acted-on track acts on it (`inr_mul_inl`). A
reading of the acted-on track lifts to the coupled base, reading nothing
of the acting track, exactly when it respects the action (`lifts_iff`,
Mathlib's `SemidirectProduct.lift`).

### `TilingInvariance.lean`

Tiling invariance, in any base monoid:

- A span tiled by pieces reads as the join of the pieces' values
  (`value_tiling`).
- Two tilings of one span give the same value (`tilings_agree`).
- Splitting a tiling anywhere joins the two parts' values
  (`value_tiling_bracket`).

### `ReadsTrace.lean`

Commuting letter values make a trace reading. Take a reading of words
whose values commute on any two letters that no track contains both of.
It is constant on trace classes (`reads_trace`). So, over the tracks'
letters, it is constant on words with equal projections onto every
track: it is a reading of the combined base (`reads_combined_base`).

### `SynchronizedCuts.lean`

The Synchronized Cut law:

- A consistent cut splits the input into two words, together a
  rearrangement of it, whose track projections are the cut's two sides
  (`cut_factor`).
- The track lengths of any factorization form a consistent cut
  (`factor_cut`, via `lt_length_iff_count`, `pos_lt_iff`). So the
  consistent cuts are exactly the factorizations (`consistent_iff`).
- A reading of the combined base obeys the Cut law at every consistent
  cut, whichever words make up the two sides (`cut_law`).

### `EdgeExtension.lean`

A joint reading extended by the open interval at each edge:

- The joint reading joins each interval's content value and each shared
  letter's value (`joint`).
- It obeys the Cut law at the cuts beside shared letters
  (`joint_append_cons`, `joint_append_singleton`), but not inside an
  interval (`joint_fails`). Every function that obeys it at those cuts is
  one (`joint_eq`).
- The values `edge b` and `span l x r` form a monoid (`Ext.monoid`). The
  extension obeys the Cut law at every cut (`ext_append`), with the joint
  reading read off it (`read_ext`). With the face's shared letters on
  every track, it obeys it at every consistent cut (`ext_comm`,
  `ext_cut_law`, `ext_consistent`).
- Its edges are the open intervals' contents (`ext_edge`, `ext_left`,
  `ext_right`). Through each track's own reading, they are the single
  tracks' readings (`trackContent_prod`, `trackContent_comm`).
- A joint reading needs only the readings its interval value depends on
  (`joint_map`).

### `TrackPyramid.lean`

The k-track Pyramid:

- The spine is aligned cuts, each piece ending at a shared letter
  (`Spine`, `segs`, `segs_append`, `segs_ends`). On it the joint reading
  is `1` on an empty span and obeys the Cut law (`spine_one`,
  `spine_cut`). So a span between aligned cuts is at most `2 ⌈log2 n⌉`
  stored values (`spine_route`).
- A span inside intervals adds the open interval at each edge
  (`ext_shared_aligned`, `span_ext`). That is the single tracks' readings
  of their parts of the partial intervals (`span_cost`).

### `CutTypes.lean`

Cut types and the Cut law on faces:

- A track is cut just after a shared letter or just before one (`After`,
  `Before`).
- A cut is aligned on `S` when one of its two types contains `S`
  (`Aligned`, `aligned_iff`), and then on every subset (`Aligned.mono`).
- Every joint reading over `S` obeys the Cut law at every cut aligned on
  `S` (`cut_law_aligned`, via `content_one`, `after_last`, `before_first`,
  `after_free`, `before_free`).
- At every other cut, the count of pairs of letters of two of its tracks
  in one interval fails (`not_aligned_fails`, via `right_content`,
  `left_content`). This is because, with cancellation, the Cut law is
  true exactly when the interval value adds over the two open intervals
  that meet (`read_mul_iff`).

### `ClockCube.lean`

With only a clock shared, the kernels form an exact Boolean cube:

- The vertex of a set of tracks is the kernel of the projection onto the
  clock and its tracks (`vertexHom`, `K`, `K_rel`). For a nonempty set it
  is just its tracks' kernel (`K_of_nonempty`).
- Meet is union (`K_union`).
- Join is intersection (`K_inter`, via `filter_sub` and
  `SharedReadings.merge`). The proof merges one word's letters of `S`'s
  tracks with the other's rest. The empty set's vertex is the clock's
  kernel.
- With a letter of its own on every track, the vertices are distinct, and
  ordered against inclusion (`K_anti`, `K_le_iff`, `K_injective`).
- Each vertex has its subsystem's base and whole lattice (`vertex_base`,
  `vertex_lattice`). The face below it lies in that lattice (`face_le`).
- A new track doubles the vertices, and every old vertex remains
  (`card_double`, `new_track`).

### `JointReadings.lean`

Joint readings finer than the pair of the tracks' readings. Take two
tracks sharing a clock. Count the pairs of letters of the two tracks in
one interval, extended by the open interval at each edge (`J`).

- This count is a reading of the combined base (`J_append`, `J_trace`).
- It factors through neither track (`J_not_track0`, `J_not_track1`).
- It tells apart two inputs that each track reads alike (`J_finer`).

### `AutomatonRuns.lean`

Joint readings are automata, one run per joint tuple:

- A state records the placed relations, and the relations whose current
  cell has seen their letter (`step`, `runs`).
- A joint tuple gives every channel an interval, with an event of each
  relation's letter in its cell (`ival`, `Wit`, `Joint`).
- The accepting runs from a state count the joint tuples still open from
  it (`Open`, `runs_eq`, via `wit_cons`, `wit_tick_shift`,
  `wit_tick_off`, `wit_tick_pos`, `wit_letter`, `open_finite`).
- So from the empty state they are as many as the joint tuples
  (`one_run_per_tuple`).

### `AutomatonStates.lean`

The automaton's states:

- The runs' end states (`reach`, `reach_append`) give the accepting count
  (`runs_eq_count`).
- Every run has the same record of cells that have seen their letter
  (`flagsFrom`, `reach_flags`). So there are at most `2^k` states after
  any input (`card_states_le`).
- For every pattern, the input with each relation's letter once reaches
  all `2^k` (`reach_letters`, `states_attained`).
- The sweep steps the distinct states (`states_snoc`), at most `2^k` per
  event. That is linear work for every pattern (`work`, `work_le`).

### `AutomatonMatrices.lean`

Transfer matrices:

- A symbol's matrix counts its steps (`M`). A span's matrix is the
  product (`T`). So the Cut law is matrix multiplication (`T_append`).
- Counts are the matrix's row against the accepting states (`runs_eq_T`,
  via `sum_count_mul`).
- Existence is read off the supports, which compose (`T_append_ne_zero`,
  `runs_ne_zero_iff`).
- The Pyramid stores the dyadic spans' matrices. Every span is the
  product of at most `2 ⌈log2 n⌉` of them (`slice_append`,
  `pyramid_matrices`).
- Symbols that no track has together step independently (`tracks`,
  `step_letter_letter`, `step_letter_tick`, `step_tick_tick`,
  `step_comm`). So their matrices commute (`M_comm`). The automaton is a
  reading of the trace monoid (`T_trace`) that splits at every consistent
  cut (`T_cut`).

### `AutomatonFactor.lean`

The factorized joint value:

- Runs are the states they pass (`paths`, `length_of_mem_paths`,
  `reach_eq_ends`, `runs_eq_paths`, `paths_nodup`).
- A run's witness is its placement positions (`wit`, `wit_lt`,
  `wit_append`). The witness determines the run (`step_det`, `wit_inj`).
- The value is the accepting runs' witnesses (`fam`). It has one per
  joint tuple (`card_fam`, `card_fam_joint`), and is built by unions and
  products of event atoms (`fam_cons`).
- At a cut it is the union, over the states there, of the left partial
  matches times the right completions (`paths_append`, `left`,
  `fam_cut`). The parts are disjoint (`fam_cut_disjoint`).

### `TrackCycles.lean`

Pairwise agreement and global synchronization. The file defines words
over tracks (`Over`), pairwise agreement on shared letters (`Agree`), a
combined input (`Global`), and the track cycle (`TrackCycle`).

- A track cycle gives agreeing words with no synchronization
  (`no_global_of_cycle`, via `idxOf_filter_lt_iff`, `idxOf_lt_of_filter`,
  `filter_eq_single`, `filter_eq_pair`).
- With no track cycle, the first-occurrence order (`Prec`,
  `mem_of_agree`, `idx_agree`, `prec_on`, `prec_asymm`, `prec_total`,
  `prec_trans_on`) has no cycle. This is because a shortest cycle
  (`CycF`, `cycF_segment`, `cycF_skip`, `cycF_of_transGen`) is a track
  cycle (`trackCycle_of_transGen`).
- So some letter heads every track that contains it (`ready_exists`), and
  the words synchronize (`global_of_no_cycle`).

So agreement synchronizes exactly when there is no track cycle
(`agree_global_iff`).

### `GYOCycles.lean`

GYO acyclicity and track cycles:

- The file defines a hypergraph's track cycle (`HCyc`, `hcyc_iff`).
- GYO steps (`GYOStep`, `Acyclic`) preserve every track cycle, since a
  cycle's letter lies in two edges (`two_edges`, `hcyc_step`). So an
  acyclic hypergraph has none, and its agreeing tracks synchronize
  (`acyclic_no_cycle`, `acyclic_global`).
- The four three-letter edges on four letters are cyclic, yet have no
  track cycle (`K4`, `k4_not_acyclic`, `k4_no_cycle`, `k4_global`).
- A letter shared by a triangle's three tracks does not remove its track
  cycle (`Tri`, `tri_cycle`, `tri_not_acyclic`, `tri_no_global`).

### `SubsetFamily.lean`

R8 exactly. In the subset family, closer `j` feeds alpha `v < m` when
`F v j`. The backward side `K` is any (`Back`): each meeting value joins
one backward hub per chain, monotone in the value (`bk_lt`, `bk_mono`),
and every closer is reached. Sentinel alphas take one closer each, as
pairwise incomparable tuples (`sentinels_incomparable`). The cover is one
chain per closer plus a padding chain (`ch_chain`).

- Private hexagons lift every alpha above every other value in degree
  when `K` is narrow (`deg_alpha`, `deg_le`, `deg_lt`, `Narrow`). So in
  any order non-increasing in degree, only alphas precede an alpha
  (`before_alpha`, `mem_live_alpha`).
- An alpha's degree is at most `3 w + 1 + 2 P`, while a closer takes
  every hub feeding it (`outdeg_alpha_le`, `indeg_alpha_le`,
  `deg_alpha_le`, `indeg_closer_ge`).
- At its turn, alpha `a < m` has exactly its closers as rest starts
  (`restStarts_alpha`, `fatIn_priv`). Each reaches every meeting value
  (`rIn_nonempty`, `mem_fwdMeet_alpha`, `rset_alpha`, `mem_ukeys_alpha`).
  A nonempty node forces a meeting value (`meeting_of_rset`).
- Every other value's in-tuples share a chain, so it has at most one rest
  start (`ch_snd`, `in_chain`, `restStarts_le`).
- So the count is `w^2 run` times the sum, over distinct closer sets, of
  their sizes less one (`extra_eq`, `sum_S`).

With bitmask closers:

- With `m ≥ 2^w - 1`, bitmask closers give every nonempty subset
  (`feeds_nonempty`, `sub_feeds_inj`, `image_sub_feeds`). The count is
  `|Z| (w 2^(w-1) - 2^w + 1)` over any narrow `K` (`sum_feeds`,
  `feeds_extra_eq`). This includes the subset family's `K`, in which
  every backward hub feeds every closer (`subsetBack`,
  `subsetBack_narrow`, `nBack_subset`, `subset_extra_eq`).
- The default `m = w^3` meets `m ≥ 2^w - 1` exactly for `w ≤ 9`
  (`pow_le_cube`, `cube_lt_pow`, `subset_default`).
- The counts are 64, 2430, 34816 and 306250 at `w = 2` to `5`
  (`subset_default_values`). That is against `N` = 1080, 9903, 51433 and
  188861 (`card_N`, `subset_default_N`), or 0.0066 to 0.045 `W^2 N`
  (`subset_default_ratios`).

With uniform closer sets:

- `m` alphas on distinct closer sets of one size `k` give
  `|Z| m (k - 1)` (`uniform_extra_eq`).
- `w^3` sets of `⌈w/2⌉` exist from `w = 14` (`exists_half`). They give
  `2 w^8 (⌈w/2⌉ - 1)` (`half_extra_eq`), against
  `N + w^2 = 11 w^6 + 3 w^5 + 9 w^4 + w^3 ⌈w/2⌉ + 13 w^3 + 13 w`
  (`half_card_N`).
- The count over `w W^2 N` tends to `1/11` (`tendsto_half_count`,
  `tendsto_half_N`, `tendsto_half_ratio`).

### `CrossFamily.lean`

The cross family. This is R8's subset family with each backward hub
feeding only its own chain's closer, and chain `c`'s meeting values cut
into runs of `r` shifted by `c r / w` (`crossBack`).

- With runs of `2 w^2`, a meeting value's backward hubs change exactly
  when the next value is a multiple of `2 w` (`hubs`, `hubs_eq_iff`,
  `cross_q_succ`, `hubs_succ_eq_iff`). Each closer takes `w^2 (w + 2)`
  hubs, below the alphas (`card_mod`, `crossBack_nb`,
  `crossBack_narrow`). The start-keyed count is R8's exact count
  (`cross_extra_eq`).
- With runs of `w`, each closer has more in-tuples than any alpha's
  degree (`crossBack_w_nb`, `alpha_lt_closer`). So in an order
  non-increasing in degree that takes each value once, the closers come
  first. No alpha has a rest start left (`restStarts_alpha_eq_empty`),
  and the count is zero (`cross_w_extra_eq`).

### `ClusterFamily.lean`

R9 exactly, on the cluster family as `cluster_instance` builds it. The
family has:

- `g` holders, with bands of `2 (w - 1)` first steps and padding runs;
- first steps joining blocks of the `w (2^w - w - 1)` two-step values;
- each set of two or more chains (`bigSets`, `setAt`, `card_bigSets`,
  `image_setAt`, `sum_card_setAt`, `card_sets_mem`), joining its chains'
  meeting values;
- private rest starts;
- a cover of `w` chains (`ch_mono`, `ch_chain`).

What the file proves:

- Holders lie above every other value in degree (`deg_holder`, `deg_le`,
  `before_holder`).
- Every tuple out of the holders' domain or a rest start is fat there,
  and none out of the fourth domain is. Every tuple into a meeting value
  is fat there (`pad_ge`, `fatOut0`, `fatOut5`, `not_fatOut4`,
  `fatIn3`). So values other than holders produce no B content.
- At its turn a holder has its own `w` rest starts, and reaches every
  two-step value. At each rest start and two-step value it has one pair
  per chain of the set (`restStarts_holder`, `mem_fwdTwo_holder`,
  `rIn_holder`, `bnode_holder`, `Bset_inj`).
- So the opposite-rest value's B entries are exactly
  `g w^2 (w 2^(w-1) - w)` (`bEntries_eq`). That is
  `w^4 (w 2^(w-1) - w)` at the default `w^2` holders (`nY1_default`,
  `bEntries_default`), 729 to 4161536 for `w = 3` to `8`
  (`default_values`).
- `N` comes from the construction (`card_rel0` to `card_rel5`, `r1_eq`,
  `card_N`, `N_of_formula`). It is 693 to 97338 for `w = 3` to `8`, and
  1477288 at `w = 12`. The file gives it up to `w = 28` (`default_N`).
- The counts over `W^2 N` are 0.117 to 0.668 for `w = 3` to `8`, and
  1.35, 2.39, 3.58 and 6.21 at `w = 10`, `12`, `14` and `20`
  (`default_ratios`, `default_values'`).
- The split trie over the chain sets has exactly one internal node per
  set of two or more chains, `2^w - w - 1` (`trie`, `trie_eq`,
  `trie_nodes`). Over the `w^4` pairs, the B nodes cost 0.29 to 18.4 and
  the trie 0.38 to 3.18 `W^2 N`, at `w = 3` to `28` (`cost_values`,
  `cost_ratios`).
- The joint value's G node at a holder's turn contains exactly its set's
  meeting values. So its G nodes cost
  `w (2^w - w - 1) + 2 w (w 2^(w-1) - w)` per holder, about `w^2 2^w`
  (`gJoint`, `gJoint_holder`, `gJoint_cost`).

### `ClusterLimits.lean`

R9's cluster family as the width grows, at the default `w^2` holders:

- `N` has a closed form from `card_N` (`Ncf`, `Ncf_eq_card`, `Ncf_pos`).
- The first steps' blocks tile the two-step values (`sum_min_tile`,
  `sum_mod_period`). So the filter count lies between
  `(nL / band) nQ` and `nL part` (`r1_ge`, `r1_le`), and
  `r1 / (w^2 2^w) → 1/2` (`tendsto_r1`). Also `part / 2^w → 1/2` and
  `pad / 2^w → 1/2` (`tendsto_part`, `tendsto_pad`).
- So `N / (w^2 2^w) → 3/2` (`tendsto_Ncf_div`), and `N` over
  `w^2 (3 2^(w-1) + 2 w^3)` tends to `1` (`tendsto_N`).
- Every ratio reduces to that limit (`tendsto_ratio_of`,
  `tendsto_inv_form`):
  - the B-content count over `w^3 N` tends to `1/3` (`countR`,
    `tendsto_count`);
  - the hash-consed B nodes are `w^4 ((w+1) 2^w - 3w - 1)`, since
    `∑ k C(w,k) = w 2^(w-1)` (`sum_range_mul_choose`,
    `sum_choose_weighted`, `bnodeR_eq`). Over `w^3 N` they tend to `2/3`
    (`tendsto_bnodes`);
  - the split trie is `w^4 (5 2^w - 2w - 5)` for `w ≤ 64` (`trieR_eq`).
    Over `w^2 N` it tends to `10/3` (`tendsto_trie`);
  - the joint value's G nodes are `(w^2 + w) 2^w - 3w^2 - w` per holder
    (`gholder_eq`). Over `w^2 N` they tend to `2/3` (`tendsto_gnodes`).

### `ClusterHexagons.lean`

R9's cluster family's hexagons. They are closed walks through its six
relations, over values below the domains' bounds (`bound`, `hexagons`,
`mem_hexagons`).

- Each runs through one holder `m`. It goes from `m`'s value to the one
  value `m + d` of `m`'s band whose block contains its two-step value
  (`window_unique`). It goes through a tuple of relation 2, and back
  through that chain's `x4` and a rest value `m w + i` of `m`
  (`hex_shape`).
- Holder, rest value and tuple fix the hexagon, and every such triple
  closes one. Relation 2 has `w (w 2^(w-1) - w)` tuples
  (`card_rel2_eq`). So the family has `g w^2 (w 2^(w-1) - w)` hexagons
  for `g` holders (`card_hexagons`). That is exactly the opposite-rest
  value's B entries (`card_hexagons_eq_bEntries`).
- That is `w^4 (w 2^(w-1) - w)` at the default `w^2` holders
  (`card_hexagons_default`), and 509359104 at `w = 12` (`hexagons_12`).
  Over `w^3 N` they tend to `1/3` (`tendsto_hexagons`).

### `HeldFamily.lean`

R9's held family as `held_instance` builds it. This is the cluster family
with its values in `w - 2` super-groups of `2 w`, which share their `w`
rest starts (`rel`, `mem_rel0` to `mem_rel5`).

- `R0` and `R1` are the attained `held0` and `held1`. `R2` to `R4` are
  the cluster family's at `g = w - 2`. `R5` joins each shared rest start
  to every member's holder, with one dead end past each super-group's
  last member (`graph`).
- Holders lie above every other value in degree (`deg_holder`, `deg_le`,
  `before_holder`).
- Every tuple out of a holder's domain or a rest start is fat there, and
  none out of the fourth domain is. Every tuple into a meeting value is
  fat there (`fatOut0`, `fatOut5`, `not_fatOut4`, `fatIn3`).
- At its turn a holder still has its own rest starts, and reaches every
  two-step value. It has one pair per chain of its set
  (`restStarts_holder`, `mem_fwdTwo_holder`, `rIn_holder`,
  `bnode_holder`, `Bset_inj`). So every rest start is held by `2 w`
  values (`held_by`, `holders_big`).
- The opposite-rest value's B entries are `(w - 2) w^2 (w 2^(w-1) - w)`
  (`bEntries_eq`). Every rest start is held by more values than the width
  `w`. So the value keyed by multiplicity keys them all opposite-wise,
  and pays the same (`multEntries_eq`).
- `N` comes from the construction (`card_rel0` to `card_rel5`,
  `card_N`, `r1h_eq`, `N_of_formula`). It is 159, 692 and 2375 for
  `w = 3` to `5` (`default_N`). The B count over `W^2 N` is 0.057, 0.081
  and 0.095 there (`default_ratios`).
- `w - 2` super-groups are the most that leave `R1` at width `w`. A
  `(w + 1)`-antichain appears at `w - 1` (`width_R1`,
  `regrow_widens_R1`).

### `O5Open.lean`

O5's open entries of order `w^3 N`:

- Take the pairs `(z, x5)` reached through one chain of the relation out
  of `z`'s domain, and the thin tuples of one chain of the next. They
  form a chain (`dchain`, `compChain`, `compChain_isChain`, Lemma P).
- Where `z` is `x5`'s only value in one of them (`Inner`), `x5` has at
  most `w^2` such `z` (`innerZ`, `card_innerZ_le`). Each is unprocessed
  at the turn, and so of degree at most `d(v)`.
- Otherwise `x5` ends `z`'s run in such a chain. This is because a value
  strictly inside a run has its owner as its only value there
  (`inside_out_run_single`, Lemma B). There are at most `2 w^2` per `z`
  (`ends`, `compRun`, `endX`, `card_endX_le`).
- So take the entries of the `B` contents whose tuple is fat at `z`, as
  distinct triples over all turns. They are at most
  `2 w^3 N + 2 w^2 N` (`openTriples`, `card_openTriples_le`).

### `WidthFacts.lean`

The width facts behind the general-theory route:

- Divide each way into `k` intervals by monotone maps. A relation covered
  by chains meets at most `2 k - 1` cells per chain (`cells`,
  `card_cells_le`).
- A mixed cell contains a tuple (`Horizontal`, `Vertical`, `Mixed`,
  `mem_cells_of_mixed`). So there is no mixed minor of order twice the
  chains (`no_mixed_minor`).
- The six relations read both ways are `12 w` chains, and have no mixed
  minor of order `24 w` (`ChainGraph.no_mixed_minor_six`).
- There is no biclique `K_{t,t}` with `t ≥ 2 w` (`card_biclique_lt`).

### `ValueSizeW1.lean`

Corollary W1's size. At each value, the x4-joined value's entries
(`x4Entries`) are steps of Theorem W's counter:

- `G(y2)`'s first steps are at most the forward 2-paths (`sum_gSet_le`);
- `F(z)`'s two-step values are at most the forward meeting edges
  (`sum_fEntries_le`);
- an `X(x4)` is read in full by a 2-path outside the rest class: behind a
  fat backward start, at an endpoint value, or behind a start thin at
  both ends (`full_read_cases`, `sum_xFull_le`);
- one read thin is at most `w` per backward 2-path
  (`card_xEntries_thin_le`, `card_twoPaths_le`, `sum_xThin_le`);
- the root's S reads are one per two-step value and thin backward start
  (`card_rootSEntries_le`).

So one product's entries, with its S lists, are at most its work
(`x4Entries_le`, `sum_x4Entries_le`). The value's entries are at most the
counter's (`x4ValueEntries_le_countW2`). Every node has an entry
(`x4Nodes_le`). So, priced at one plus two per entry, the value costs at
most three times Theorem W's work (`x4ValueSize_le`). That is at most
`18 N + 66 w N + 168 w^2 N` (`corollaryW1`).

### `ValueSetsV.lean`

Theorem V's value at the set level, for any keying `opp` of the rest
pairs: start-keyed, opposite-rest, or per pair by `Opp`. The nodes are:

- `P(x4)`, the kept backward starts outside the rest route (`pSet`);
- `U(z)`: its plain entries are `x4` times `P(x4)`, and its R entries
  `x5` times `R(z, x5)`, keyed start-wise (`uPlain`, `uStart`, `uSet`);
- `B(y2, x5)`, the pairs keyed opposite-wise (`bSet`);
- the keyed join `G(y2)`: its meeting entries are `z` times `U(z)`, and
  its rest entries `x5` times `B(y2, x5)` (`joinU`, `joinB`, `joinSet`);
- the root: the first steps of each two-step value times its keyed join
  (`keyedRoot`).

Then:

- The root stands for exactly the product's paths (`keyedRoot_eq`).
- Every union is disjoint (`disjoint_uPlain_uStart`,
  `disjoint_joinU_joinB`). So each node's size is the sum, over its
  entries, of its children's sizes multiplied (`card_uPlain`,
  `card_uStart`, `card_uSet`, `card_joinU`, `card_joinB`,
  `card_joinSet`, `card_keyedRoot`).
- Keyed by `Opp`, `B(y2, x5)` at each turn is exactly what its
  death-ordered lists contain (`bSet_liveAt`), each live path once
  (`card_bPaths`, `disjoint_fPre_fPost`).
- Over every value and tag, its roots stand for the x4-joined value's
  paths (`keyedRootAt_eq`). So, read as hexagons, they are exactly the
  hexagons, each once (`keyedRoots_bijOn`).

### `O2Position.lean`

O2's rest starts by position:

- In one chain of `R5`, a value's rest start (thin at `v`, fat at `x5`)
  is unique and monotone along `X0`. It is a step function, constant on
  each run (`restRun_unique`, `restRun_mono`).
- Two rest starts' spans in one chain are disjoint (`inSpan_unique`). So
  a position lies inside at most one span per chain. A run begins inside
  at most `w - 1` spans of the other chains (`card_spans_at_le`,
  `card_other_spans_at_le`).
- Convex sets of positions cut out at most `2 |A|` nonempty patterns
  (`card_patterns_le`, `card_patterns_all_le`). This is because a
  position's index, members begun plus members ended, fixes its pattern.
- Over the meeting values, and the runs of the rest starts they reach,
  there are at most `2 w (w N)` patterns (`sum_patterns_le`).

### `O2Split.lean`

O2's time part split by Lemma B:

- F1: `z` is the first or last value of `x4`'s in-run, at most `2 w` per
  `x4` (`card_endIn_le`). So F1's entries over all R nodes number at most
  `2 w^2 |X4|` (`f1_entries_le`). Its contents and versions are at most
  three times that (`f1_versions_le`).
- F2: `z` is strictly inside `x4`'s in-run, at most `w` values `x4` per
  `z` (`card_insideIn_le`).
- The Q contents by position: a trace of `x4`'s at most `w` thin
  successors (`card_thinOut_le`), changing only at their runs' ends
  (`card_traces_le`), and the liveness once. They cost at most
  `2 w + 4 w` times the successors' runs per `x4` (`q_cost_le`). In all
  they cost `2 w |X4|`, plus `4 w` times the sum over starts of their
  runs times their thin predecessors (`q_total_le`).

### `O2Tree.lean`

O2's start-set node as a persistent balanced tree:

- A version differing in the leaves `L` adds at most `|L| (k + 1)` nodes
  to a tree of depth `k`. Every node over unchanged leaves is shared
  (`card_new_nodes_le`, `card_versions_nodes_le`).
- Along a sweep of `X0` in order, one chain's pattern changes at most
  twice per run (`card_increases_le`, `card_pattern_changes_le`).
- So a node stores at most `(k + 1) 2^k` nodes first, and `2 (k + 1)` per
  run after (`sweep_tree_nodes_le`).
- Over the meeting values that is at most
  `|V| (k + 1) 2^k + 2 (k + 1) w (w N)` (`sum_sweep_tree_nodes_le`),
  which is `O(w^2 N log w)`.

### `Triangle.lean`

The triangle bound of Cost of joint readings, and the pair lemma:

- The triangle bound: the generic join with outer relation `R1` costs at
  most `|R1| + w (2 |R0| + |R2|)`.
- The pair lemma groups the square by `(alpha, gamma)` and uses the
  triangle bound twice.
