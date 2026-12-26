+++
title = "What fails"
weight = 5
+++

A bound means more when the simpler bounds around it are known to fail. Many natural candidates for
an \(O(w^2 N)\) hexagon value, simpler than [Theorem V](../the-hexagon/)'s, fail, each on an explicit
family of relations. Every refutation below is a Lean theorem: the family
is built, its width is checked, and the quantity is shown to exceed every bound of the stated form
once the parameters are large enough. Read together, they explain why Theorem V's value is built the
way it is.

## The refutations

\(W\) is the width of the family's chain cover and \(N\) its number of tuples.

| Label | What fails, and how badly | Family | Lean |
|---|---|---|---|
| R1 | In every fat-thin order the meeting values total \(w^2 (2 w^4 + 2 w^2 - 2 w + 2)\), between \(W^2 N / 18\) and \(W^2 N / 10\), so they are not \(O(w N)\). | The hub grid. | `Grid.lean`. |
| R2 | In every fat-thin order a weighted sum is exactly \(d (2 d^2 + 3)\), whose square lies between \(N^3 / 1000\) and \(N^3\). | The spike. | `Spike.lean`. |
| R3 | The fat-thin value is at least \((2/11) w^3 N\) in every fat-thin order: Proposition J for every \(w\). | The tight family. | `Tight.lean`. |
| R4 and R6 | The split value is at least \(2 K^2\) against \(N = 15 K\) and \(N = 17 K\), at threshold \(4W = 8\); R6 includes the near-end rule. | The fan-in hub. | `FanIn.lean`. |
| R5 | The first hub wedge processed walks all \(d^2\) middle values, a product of at least \(2 d^2\) against \(W L = 4 d\). | The hexagon hub. | `HubWedge.lean`. |
| R7 | The near-end split value is at least \(2 w^9\). | The tight family with private hexagons. | `TightSplit.lean`. |
| R8 | The start-keyed value's R entries beyond the first number \((2k)^2 4^k (k-1)\) against \(N \le 5 \cdot 4^k\), more than \(C (2k+1)^2 N\) once \(k \ge 12 C + 25\). | Subset closers. | `SubsetClosers.lean`. |
| R9 | The opposite-rest value's entries in distinct contents number \((2k)^4 2^k k\) against \(N \le 13 k^2 2^k\), more than \(C (2k+1)^2 N\) once \(k \ge 8 C + 22\). | A cluster family. | `ClusterRows.lean`. |
| R10 | The walker wedges' useful two-step states number at least \(4 w^3 (w (w^2 + 4w) + 1)\), more than \(C w N\) from \(w = 20 C + 20\). | The closed walker family. | `ClosedWalker.lean`. |
| R11 | Each walker wedge pays \(w^2\) third steps into each of its meeting states, at least \(w^3 n^2\), more than \(C w^2 N\). | The fanned walker family. | `FanWalker.lean`. |
| R12 | Each walker wedge meets all \(w n\) meeting values, at least \(w^2 n^2\), more than \(C w N\). | The merged walker family. | `MergedWalker.lean`. |
| R13 | The shared-states wedge phase pays at least one per forward meeting state, whatever it stored before, more than \(C w^2 N\). | The entered walker family. | `EnteredWalker.lean`. |
| R14 | Each walker wedge meets all \(T r\) hub-bound values, more than \(C w^2 N\). | The conveyor family. | `ConveyorWalker.lean`. |
| R15 | The backward-keyed phase's nodes alone cost at least \(k w^2 (w + 1) r\), more than \(C w^2 N\). | The conveyor family with private first steps. | `PrivateConveyor.lean`. |
| R16 | The two-phase value's fat pass pays \(n w^4 (w - 1)\) against \(N \le 8 w^2 n\), more than \(C (w+1)^2 N\), at every threshold in a range that contains \(4(w + 1)\). | The shift lattice. | `ShiftLattice.lean`. |
| R17 | The joint value's distinct contents have at least \(2k (2k)^2 r M\) entries, more than \(C (2k+1)^2 N\). | Subset closers. | `JointClosers.lean`. |
| R18 | The value keyed per value, choosing the cheapest keying at each value, is not \(O(w^2 N)\). | Subset closers stacked on copies of the cluster family. | `MixedKeying.lean`. |
| R19 | The values keyed per value and per rest start are not \(O(w^2 N)\). | Subset closers with each meeting value reached from three hubs. | `LockIn.lean`, `keyed_not_quadratic`. |
| Multiplicity | The value keyed by how many values hold each rest start is not \(O(w^2 N)\). | The cluster family with idle values. | `MultKeying.lean`. |

Each family's chain cover is stated directly, and its width is part of the theorem. Each result
states the orders it covers: most hold in every order non-increasing in degree, the orders the
values use, while R4, R6 and R7 state the in-degree orders they are proved in.

## What the refutations settle

The document states six questions about these values, O1 to O6. The refutations answer five of them,
and Theorem V answers the sixth.

| Question | Answer |
|---|---|
| O1. Is the wedge phase \(O(w^2 N)\), with its meeting states \(O(w N)\) and its third steps \(O(w^2 N)\)? | No, for every wedge phase built: R10, R11 and R12 refute its terms, R14 every phase that pays a product per wedge and meeting value, and R15 the backward-keyed phase. One variant stays open: whether a phase keyed by content has \(O(w^2 N)\) distinct contents and forward state groups. Theorem V does not rest on it. |
| O2. Are the start-keyed value's R entries beyond the first \(O(w^2 N)\)? | No: R8. |
| O3. Is the two-phase value's fat-thin phase \(O(w^2 N)\)? | No: R16, with every wedge on a hexagon low. |
| O4. Does every instance have a value of size \(O(w^2 N)\)? | Yes: Theorem V, at most \(59 w^2 N + 18 w N\) on each side, and Corollary W1. |
| O5. Are the opposite-rest value's entries in distinct contents \(O(w^2 N)\)? | No: R9. Its entries are of order \(w^3 N\). |
| O6. Is the value keyed per rest start \(O(w^2 N)\)? | No: R19. |

The pattern is the lesson. Every value that fixes one way of keying the rest class, by start, by
opposite pair, per value, per rest start, or by multiplicity, has a family that defeats it. Theorem V
succeeds because it chooses the keying pair by pair, by a rule that compares the two costs, and stores
what changes over time as lists ordered by death.

## Where to read more

The document [`docs/MULTI_BASE_LATTICE.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/docs/MULTI_BASE_LATTICE.md)
states each family's construction and parameters in full, with the measured values that first located
each failure. [`formal/README.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/formal/README.md)
lists every file and what it proves.
