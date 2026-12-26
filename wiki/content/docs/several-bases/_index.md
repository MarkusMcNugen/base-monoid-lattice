+++
title = "Several bases"
weight = 2
+++

Most systems read more than one stream at once: the processors and devices of a machine, the
threads of a program, the several views of one input. Each stream is ordered on its own, and the
streams meet at shared letters. This part shows that such streams, synced through those letters,
are one base monoid of their own, and works out what that buys: readings that cross streams, cuts
that respect every stream at once, and exact conditions for when checking streams in pairs is
enough.

{{< cards >}}
  {{< card link="tracks-and-the-combined-base/" title="Tracks and the combined base" subtitle="Tracks, shared letters, the trace monoid, consistent cuts, containment and joint readings." >}}
  {{< card link="agreement-across-tracks/" title="Agreement across tracks" subtitle="When agreement on every pair of tracks is one global agreement, and when it is not." >}}
  {{< card link="coupled-tracks/" title="Coupled tracks" subtitle="A track that acts on another, the semidirect product, and values that compose in two directions." >}}
  {{< card link="geometry-of-tracks/" title="Geometry of tracks" subtitle="The clock cube, cut types, and the k-track Pyramid." >}}
  {{< card link="joint-readings-are-automata/" title="Joint readings are automata" subtitle="Joint questions over one ordered input as automata with at most 2^k states." >}}
  {{< card link="emulation/" title="Emulation" subtitle="An emulated machine and the host machinery that runs it, read as tracks." >}}
{{< /cards >}}
