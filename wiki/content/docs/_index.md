---
title: Documentation
toc: false
sidebar:
  open: true
---

The base monoid lattice step by step: what a reading is, how readings build on each other, how a system stores and routes them, several inputs read together, an emulator read as tracks, and the proofs and checkers behind the results. The repository's three documents, `docs/MONOID_LATTICE.md`, `docs/MULTI_BASE_LATTICE.md` and `docs/EMULATION_LATTICE.md`, state the theory in full.

{{< cards >}}
  {{< card link="the-cut-law/" title="The cut law" subtitle="What a reading is, and why a reading of an input cut in two is the join of its parts." icon="academic-cap" >}}
  {{< card link="building-readings/" title="Building readings" subtitle="The constructions that make new readings from old ones." icon="code" >}}
  {{< card link="storing-and-routing/" title="Storing and routing" subtitle="Stored values, ladders of routes, the router and certification." icon="cog" >}}
  {{< card link="several-bases/" title="Several bases" subtitle="Synchronized bases read as tracks with shared letters." icon="collection" >}}
  {{< card link="joint-readings/" title="Joint readings" subtitle="Readings of several tracks together, at consistent cuts." icon="book-open" >}}
  {{< card link="emulation/" title="Emulation" subtitle="An emulated machine and its host read as tracks." icon="play" >}}
  {{< card link="the-hexagon-appendix/" title="The hexagon appendix" subtitle="The appendix's results and measured values." icon="chart-bar" >}}
  {{< card link="proofs/" title="Proofs" subtitle="The Lean 4 library and how to build it." icon="document-text" >}}
  {{< card link="checkers/" title="Checkers" subtitle="The Python checkers and the Rust port behind the measured values." icon="code" >}}
  {{< card link="faq/" title="FAQ" subtitle="Short answers to common questions." icon="question-mark-circle" >}}
{{< /cards >}}
