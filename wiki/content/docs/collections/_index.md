+++
title = "Collections"
weight = 3
+++

Some data has no order of its own: rows of tables joined on shared values, edges of a graph, facts
kept separately and combined only when a question needs them. Readings that commute still cross such
collections, but a joint question over them costs something different in kind from a question over
one ordered input. This part measures that cost. Its measure of how much order a collection still
has is the width of a relation, and its results price cycles of relations, from triangles to cycles
of every length, by their number of tuples \(N\) and their width \(w\).

{{< cards >}}
  {{< card link="width-and-factorized-values/" title="Width and factorized values" subtitle="Relations, chains and width, the width fact, and factorized values with their size." >}}
  {{< card link="short-cycles/" title="Short cycles" subtitle="Triangles, squares and pentagons: the first costs, and the degree order." >}}
  {{< card link="the-hexagon/" title="The hexagon" subtitle="The 6-cycles: a value of size O(w^2 N) and counting in O(w^2 N) time." >}}
  {{< card link="cycles-of-every-length/" title="Cycles of every length" subtitle="Linear in N for every k, the exponent of w attained for every k, and the upper bound so far." >}}
  {{< card link="what-fails/" title="What fails" subtitle="Nineteen candidate bounds and the families that refute them." >}}
{{< /cards >}}
