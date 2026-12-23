/-
The number of incident ends of a constituent of a clasper.
-/
import Canon.Topology.Knot.Clasper.Basic

/-!
# Incident ends of the constituents of a clasper

The constituents of a clasper are joined by bands, the edges.  How many ends of edges a constituent
has is determined by its kind.

## Main definitions

* `Published2.Clasper.numIncidentEnds k`: the number of ends of edges at a constituent of the kind
  `k`.
-/

namespace Published2.Clasper

/-- The **number of incident ends** of a constituent of a clasper, according to its kind: a node and
a box have three incident ends of edges, a leaf and a disk-leaf have one.

See more: habiro-claspers p.10 ; habiro-claspers p.11 -/
def numIncidentEnds (k : _root_.Clasper.ConstituentKind) : ℕ :=
  k.ends

end Published2.Clasper
