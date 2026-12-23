import Mathlib.Topology.Defs.Induced

/-!
# Topological embeddings

`IsTopologicalEmbedding f` says that a map of topological spaces is a homeomorphism onto its
image; it is Mathlib's `Topology.IsEmbedding` under the name used in low-dimensional topology.
-/

/-- A map `f : X → Y` of topological spaces is a topological embedding when it is injective and
the topology of `X` is the one induced from `Y` along `f`, that is, when `f` is a homeomorphism
from `X` to its image with the subspace topology. This is Mathlib's `Topology.IsEmbedding`.

See more: beke-hayden-tour-dimension-four p.20 -/
def IsTopologicalEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    Prop :=
  Topology.IsEmbedding f
