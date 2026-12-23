/-
Special leaves of graph claspers, and the Y-graphs whose three leaves are special.
-/
import Canon.Knot.Framing
import Canon.Knot.Seifert
import Canon.Manifold3.FiniteType

/-!
# Y-graphs with three special leaves

The leaf of a clasper is an annulus, so its core is a framed knot.  The leaf is special when this
framed knot is an unknot with one twist that is not linked with the rest of the clasper: the
framing is `1` or `-1`, and the core bounds a disc whose interior the rest of the clasper does not
meet.

## Main definitions

* `Published5.IsSpecialLeaf G l ε`: the leaf `l` of the graph clasper `G` is special, with
  framing `ε`.
* `Published5.IsSpecialYGraph G ε`: the graph clasper `G` is a Y-graph whose three leaves are
  special, the leaf `l` with framing `ε l`.
-/

open scoped Manifold ContDiff

namespace Published5

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The leaf `l` of the graph clasper `G` in the oriented 3-manifold `M` is **special**, with
framing `ε`, which is `1` or `-1`: its core has framing `ε` and bounds an embedded disc whose
interior does not meet the rest of the clasper.

In full: some closed curve `K` in the annulus `G.leaf l` passes through the end of an edge, so that
the edge cannot cross its disc within the leaf; it has a positively oriented tube `T` such that the
annulus contains the band between `K` and the parallel of the tube, and the parallel is homologous
to `ε` times the meridian in the complement of `K`; and `K` is the boundary of a smoothly embedded
disc `D` that meets the clasper in the leaf `l` only.

See more: ggp-calculus-clovers-finite p.11
Convention: the source's clover is a framed graph and a clasper is a surface; its graph consists of the cores of the pieces, and the core of a leaf is taken through the end of its edge. -/
def IsSpecialLeaf (G : Clasper.GraphClasper o (∅ : Set M)) (l : Fin G.numLeaves) (ε : ℤˣ) : Prop :=
  ∃ (K : Knot.Link (𝓡 3) M 1) (T : Knot.Tube K) (D : Set M),
    (∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, T 0 (t, (s : ℂ)) ∈ G.leaf l) ∧
    (∃ (t : ℝ) (e : Fin G.numEdges), K 0 t ∈ G.edge e) ∧
    T.PreservesOrientation o ∧ T.HasFraming 0 ε ∧
    Knot.IsSeifertSurface K D ∧ Surface.IsOfType D 0 1 0 ∧ D ∩ G.carrier ⊆ G.leaf l

/-- The graph clasper `G` is a **Y-graph with three special leaves**, the leaf `l` having framing
`ε l`: it is a Y-graph, and each of its leaves is special.

See more: ggp-calculus-clovers-finite p.13 -/
def IsSpecialYGraph (G : Clasper.GraphClasper o (∅ : Set M)) (ε : Fin G.numLeaves → ℤˣ) : Prop :=
  G.IsYGraph ∧ ∀ l, IsSpecialLeaf G l (ε l)

end Published5
