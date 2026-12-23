/-
Special leaves of graph claspers.
-/
import Canon.Clasper.Graph
import Canon.Topology.CircleMapDegree

/-!
# Special leaves

A leaf of a graph clasper is special if it is a trivial knot with framing `1` or `-1` that is not
linked with the rest of the clasper.

## Main definition

* `Published2.GraphClasper.IsSpecialLeaf G l ε`: the leaf `l` of the graph clasper `G` is special
  with framing `ε`.
-/

open scoped Manifold ContDiff

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- The leaf `l` of the graph clasper `G` is **special with framing `ε`**, where `ε` is `1` or `-1`:
a core of the leaf bounds an embedded disc whose interior does not meet the clasper, and the leaf
gives the core the framing `ε` with respect to this disc.

The core and the disc are the images of the unit circle and the unit disc in the plane of height `0`
under an orientation-preserving embedding `e` of `ℝ × ℂ`.  The leaf contains a collar of the core on
one side.  At the point `z` of the circle the collar starts in a direction which is turned by the
angle of `u z` from the outward direction of the plane to the downward direction, and `ε` is the
degree of `u`.  An edge ends at the core, and the open disc meets neither the edges nor the other
constituents.

See more: ggp-calculus-clovers-finite p.11
Convention: in the source a clover is a framed graph and its leaf a framed circle; here the leaf is an annulus, and the disc may cut the annulus away from the edge. -/
def IsSpecialLeaf (G : Clasper.GraphClasper o (∅ : Set M)) (l : Fin G.numLeaves) (ε : ℤˣ) : Prop :=
  ∃ (e : ℝ × ℂ → M) (u : C(Circle, Circle)), ∃ r > (0 : ℝ),
    Topology.IsOpenEmbedding e ∧ ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ e ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o e ∧
    Circle.mapDegree u = ε ∧
    (∀ z : Circle, ∀ s ∈ Set.Icc 0 r,
      e (-(s * (u z : ℂ).im), (1 + s * (u z : ℂ).re : ℝ) * (z : ℂ)) ∈ G.leaf l) ∧
    (∃ (z : Circle) (i : Fin G.numEdges), e (0, z) ∈ G.edge i) ∧
    Disjoint (e '' ({0} ×ˢ Metric.ball 0 1)) ((G.carrier \ G.leaf l) ∪ ⋃ i, G.edge i)

end Published2.GraphClasper
