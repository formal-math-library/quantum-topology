/-
Ribbon graphs in a 3-manifold as embeddings of abstract ribbon graphs.
-/
import Canon.RibbonGraph.InManifold

/-!
# Embeddings of abstract ribbon graphs

An abstract ribbon graph is put together from ribbons, annuli and coupons and lies in no space.  A
coloured ribbon graph in a 3-manifold is an embedding of a coloured abstract ribbon graph.

## Main definitions

* `Published2.ColouredRibbonGraph.IsEmbeddingOf T γ`: the ribbon graph `T` in a manifold is an
  embedding of an abstract ribbon graph with the colouring `γ`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Published2.ColouredRibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The coloured ribbon graph `T` in the oriented manifold `(M, o)` is an embedding of the abstract
ribbon graph `Γ` with the colouring `γ`: the ribbons, annuli and coupons of `Γ` are embedded in `M`
with image `T`, so that the ends of ribbons lie on the bases of coupons as they are attached in `Γ`,
in the same order, and the pieces of `T` have the directions of `Γ` and the colours of `γ`.  The
embedding exists when some drawing of `T` is a drawing of `Γ` with the colouring `γ`.

See more: cooke-excision-skein-categories p.5
Convention: `T` has no free ends, so every base of a ribbon of `Γ` is attached; `M` has a point. -/
def IsEmbeddingOf (T : RibbonGraphB.InManifold C o) {Γ : RibbonGraphB} (γ : Γ.Colouring C) : Prop :=
  ∃ P : RibbonGraphB.InManifold.Drawing C o, P.graph = T ∧
    (⟨P.diagram.graph, P.diagram.colouring⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C) = ⟨Γ, γ⟩

end Published2.ColouredRibbonGraph
