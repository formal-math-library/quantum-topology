import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples

/-!
# The points of a link read as a graph

## Main results

* `Canon.FramedLink.image_toRibbonGraph`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.FramedLink

/-- The points of a framed link read as a graph are those of the link. -/
lemma image_toRibbonGraph {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (L : FramedLink I M)
    (colour : Fin L.numComponents → κ) :
    (L.toRibbonGraph (Coupon := Coupon) colour).1.image = L.image := by
  ext p
  simp only [EmbeddedRibbonGraph.image, FramedLink.image, FramedLink.support, mem_union,
    mem_iUnion, Set.image_iUnion]
  constructor
  · rintro (⟨e, t, -, rfl⟩ | ⟨c, -⟩)
    · rcases e with i | i
      · exact ⟨i, L.band i t, ⟨t, rfl⟩, rfl⟩
      · exact i.elim0
    · exact c.elim0
  · rintro ⟨i, _, ⟨t, rfl⟩, rfl⟩
    exact .inl ⟨.inl i, t, mem_univ _, rfl⟩

end Canon.FramedLink

end
