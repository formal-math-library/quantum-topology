import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingChange

/-!
# Framings multiplied by a function of the framed point

A function of framed points that is positive on a link and smooth along its components multiplies
the framing to give an isotopic link with the same points.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A link is isotopic to the one with its framing multiplied by a positive smooth function of
the framed point. -/
theorem exists_isIsotopic_scale (L : FramedLink I M) {ρ : TangentBundle I M → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ fun t => ρ (L.band i t)) (hpos : ∀ z ∈ L.support, 0 < ρ z) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧
      L'.support = (fun z => (⟨z.proj, ρ z • z.2⟩ : TangentBundle I M)) '' L.support := by
  obtain ⟨L', hiso, e, he⟩ := L.exists_isIsotopic_rescale (ρ := fun i t => ρ (L.band i t)) hρ
    (fun i t => congrArg ρ (L.isFramedLinkBand.periodic i t))
    fun i t => hpos _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  refine ⟨L', hiso, ?_⟩
  rw [support, support, image_iUnion, ← e.surjective.iUnion_comp]
  exact iUnion_congr fun i => (congrArg range (funext (he i))).trans
    (range_comp (fun z => (⟨z.proj, ρ z • z.2⟩ : TangentBundle I M)) (L.band i))

end Canon.FramedLink
