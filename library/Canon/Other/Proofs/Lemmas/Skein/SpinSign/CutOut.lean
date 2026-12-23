import Canon.Other.Proofs.Lemmas.Skein.SpinSign.RootAtlas

/-!
# Functions that cut out a framed link, and roots along the framing

A function cuts out a link on a set if it is continuously differentiable there and its zeros are
the points of the link, all transverse. A root along the framing chooses, on the link, a square
root of the direction of its derivative along the framing, continuous apart from finitely many
jumps.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A function cuts out a link on a set. -/
structure IsCutOut (L : FramedLink I M) (B : Set M) (F : M → ℂ) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℂ) 1 F B
  eq_zero_iff : ∀ z ∈ B, F z = 0 ↔ z ∈ L.image
  surjective : ∀ z ∈ B, z ∈ L.image → Function.Surjective (differential I 𝓘(ℝ, ℂ) F z)

/-- A choice of square roots of the direction of the derivative of a function along the framing
of a link, which jumps exactly at a finite set. -/
structure IsFramingRoot (L : FramedLink I M) (B : Set M) (F : M → ℂ) (q : M → Circle)
    (P : Finset M) : Prop where
  subset : (P : Set M) ⊆ L.image ∩ B
  sq : ∀ p ∈ L.support, p.proj ∈ B →
    q p.proj ^ 2 = direction (differential I 𝓘(ℝ, ℂ) F p.proj p.2)
  continuousWithinAt : ∀ z ∈ L.image ∩ B, z ∉ P → ContinuousWithinAt q L.image z
  not_tendsto : ∀ z ∈ P, ∀ b, ¬Tendsto q (𝓝[L.image \ {z}] z) (𝓝 b)

/-- A function that cuts out a link is a root chart with any choices of square roots. -/
lemma IsCutOut.isRootChart {L : FramedLink I M} {B : TopologicalSpace.Opens M} {F : M → ℂ}
    (hF : IsCutOut L B F) {r : M → Circle}
    (h : ∀ z ∈ B, z ∉ L.image → r z ^ 2 = direction (F z))
    (h' : ∀ p ∈ L.support, p.proj ∈ B →
      r p.proj ^ 2 = direction (differential I 𝓘(ℝ, ℂ) F p.proj p.2)) :
    IsRootChart L ⟨B, F, r⟩ :=
  ⟨hF.contMDiffOn, hF.eq_zero_iff, hF.surjective, h, h'⟩

end Canon.Skein
