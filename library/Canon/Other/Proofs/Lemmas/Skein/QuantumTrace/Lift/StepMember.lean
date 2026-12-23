import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Strands

/-!
# The tangle of strands

Strands that form a tangle, as a tangle. The members of a family of strands are named this way.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ : Strands F n m}

/-- Strands that form a tangle, as a tangle. -/
abbrev IsTangle.tangle (h : IsTangle γ) : Tangle F :=
  ⟨n, m, fun i => γ (.inl i), fun i => γ (.inr i), h⟩

/-- The strands of the tangle of strands are these. -/
lemma IsTangle.strands_tangle (h : IsTangle γ) : h.tangle.strands = γ :=
  funext fun c => by cases c <;> rfl

end Canon.Skein

end
