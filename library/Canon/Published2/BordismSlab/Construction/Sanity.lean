/-
Tests for the slab with given collars.
-/
import Canon.Published2.BordismSlab.Construction
import Canon.Published2.BordismSlab.Sanity

/-!
# Tests for the slab with given collars

* It exists for all collars that climb from the lower and descend from the upper level, when the
  part between the levels is compact and has no further boundary points of the manifold.
* It is unique up to equivalence of bordisms.
* Its points and, near the ends, its collars are determined by the piece.
* Every two-dimensional bordism has a Morse function for which it is the slab between the levels `0`
  and `1` with its own collars.
-/

namespace Published2.BordismSlabConstructionSanity

open BordismB Bordism BordismSlab BordismSlabSanity Set
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {A B : ClosedOrientedManifold m} {f : X → ℝ}
  {a b : ℝ} {φ φ' : EuclideanHalfSpace 1 × A.carrier → X}
  {ψ ψ' : EuclideanHalfSpace 1 × B.carrier → X} {P Q : OrientedPiece o A B}

/-- The slab with given collars exists. -/
theorem exists_isCollaredSlab [T2Space X] (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (hab : a < b)
    (hK : IsCompact (f ⁻¹' Icc a b)) (hint : ∀ x, f x ∈ Ioo a b → (𝓡∂ (m + 1)).IsInteriorPoint x)
    {ε ε' : ℝ} (hφ : IsClimbingCollar o f a ε φ) (hψ : IsDescendingCollar o f b ε' ψ) :
    ∃ P : OrientedPiece o A B, IsCollaredSlab f a b φ ψ P := by
  obtain ⟨P, hP, δ, hδ, h1, h2⟩ := exists_slab hf hab hK hint hφ hψ
  exact ⟨P, hP, ⟨δ, hδ, h1⟩, δ, hδ, h2⟩

/-- The slab with given collars is unique up to equivalence. -/
theorem equiv (hP : IsCollaredSlab f a b φ ψ P) (hQ : IsCollaredSlab f a b φ ψ Q) :
    P.toBordismB.Equiv Q.toBordismB := by
  obtain ⟨ε₁, hε₁, h1⟩ := hP.inCollar_eq
  obtain ⟨ε₂, hε₂, h2⟩ := hQ.inCollar_eq
  obtain ⟨ε₃, hε₃, h3⟩ := hP.outCollar_eq
  obtain ⟨ε₄, hε₄, h4⟩ := hQ.outCollar_eq
  exact hP.isSlab.equiv hQ.isSlab
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => (h1 p (hp.trans_le (min_le_left _ _))).trans
      (h2 p (hp.trans_le (min_le_right _ _))).symm⟩
    ⟨min ε₃ ε₄, lt_min hε₃ hε₄, fun p hp => (h3 p (hp.trans_le (min_le_left _ _))).trans
      (h4 p (hp.trans_le (min_le_right _ _))).symm⟩

/-- Its points are those between the two levels. -/
theorem range_incl (hP : IsCollaredSlab f a b φ ψ P) : range P.incl = {x | a ≤ f x ∧ f x ≤ b} :=
  hP.isSlab.range_incl

/-- The incoming collar is determined near the end. -/
theorem exists_inCollar_eq (hP : IsCollaredSlab f a b φ ψ P) (hP' : IsCollaredSlab f a b φ' ψ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → φ p = φ' p := by
  obtain ⟨ε₁, hε₁, h1⟩ := hP.inCollar_eq
  obtain ⟨ε₂, hε₂, h2⟩ := hP'.inCollar_eq
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => (h1 p (hp.trans_le (min_le_left _ _))).symm.trans
    (h2 p (hp.trans_le (min_le_right _ _)))⟩

/-- The outgoing collar is determined near the end. -/
theorem exists_outCollar_eq (hP : IsCollaredSlab f a b φ ψ P) (hP' : IsCollaredSlab f a b φ ψ' P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → ψ p = ψ' p := by
  obtain ⟨ε₁, hε₁, h1⟩ := hP.outCollar_eq
  obtain ⟨ε₂, hε₂, h2⟩ := hP'.outCollar_eq
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => (h1 p (hp.trans_le (min_le_left _ _))).symm.trans
    (h2 p (hp.trans_le (min_le_right _ _)))⟩

/-- Every two-dimensional bordism is the slab of a Morse function with its own collars. -/
theorem exists_isCollaredSlab_whole {A B : ClosedOrientedManifold 1} (W : BordismB A B) :
    ∃ f : W.carrier → ℝ, IsMorseOn W f 0 1 ∧
      IsCollaredSlab f 0 1 W.inCollar W.outCollar (OrientedPiece.whole W) := by
  obtain ⟨f, hf, h⟩ := exists_isSlab_whole W
  exact ⟨f, hf, h, ⟨1, one_pos, fun _ _ => rfl⟩, 1, one_pos, fun _ _ => rfl⟩

end Published2.BordismSlabConstructionSanity
