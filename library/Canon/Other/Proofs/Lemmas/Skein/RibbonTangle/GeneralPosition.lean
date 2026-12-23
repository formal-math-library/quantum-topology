import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.FlatCoupons
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Framing
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.GenericApproximation
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PlanarEnds
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Squeeze

/-!
# Tangles in general position for the plane of the drawing

A tangle in the cube is isotopic, relative to its free ends, to one with flat coupons in clear
surroundings, framed as in a drawing, whose strands are in general position for the height.
-/

noncomputable section

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ : ℝ}

/-- Every tangle in the cube moves to one with clear flat coupons, framed as in a drawing, with
strands in general position. -/
theorem IsBoxed.exists_generalPosition (hG : IsBoxed G δ) :
    ∃ (G' : Tangle κ Coupon) (δ' : ℝ) (ρ τ : Fin G'.numCoupons → ℝ),
      RelIsotopic G G' ∧ IsBoxed G' δ' ∧ HasFlatCoupons G' ∧ IsLeftFramed G' ∧
        IsClear G' ρ τ ∧ IsGenericStrands G' := by
  obtain ⟨G₁, δ₁, r₁, b₁, f₁⟩ := exists_hasFlatCoupons hG
  obtain ⟨G₂, δ₂, r₂, b₂, f₂, p₂, s₂⟩ := exists_planarEnds b₁ f₁
  obtain ⟨G₃, δ₃, r₃, b₃, f₃, p₃, s₃, g₃, -, -⟩ := exists_avoiding b₂ f₂ p₂ s₂
  obtain ⟨G₄, δ₄, r₄, b₄, f₄, p₄, s₄, l₄⟩ := exists_isLeftFramed b₃ f₃ p₃ g₃
  obtain ⟨G₅, δ₅, r₅, b₅, f₅, p₅, s₅, -, a₅, l₅⟩ := exists_avoiding b₄ f₄ p₄ (s₄ s₃)
  obtain ⟨G₆, δ₆, ρ, τ, r₆, b₆, f₆, -, -, c₆, l₆⟩ := exists_isClear b₅ f₅ p₅ s₅ a₅
  obtain ⟨G₇, δ₇, ρ', τ', r₇, b₇, f₇, l₇, c₇, g₇⟩ :=
    exists_isGenericStrands b₆ f₆ (l₆ (l₅ l₄)) c₆
  exact ⟨G₇, δ₇, ρ', τ', ((((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).trans r₆).trans r₇),
    b₇, f₇, l₇, c₇, g₇⟩

end Canon.Skein.RibbonTangle
