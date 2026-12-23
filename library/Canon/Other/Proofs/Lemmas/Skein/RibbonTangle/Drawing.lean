import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.BottomAgreement
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.GeneralPosition
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Sweep

/-!
# Drawings of tangles in the cube

Every tangle in the cube is isotopic, relative to its free ends, to a drawing of a sliced diagram
whose ends are those of the ribbons on the bottom and on the top face.
-/

noncomputable section

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ : ℝ}

/-- Every tangle in the cube moves to a drawing of a sliced diagram, whose ends are those of its
ribbons on the bottom and on the top face. -/
theorem IsBoxed.exists_drawing (hG : IsBoxed G δ) :
    ∃ (G' : Tangle κ Coupon) (δ' : ℝ) (s t : List (TangleEnd κ))
      (d : SlicedTangle κ Coupon s t),
      RelIsotopic G G' ∧ IsBoxed G' δ' ∧ IsDrawing (RibbonPicture.ofGraph G') d ∧
        HasEnds (RibbonPicture.ofGraph G') (levelSet G' (-1)) s ∧
        HasEnds (RibbonPicture.ofGraph G') (levelSet G' 1) t := by
  obtain ⟨G₁, δ₁, ρ, τ, r₁, b₁, f₁, l₁, c₁, g₁⟩ := hG.exists_generalPosition
  obtain ⟨G₂, δ₂, r₂, b₂, f₂, l₂, g₂⟩ := exists_isGenericProjection b₁ f₁ l₁ c₁ g₁
  obtain ⟨s, t, d, hd, hs, ht⟩ := exists_isDrawing b₂ f₂ l₂ g₂
  exact ⟨G₂, δ₂, s, t, d, r₁.trans r₂, b₂, hd, hs, ht⟩

/-- A tangle in the cube without ribbons on the top face moves to a drawing of a sliced diagram
with nothing on the top. -/
theorem IsBoxed.exists_drawing_of_top_empty (hG : IsBoxed G δ) (htop : levelSet G 1 = ∅) :
    ∃ (G' : Tangle κ Coupon) (δ' : ℝ) (s : List (TangleEnd κ))
      (d : SlicedTangle κ Coupon s []),
      RelIsotopic G G' ∧ IsBoxed G' δ' ∧ IsDrawing (RibbonPicture.ofGraph G') d ∧
        HasEnds (RibbonPicture.ofGraph G') (levelSet G' (-1)) s := by
  obtain ⟨G', δ', s, t, d, hrel, hG', hd, hs, ht⟩ := hG.exists_drawing
  rw [hrel.levelSet_eq abs_one, htop] at ht
  obtain rfl : t = [] := ht.unique ⟨[], rfl, List.Pairwise.nil, fun z => by simp,
    Set.empty_subset _, by simp⟩
  exact ⟨G', δ', s, d, hrel, hG', hd, hs⟩

end Canon.Skein.RibbonTangle
