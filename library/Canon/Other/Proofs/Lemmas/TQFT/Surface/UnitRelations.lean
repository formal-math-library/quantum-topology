import Canon.Other.Proofs.Lemmas.TQFT.Surface.PotentialExamples.Unit
import Canon.Other.Proofs.Lemmas.TQFT.Surface.RelationsFromExamples

/-!
# The unit and counit laws of the pants

An annulus with a function that has a dip gives the unit law of the pair of pants, and with the
negated function the counit law of the reversed pair of pants.

## Main results

* `pantsMulHom_unit`, `pantsComulHom_counit`.
-/

open Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

variable (hmodel : ∀ {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
  {z : W.carrier}, IsStandardMorse W f → {w | IsCriticalPoint (collarModel 1) f w} = {z} →
    IsModelHom (Bord.homMk (X := ⟨X⟩) (Y := ⟨Y⟩) W))

include hmodel in
/-- The disc is a right unit of the pair of pants. -/
theorem pantsMulHom_unit :
    (Bord.circle ◁ discFromHom) ≫ pantsMulHom = (ρ_ Bord.circle).hom := by
  obtain ⟨W, f, t, K, hf, -, -, ⟨x₁, x₂, hc, h₁, h₂⟩, hmax, hne, hKc, ⟨U, hU, rfl⟩, hKd, hid⟩ :=
    exists_annulus_no_localMax
  exact mul_unit_of_example hmodel hf hc h₁ h₂ hmax hne hKc inter_subset_left ⟨U, hU, rfl⟩ hKd hid

include hmodel in
/-- The disc is a right counit of the reversed pair of pants. -/
theorem pantsComulHom_counit :
    pantsComulHom ≫ (Bord.circle ◁ discToHom) = (ρ_ Bord.circle).inv := by
  obtain ⟨W, f, t, K, hf, -, -, ⟨x₁, x₂, hc, h₁, h₂⟩, hmin, hne, hKc, ⟨U, hU, rfl⟩, hKd, hid⟩ :=
    exists_annulus_no_localMin
  exact comul_counit_of_example hmodel hf hc h₁ h₂ hmin hne hKc inter_subset_left ⟨U, hU, rfl⟩
    hKd hid

end Canon.TQFT
