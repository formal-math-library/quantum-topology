import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Snakes
import Canon.PrTensor.Presentation.Proofs.DualLabels.Lift

/-!
# Duals detected by fixed points

Let `y` be pointed by `pt : 𝟙 ⟶ x` and an evaluation `ev : x ⊗ y ⟶ 𝟙`, so copointed by
`cp = λ⁻¹ ≫ pt ▷ y ≫ ev`, and let a coevaluation followed by `cp` be `pt`. Then one zigzag fixes
the point and the other the copoint. So, if a monoidal functor detects invertibility of the
endomorphisms fixing them and makes the zigzags invertible, `y` and `x` are in an exact pairing.

* `BraidedDualizability.DualLabels.nonempty_exactPairing_of_fixed`: duals.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.DualLabels

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {C : Type u₂} [Category.{v₂} C]
  [MonoidalCategory C] (G : D ⥤ C) [G.Monoidal] {x y : D}

/-- When a monoidal functor detects invertibility of the endomorphisms fixing a point and the
copoint it gives, and makes the zigzags invertible, there is an exact pairing. -/
theorem nonempty_exactPairing_of_fixed (coev : 𝟙_ D ⟶ y ⊗ x) (ev : x ⊗ y ⟶ 𝟙_ D)
    (pt : 𝟙_ D ⟶ x) (cp : y ⟶ 𝟙_ D) (hcp : (λ_ y).inv ≫ pt ▷ y ≫ ev = cp)
    (hpt : coev ≫ cp ▷ x ≫ (λ_ x).hom = pt)
    (hx : ∀ a : x ⟶ x, IsIso (G.map a) → pt ≫ a = pt → IsIso a)
    (hy : ∀ b : y ⟶ y, IsIso (G.map b) → b ≫ cp = cp → IsIso b)
    (hr : IsIso (rightSnake (ε G ≫ G.map coev ≫ δ G y x) (μ G x y ≫ G.map ev ≫ η G)))
    (hl : IsIso (leftSnake (ε G ≫ G.map coev ≫ δ G y x) (μ G x y ≫ G.map ev ≫ η G))) :
    Nonempty (ExactPairing y x) := by
  rw [← map_rightSnake] at hr
  rw [← map_leftSnake] at hl
  exact nonempty_exactPairing_of_isIso_zigzags coev ev
    (hx _ hr (TensBridge.comp_rightSnake_eq (q' := cp) (s := 𝟙 _) (t := 𝟙 _) (by simpa using hcp)
      (by simpa using hpt) (by simp)))
    (hy _ hl (TensBridge.leftSnake_comp_eq (p := pt) (s := 𝟙 _) (t := 𝟙 _) (by simpa using hcp)
      (by simpa using hpt) (by simp)))

end BraidedDualizability.DualLabels
