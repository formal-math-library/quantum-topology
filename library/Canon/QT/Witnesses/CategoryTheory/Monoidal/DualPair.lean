import Canon.CategoryTheory.Monoidal.DualPair
import Canon.CategoryTheory.Monoidal.DualPair.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

open CategoryTheory MonoidalCategory

namespace QT.Witnesses.CategoryTheory.Monoidal.DualPair

/-- The scaling morphism `(x, y) = (2, 1/2)` of the unit dual pair `(ℚ, ℚ, ρ, ρ⁻¹)` in
`ModuleCat ℚ`: `e ∘ (x ⊗ y) = e` and `(y ⊗ x) ∘ c = c` since `2 · 1/2 = 1`. -/
noncomputable def scaleHom : DualPair.Hom unitDualPair unitDualPair where
  left := (2 : ℚ) • 𝟙 _
  right := (2⁻¹ : ℚ) • 𝟙 _
  ev := by
    rw [tensorHom_def]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul]
    norm_num
  coev := by
    rw [tensorHom_def]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.comp_smul, Category.comp_id, smul_smul]
    norm_num

/-- `scaleHom` is not the identity of the unit dual pair: its first component is `2 ≠ 1`. -/
theorem scaleHom_left_ne_id : scaleHom.left ≠ 𝟙 _ := by
  intro h
  have := congrArg (fun g : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => g.hom (1 : ℚ)) h
  change (2 : ℚ) • (1 : ℚ) = 1 at this
  norm_num at this

end QT.Witnesses.CategoryTheory.Monoidal.DualPair
