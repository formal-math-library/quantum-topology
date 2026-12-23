import Canon.CategoryTheory.Linear.DifferentialGraded.Simpson
import Canon.CategoryTheory.Linear.DifferentialGraded.Simpson.Sanity

open CategoryTheory CategoryTheory.DGCategory CategoryTheory.Limits

namespace RT.Witnesses.CategoryTheory.Linear.DifferentialGraded.Simpson

attribute [local instance] _root_.CategoryTheory.moduleCatDG

/-- The line `ℚ` as an object of `ModuleCat ℚ`. -/
noncomputable abbrev line : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The splitting `(fst, inr)` of `ℚ → ℚ ⊞ ℚ → ℚ` in `ModuleCat ℚ` (degree `0`, `d = 0`). -/
noncomputable def lineSplitting :
    Extension.Splitting (biprod.inl : line ⟶ line ⊞ line) (biprod.snd : line ⊞ line ⟶ line) :=
  _root_.CategoryTheory.splitExtSplitting line line

/-- The split extension `ℚ → ℚ ⊞ ℚ → ℚ` in `ModuleCat ℚ` (degree `0`, `d = 0`). -/
noncomputable def lineExtension : Extension line line :=
  _root_.CategoryTheory.splitExt line line

/-- The iso `2 : ⋆ ≅ ⋆` of the one-object category `ℚ[X]` (inverse `1/2`). -/
noncomputable def twoIso : SingleObj.star (Polynomial ℚ) ≅ SingleObj.star (Polynomial ℚ) where
  hom := (Polynomial.C (2 : ℚ) : Polynomial ℚ)
  inv := (Polynomial.C (1 / 2 : ℚ) : Polynomial ℚ)
  hom_inv_id := by
    change Polynomial.C (1 / 2 : ℚ) * Polynomial.C (2 : ℚ) = 1
    rw [← Polynomial.C_mul]; norm_num
  inv_hom_id := by
    change Polynomial.C (2 : ℚ) * Polynomial.C (1 / 2 : ℚ) = 1
    rw [← Polynomial.C_mul]; norm_num

/-- The natural automorphism ⸢multiplication by `2`⸣ of the unit functor `ℚ → ℚ[X]`: closed of
degree `0`, natural since `ℚ[X]` is commutative. -/
noncomputable def unitPolyTwo :
    DGFunctor.NatIso _root_.CategoryTheory.unitPoly _root_.CategoryTheory.unitPoly where
  app _ := twoIso
  app_mem _ := by
    change _ ∈ (if (0 : ℕ) = 0 then ⊤ else ⊥ : Submodule ℚ (Polynomial ℚ))
    simp
  d_app _ := rfl
  naturality f := by
    change Polynomial.C (2 : ℚ) * Polynomial.C (R := ℚ) f =
      Polynomial.C (R := ℚ) f * Polynomial.C (2 : ℚ)
    exact mul_comm _ _

end RT.Witnesses.CategoryTheory.Linear.DifferentialGraded.Simpson

