/-
The universal family of odd lines over the point.
-/
import Canon.Supergeometry.PiTangent
import Canon.Lemmas.Supergeometry.PointSupermanifold
import Canon.Lemmas.Manifold.DifferentialForm.Constant

/-!
# `SM(ℝ^{0|1}, pt) = pt`

Over the point `ℝ^0` the universal family is the constant map of `pt × ℝ^{0|1}`, and the
functions on its base are the real numbers, the forms on the point.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supermanifold

theorem pointForm_mem (r : ℝ) : pointForm r ∈ allForms 𝓘(ℝ, Pt) Pt
  | 0 => Manifold.isSmoothForm_constOfIsEmpty_const r
  | _ + 1 => zero_mem _

/-- Real numbers as the forms on the point. -/
def pointFormsEquiv : ℝ ≃ₗ[ℝ] allForms 𝓘(ℝ, Pt) Pt where
  toFun r := ⟨pointForm r, pointForm_mem r⟩
  invFun η := η.1 0 0 ![]
  left_inv _ := rfl
  right_inv η := Subtype.ext (eq_pointForm η.1).symm
  map_add' a b := Subtype.ext (eq_pointForm (pointForm a + pointForm b)).symm
  map_smul' c a := Subtype.ext (eq_pointForm (c • pointForm a)).symm

/-- The universal family over the point. -/
def pointFamily : UniversalOddPath 𝓘(ℝ, Pt) Pt where
  base := pointSupermanifold
  eval := OddPath.const 𝓘(ℝ, Pt) pointSupermanifold 0
  existsUnique_classify {S} P := ⟨toPoint S, oddPath_point_eq _ _, fun f _ => eq_toPoint f⟩
  forms := pointFunctionsEquiv.toLinearEquiv.trans pointFormsEquiv
  forms_one := by
    refine ⟨?_, fun q => point_form_succ_eq_zero _⟩
    funext x
    ext v
    exact map_one pointFunctionsEquiv
  forms_const_mul f a q x := by
    have hc : ((OddPath.const 𝓘(ℝ, Pt) pointSupermanifold 0).onGlobal f).const =
        algebraMap ℝ _ (f 0) :=
      (congrArg (pointSupermanifold.restrict _).toAlgHom
        (congrArg (algebraMap ℝ (pointSupermanifold.functions _))
          (dif_pos (trivial : (0 : Pt) ∈ (⊤ : Opens Pt))))).trans (AlgHom.commutes _ _)
    rw [hc, Subsingleton.elim x 0, ← Algebra.smul_def, map_smul]
    rfl
  forms_coeff_mul f a := by
    have hc : ((OddPath.const 𝓘(ℝ, Pt) pointSupermanifold 0).onGlobal f).coeff = 0 :=
      map_zero (pointSupermanifold.restrict _).toAlgHom
    rw [hc, zero_mul, map_zero]
    exact ⟨rfl, fun q => (point_form_succ_eq_zero (Manifold.wedgeOne _ _ _ _)).symm⟩

end Supermanifold
