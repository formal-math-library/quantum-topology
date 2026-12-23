import Canon.Lemmas.ComplementaryLemmas.Kontsevich.HairMap
import Canon.Lemmas.ComplementaryLemmas.Kontsevich.LabeledTheta
import Canon.Topology.Knot.Kontsevich.HairMap

/-!
# Tests of the hair map
-/

namespace ComplementaryLemmas.HairMapSanity

open Jacobi ComplementaryLemmas.HairMap ComplementaryLemmas.ThetaLegs

variable {A : RatFunc ℚ}

/-- **The hair map exists** for every `A(t)` with `A(t) = A(t⁻¹)` and `A(1) = 1`. -/
theorem nonempty_hairMap (h : RatFunc.invert ℚ A = A) (h₁ : A.eval (RingHom.id ℚ) 1 = 1) :
    Nonempty (LabeledJacobiSpace.HairMap A) :=
  have ⟨F, hF⟩ := exists_linearMap (num_eval_ne_zero h₁)
  ⟨⟨h, h₁, F, hF⟩⟩

/-- **The hair map is unique.** -/
theorem toLinearMap_eq (H H' : LabeledJacobiSpace.HairMap A) : H.toLinearMap = H'.toLinearMap :=
  linearMap_ext (num_eval_ne_zero H.eval_A) fun h => (H.map_mk h).trans (H'.map_mk h).symm

/-- There is no hair map of `t`, which is not `t⁻¹`: a label of an edge run in one direction would
not always be one in the other direction. -/
theorem isEmpty_hairMap_X : IsEmpty (LabeledJacobiSpace.HairMap RatFunc.X) :=
  ⟨fun H => by
    have h := (mul_eq_one_iff_eq_inv₀ RatFunc.X_ne_zero).2
      (H.invert_A.symm.trans (invertHom_X ℚ))
    rw [← RatFunc.algebraMap_X, ← map_mul, ← map_one (algebraMap (Polynomial ℚ) _)] at h
    simpa using congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective ℚ h)⟩

/-- There is no hair map of the constant `2`: the function `A(t)` has the value `1` at `1`. -/
theorem isEmpty_hairMap_two : IsEmpty (LabeledJacobiSpace.HairMap 2) :=
  ⟨fun H => by
    have h := H.eval_A
    rw [← map_ofNat (RatFunc.C (K := ℚ)) 2, RatFunc.eval_C] at h
    norm_num at h⟩

/-- The theta graph with all labels `1` goes to the series of the theta graph without legs. -/
theorem toLinearMap_labeledOne (H : LabeledJacobiSpace.HairMap A) :
    H.toLinearMap (Submodule.Quotient.mk (.single (labeledOne A) 1)) =
      fullExpand (theta ![1, 1, 1]) :=
  H.map_mk (isExpansion_labeledOne A)

/-- The theta graph with the label `t` on one edge goes to the series in which this edge has `k` legs
with the coefficient `1 / k!`. -/
theorem toLinearMap_labeledX (H : LabeledJacobiSpace.HairMap A) :
    H.toLinearMap (Submodule.Quotient.mk (.single (labeledX A) 1)) =
      fullExpand (theta ![PowerSeries.exp ℚ, 1, 1]) :=
  H.map_mk (isExpansion_labeledX A)

/-- The label `t` on one edge of the theta graph changes its value. -/
theorem toLinearMap_labeledX_ne (H : LabeledJacobiSpace.HairMap A) :
    H.toLinearMap (Submodule.Quotient.mk (.single (labeledX A) 1)) ≠
      H.toLinearMap (Submodule.Quotient.mk (.single (labeledOne A) 1)) := by
  rw [toLinearMap_labeledX, toLinearMap_labeledOne]
  exact fullExpand_ne

end ComplementaryLemmas.HairMapSanity
