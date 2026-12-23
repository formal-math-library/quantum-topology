/-
Tests of the compatible families in the arc algebra.
-/
import Canon.Published3.ArcAlgebra.CompatibleFamilies
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Compatible families, tested

* On tensors the homomorphisms `γ_{a;a,b}` and `γ_{b;a,b}` merge circles: the labels of the circles
  that become parts of one circle of `W(a) b` are multiplied.  For `a = b` they are the identity.
* For every point `i` the elements with the label `X` on the circle through `i` are a compatible
  family.
* The unit of one of the rings and zero in the others are a compatible family only when there is one
  matching, as for two points.
-/

namespace Published3.ArcAlgebra.CompatibleFamiliesSanity

open KhovanovArc EdgeProduct ArcMerge
open scoped TensorProduct DualNumber

/-- The homomorphism `γ_{a;a,b}` multiplies the labels of the circles that are merged. -/
theorem restrictLeft_tprod (n : ℕ) (a b : Matching n)
    (y : Circle (vertical n) (verticalState n) a a → ℤ[ε]) :
    summandEquiv a b (restrictLeft a b ((summandEquiv a a).symm (⨂ₜ[ℤ] C, y C))) =
      ⨂ₜ[ℤ] C', ∏ C with topCircle b a C = C', y C := by
  refine (tensorEquiv_mul_of_left _ _).trans ?_
  rw [tensorEquiv_one, mul_one]
  refine (congrArg _ ((summandEquiv a a).apply_symm_apply _)).trans (LabelTensor.push_tprod_eq _ y)

/-- The homomorphism `γ_{b;a,b}` multiplies the labels of the circles that are merged. -/
theorem restrictRight_tprod (n : ℕ) (a b : Matching n)
    (y : Circle (vertical n) (verticalState n) b b → ℤ[ε]) :
    summandEquiv a b (restrictRight a b ((summandEquiv b b).symm (⨂ₜ[ℤ] C, y C))) =
      ⨂ₜ[ℤ] C', ∏ C with bottomCircle b a C = C', y C := by
  refine (tensorEquiv_mul_of_right _ _).trans ?_
  rw [tensorEquiv_one, one_mul]
  refine (congrArg _ ((summandEquiv b b).apply_symm_apply _)).trans (LabelTensor.push_tprod_eq _ y)

/-- The homomorphism `γ_{a;a,a}` is the identity. -/
theorem restrictLeft_self (n : ℕ) (a : Matching n) (x : summand a a) : restrictLeft a a x = x :=
  Subtype.ext (mul_coe_one x)

/-- The homomorphism `γ_{a;a,a}` from the other side is the identity. -/
theorem restrictRight_self (n : ℕ) (a : Matching n) (x : summand a a) : restrictRight a a x = x :=
  Subtype.ext (coe_one_mul x)

/-- For a point `i` the elements with the label `X` on the circle through `i` and `1` on all other
circles are a compatible family. -/
theorem circle_mem (n : ℕ) (i : Fin (2 * n)) :
    (fun a => (summandEquiv a a).symm (PiTensorProduct.singleAlgHom (R := ℤ)
      (A := fun _ : Circle (vertical n) (verticalState n) a a => ℤ[ε])
      (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr i)))) ε)) ∈ compatibleFamilies n := by
  intro a b _
  refine (tensorEquiv a b).injective ?_
  refine (tensorEquiv_mul_of_left _ _).trans (Eq.trans ?_ (tensorEquiv_mul_of_right _ _).symm)
  have e : ∀ (a : Matching n) t, tensorEquiv a a ((summandEquiv a a).symm t) = t := fun a =>
    (summandEquiv a a).apply_symm_apply
  dsimp only
  rw [tensorEquiv_one, mul_one, one_mul, e, e]
  refine (push_single _ _ _).trans (Eq.trans ?_ (push_single _ _ _).symm)
  exact congrArg (fun C => PiTensorProduct.singleAlgHom C ε)
    (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (.inl rfl))))

/-- The unit in one of the rings and zero in all others is not a compatible family when there is
another matching. -/
theorem single_one_notMem (n : ℕ) (a b : Matching n) (hab : a ≠ b) :
    Pi.single a 1 ∉ compatibleFamilies n := by
  intro h
  have h := h a b hab
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, map_one, map_zero] at h
  have h := congrArg (LabelTensor.evalAt fun _ => false)
    ((tensorEquiv_one a b).symm.trans ((congrArg _ h).trans (map_zero _)))
  rw [map_zero] at h
  exact one_ne_zero ((LabelTensor.evalAt_pure _ _).trans (if_pos rfl) |>.symm.trans h)

/-- On two points all families are compatible. -/
theorem compatibleFamilies_one : compatibleFamilies 1 = ⊤ := by
  have h : ∀ a b : Matching 1, a = b := by
    decide +kernel
  exact eq_top_iff.2 fun z _ a b hab => absurd (h a b) hab

end Published3.ArcAlgebra.CompatibleFamiliesSanity
