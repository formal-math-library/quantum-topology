import Canon.Other.Proofs.Lemmas.Knot.Tangle.KinkCircle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AdInvariant.Evaluation

/-!
# A kinked circle above a diagram in the bead calculus

A circle with one kink that is split off a diagram multiplies the evaluation by `χ(v⁻¹)` if the
kink is positive and by `χ(v)` if it is negative.

## Main result

* `Canon.adInvariantEvaluation_comp_kinkCircle`
-/

noncomputable section

open scoped TensorProduct

namespace Canon

open SlicedTangle HopfAlgebra

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v)

namespace BeadCalculus

open BeadState

universe u

variable (μ : H →ₗ[k] k) {κ : Type u}

/-- A word that multiplies the scalar of every state by `c` multiplies every value by `c` when it
is put above. -/
theorem value_append_of_forall {c : k} {w₁ : List (Slice κ (NoCoupon κ))}
    (h : ∀ L st, value hv μ w₁ L st = c * st.scalar) :
    ∀ (w : List (Slice κ (NoCoupon κ))) (L : NamedLine) (st : BeadState k H),
      value hv μ (w ++ w₁) L st = c * value hv μ w L st
  | [], L, st => h L st
  | ⟨l, .crossing a b o, r⟩ :: w, L, st => by
    simp only [List.cons_append, value]
    split
    · simp only [value_append_of_forall h w, Finset.mul_sum]
    · rw [mul_zero]
  | ⟨l, .cup a, r⟩ :: w, L, st => by
    simp only [List.cons_append, value, value_append_of_forall h w]
  | ⟨l, .cap a, r⟩ :: w, L, st => by
    simp only [List.cons_append, value]
    split
    · split_ifs
      · rw [value_append_of_forall h w]
      · rw [mul_zero]
    · rw [mul_zero]
  | ⟨_, .coupon box, _⟩ :: _, _, _ => nomatch box

/-- A kinked circle on any line multiplies the scalar by its value. -/
theorem value_kinkCircle (χ : H →ₗ[k] k) (pos : Bool) (L : NamedLine) (st : BeadState k H) :
    value hv (χ ∘ₗ LinearMap.mulLeft k (antipode k (balancedElement hv)))
        (kinkCircle pos).slices L st =
      χ (if pos then ((hv.isUnit.unit⁻¹ : Hˣ) : H) else v) * st.scalar := by
  set g := balancedElement hv with hg
  set μ := χ ∘ₗ LinearMap.mulLeft k (antipode k g)
  have hSg : antipode k g * g = 1 :=
    (isPivotalElement_balancedElement hv).isGroupLikeElem.antipode_mul_cancel
  set p := freshName L
  set f : H × H → H := fun e =>
    if pos then antipode k e.1 * e.2 else antipode k e.2 * e.1
  have hval : value hv μ (kinkCircle pos).slices L st =
      st.scalar * μ (∑ e ∈ crossingLegs hv (!pos), f e) := by
    simp only [kinkCircle, value, List.length_nil, List.take_zero, List.drop_zero,
      List.nil_append, Bool.not_true]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    cases pos <;>
      simp [f, cupState, cupValue, capState, capValue, crossState, BeadState.cup,
        BeadState.join, BeadState.bead, BeadState.setWord, BeadState.start, Function.update_of_ne]
  have hsum : ∑ e ∈ crossingLegs hv (!pos), f e =
      g * (if pos then ((hv.isUnit.unit⁻¹ : Hˣ) : H) else v) := by
    have h := crossingElement_eq_sum hv (!pos)
    cases pos
    · simp only [Bool.not_false, crossingElement, if_true] at h
      rw [if_neg Bool.false_ne_true, hg, balancedElement_mul_ribbon hv]
      conv_rhs => rw [h]
      simp [f, drinfeldElement, map_sum]
    · simp only [Bool.not_true, crossingElement, Bool.false_eq_true, if_false] at h
      rw [if_pos rfl, hg, ← IsRibbonElement.balancedElement_reverse hv,
        balancedElement_mul_ribbon hv.reverse]
      conv_rhs => rw [IsUniversalRMatrix.reverseElement, h]
      simp [f, drinfeldElement, tensorFlip, map_sum]
  rw [hval, hsum, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, hSg, one_mul,
    mul_comm]

end BeadCalculus

open BeadCalculus in
/-- A kinked circle above a closed diagram multiplies the evaluation by `χ(v⁻¹)` for a positive
kink and by `χ(v)` for a negative one. -/
theorem adInvariantEvaluation_comp_kinkCircle {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ)
    (d : SlicedTangle Unit (NoCoupon Unit) [] []) (pos : Bool) :
    adInvariantEvaluation hv χ hχ (d.comp (kinkCircle pos)) =
      χ (if pos then ((hv.isUnit.unit⁻¹ : Hˣ) : H) else v) *
        adInvariantEvaluation hv χ hχ d := by
  rw [← value_eq_adInvariantEvaluation hv hχ (d.comp (kinkCircle pos)),
    ← value_eq_adInvariantEvaluation hv hχ d]
  exact value_append_of_forall hv _ (value_kinkCircle hv χ pos) _ _ _

end Canon

end
