import Canon.Other.Proofs.Lemmas.QuantumGroup.NegligibleAlternatingSum

/-!
# Folding by translations

The alternating sum of tensor multiplicities over the affine Weyl group is a sum over its lattice
of translations alone: that of the coefficients of the product of one character with the
alternating sum of the other highest weight plus `ρ`, over a class modulo the lattice.

## Main statements

* `Canon.CartanDatum.IsFiniteType.affinePairing_eq_card_mul`
* `Canon.CartanDatum.IsFiniteType.affineAlternatingSum_tensorMultiplicity`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {l : ℕ}

variable (D) in
open scoped Classical in
/-- The sum of the coefficients of `x` over the class of `μ` modulo the translations. -/
def translationSum (l : ℕ) (μ : I → ℤ) : AddMonoidAlgebra ℤ (I → ℤ) →+ ℤ :=
  { toFun := fun x => x.coeff.sum fun z n => if z - μ ∈ D.affineTranslations l then n else 0
    map_zero' := by simp
    map_add' := fun x y => by
      rw [AddMonoidAlgebra.coeff_add]
      exact Finsupp.sum_add_index' (h := fun z n => if z - μ ∈ D.affineTranslations l then n else 0)
        (fun _ => by simp) fun _ _ _ => by split_ifs <;> simp }

lemma translationSum_single (l : ℕ) (μ z : I → ℤ) (n : ℤ)
    [Decidable (z - μ ∈ D.affineTranslations l)] :
    D.translationSum l μ (AddMonoidAlgebra.single z n) =
      if z - μ ∈ D.affineTranslations l then n else 0 := by
  classical
  show (AddMonoidAlgebra.single z n).coeff.sum
    (fun z n => if z - μ ∈ D.affineTranslations l then n else 0) = _
  rw [AddMonoidAlgebra.coeff_single]
  refine (Finsupp.sum_single_index ?_).trans ?_
  · simp
  · congr

/-- For an antisymmetric element the pairing is the order of the Weyl group times the sum over the
class modulo the translations. -/
theorem IsFiniteType.affinePairing_eq_card_mul (h : D.IsFiniteType)
    {x : AddMonoidAlgebra ℤ (I → ℤ)}
    (hx : ∀ i μ, x.coeff (D.weightLattice.reflection i μ) = -x.coeff μ) (μ : I → ℤ) :
    D.affinePairing l μ x =
      (Nat.card D.weightLattice.weylGroup : ℤ) * D.translationSum l μ x := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  set S := x.coeff.support
  have hterm : ∀ w : D.affineWeylGroup l,
      (LinearEquiv.det w.1.linear : ℤ) * x.coeff (w.1 μ) =
        ∑ y ∈ S, if w.1 μ = y then x.coeff y * (LinearEquiv.det w.1.linear : ℤ) else 0 :=
          fun w => by
    rw [Finset.sum_ite_eq, mul_comm]
    split_ifs with hm
    · rfl
    · rw [notMem_support_iff.1 hm, zero_mul]
  have hsupp : ∀ y ∈ S, (Function.support fun w : D.affineWeylGroup l =>
      if w.1 μ = y then x.coeff y * (LinearEquiv.det w.1.linear : ℤ) else 0).Finite := fun y _ =>
    (h.finite_setOf_affine_apply_mem μ (Set.finite_singleton y)).subset fun w hw => by
      by_contra hne
      exact hw (if_neg hne)
  have hone : ∀ y, (∑ᶠ w : D.affineWeylGroup l,
      if w.1 μ = y then x.coeff y * (LinearEquiv.det w.1.linear : ℤ) else 0) =
        ∑ v : D.weightLattice.weylGroup, if v.1 y - μ ∈ D.affineTranslations l then
          (LinearEquiv.det v.1 : ℤ) * x.coeff y else 0 := fun y => by
    have e := congrArg (x.coeff y * ·) (h.finsum_det_affine l μ y)
    simp only [Finset.mul_sum, mul_ite, mul_zero] at e
    rw [finsum_congr (g := fun w : D.affineWeylGroup l =>
        x.coeff y * if w.1 μ = y then (LinearEquiv.det w.1.linear : ℤ) else 0)
      fun w => by rw [mul_ite, mul_zero], ← mul_finsum' _ _
        ((h.finite_setOf_affine_apply_mem μ (Set.finite_singleton y)).subset fun w hw => by
          by_contra hne
          exact hw (if_neg hne))]
    exact e.trans (Finset.sum_congr rfl fun v _ => by rw [mul_comm])
  rw [affinePairing, finsum_congr hterm, finsum_sum_comm _ _ hsupp,
    Finset.sum_congr rfl fun y _ => hone y, Finset.sum_comm]
  have hv : ∀ v : D.weightLattice.weylGroup,
      (∑ y ∈ S, if v.1 y - μ ∈ D.affineTranslations l then
        (LinearEquiv.det v.1 : ℤ) * x.coeff y else 0) = D.translationSum l μ x := fun v => by
    show _ = ∑ z ∈ S, _
    refine Finset.sum_bij (fun y _ => v.1 y) (fun y hy => ?_) (fun y _ y' _ e => v.1.injective e)
      (fun z hz => ⟨v.1⁻¹ z, ?_, ?_⟩) fun y _ => ?_
    · rw [mem_support_iff, coeff_apply_of_antisymmetric hx v.2]
      exact mul_ne_zero (Units.ne_zero _) (mem_support_iff.1 hy)
    · rw [mem_support_iff, coeff_apply_of_antisymmetric hx (inv_mem v.2)]
      exact mul_ne_zero (Units.ne_zero _) (mem_support_iff.1 hz)
    · rw [← LinearEquiv.mul_apply, mul_inv_cancel]
      rfl
    · rw [coeff_apply_of_antisymmetric hx v.2]
  rw [Finset.sum_congr rfl fun v _ => hv v, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- The alternating sum of the multiplicities in `V(a) ⊗ V(b)` is the sum of the coefficients of
`χ(a) A(b + ρ)` over the class of `c + ρ` modulo the translations. -/
theorem IsFiniteType.affineAlternatingSum_tensorMultiplicity (h : D.IsFiniteType)
    (a : I → ℤ) {b : I → ℤ} (hb : D.weightLattice.IsDominant b) (c : I → ℤ) :
    D.affineAlternatingSum l c (D.tensorMultiplicity a b) =
      D.translationSum l (c + D.weylVector)
        (D.weylCharacter a * D.alternatingSum (b + D.weylVector)) := by
  classical
  have := h.finite_weightLattice_weylGroup
  have hcard := h.card_mul_affineAlternatingSum (l := l) (h.tensorMultiplicity_spec a b).1 c
  rw [← (h.tensorMultiplicity_spec a b).2, mul_assoc, (h.weylCharacter_spec hb).2.2,
    h.affinePairing_eq_card_mul (coeff_reflection_of_weightTransport fun i => ?_)] at hcard
  · exact mul_left_cancel₀ (Int.natCast_ne_zero.2 Nat.card_pos.ne') hcard
  · rw [map_mul, h.weightTransport_reflection_alternatingSum]
    by_cases ha : D.weightLattice.IsDominant a
    · rw [(h.weylCharacter_spec ha).weightTransport_eq, mul_neg]
    · rw [weylCharacter_of_not_dominant ha, map_zero, zero_mul, zero_mul, neg_zero]

end Canon.CartanDatum

end
