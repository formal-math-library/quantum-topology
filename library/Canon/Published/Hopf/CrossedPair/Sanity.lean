/-
Tests for the commutation relation of the Drinfeld double.
-/
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Published.Hopf.CrossedPair

/-!
# Tests for the commutation relation of the Drinfeld double

* The inclusions of `H` and of its dual in the Drinfeld double are a crossed pair.
* For the algebra of a finite group the relation is the relation `x δ_y = δ_{x y x⁻¹} x` of the
  quantum double of the group.
* The counit of the algebra of a group and the evaluation at a group element `s` are a crossed pair
  if and only if `s` is central.
-/

namespace Published.DrinfeldDouble

namespace CrossedPairSanity

open TensorProduct Coalgebra Hopf.DrinfeldDouble

/-- Value. The left translates of a linear form. -/
theorem leftTranslates_apply {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
    (f : Hopf.Dual k H) (x y : H) : leftTranslates f x y = f (x * y) :=
  rfl

/-- Value. The right translates of a linear form. -/
theorem rightTranslates_apply {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
    (f : Hopf.Dual k H) (x y : H) : rightTranslates f x y = f (y * x) :=
  rfl

section Double

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The inclusion of `H` in its Drinfeld double. -/
noncomputable def inrHom : H →ₐ[k] Hopf.DrinfeldDouble k H :=
  AlgHom.ofLinearMap (inr k H) (inr_one k H) fun a b => (inr_mul_inr k H a b).symm

/-- The inclusion of the dual of `H` in the Drinfeld double. -/
noncomputable def inlHom : Hopf.Dual k H →ₐ[k] Hopf.DrinfeldDouble k H :=
  AlgHom.ofLinearMap (inl k H) (inl_one k H) fun a b => (inl_mul_inl k H a b).symm

/-- Example. The inclusions in the Drinfeld double are a crossed pair. -/
theorem isCrossed_inrHom_inlHom : IsCrossed (inrHom k H) (inlHom k H) := by
  intro h f
  have e := sum_inr_mul_inl_translate k H f _ _ _ (ℛ k h).eq
  have hl (x : H) : Hopf.translate k x 1 f = leftTranslates f x :=
    Hopf.Dual.ext fun y => by simp [leftTranslates_apply]
  have hr (x : H) : Hopf.translate k 1 x f = rightTranslates f x :=
    Hopf.Dual.ext fun y => by simp [rightTranslates_apply]
  rw [← (ℛ k h).eq]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, hl, hr] at e ⊢
  exact e

end Double

/-- Example. For the algebra of a finite group the commutation relation contains the relation
`x δ_y = δ_{x y x⁻¹} x` of the quantum double of the group. -/
theorem isCrossed_group {k G A : Type*} [Field k] [Group G] [Semiring A] [Algebra k A]
    {ρ : MonoidAlgebra k G →ₐ[k] A} {φ : Hopf.Dual k (MonoidAlgebra k G) →ₐ[k] A}
    (h : IsCrossed ρ φ) (x y : G) :
    ρ (MonoidAlgebra.single x 1) * φ (groupForm k G y) =
      φ (groupForm k G (x * y * x⁻¹)) * ρ (MonoidAlgebra.single x 1) := by
  classical
  have e := h (MonoidAlgebra.single x 1) (groupForm k G (x * y))
  have hl : leftTranslates (groupForm k G (x * y)) (MonoidAlgebra.single x 1) = groupForm k G y :=
    dual_ext_single fun g => by
      simp [leftTranslates_apply, MonoidAlgebra.single_mul_single, groupForm_single]
  have hr : rightTranslates (groupForm k G (x * y)) (MonoidAlgebra.single x 1) =
      groupForm k G (x * y * x⁻¹) :=
    dual_ext_single fun g => by
      simp [rightTranslates_apply, MonoidAlgebra.single_mul_single, groupForm_single,
        eq_mul_inv_iff_mul_eq]
  simpa [hl, hr] using e

/-- The evaluation of linear forms at a group element, an algebra map. -/
noncomputable def evalHom {k G : Type*} [Field k] [Group G] (s : G) :
    Hopf.Dual k (MonoidAlgebra k G) →ₐ[k] k :=
  AlgHom.ofLinearMap
    (LinearMap.applyₗ (MonoidAlgebra.single s 1) ∘ₗ (Hopf.Dual.linearEquiv k _).toLinearMap)
    (by simp)
    fun f g => by simp [Hopf.Dual.mul_apply_eq_dualDistrib]

/-- Example and non-example. The counit of the algebra of a group and the evaluation at a group
element `s` are a crossed pair if and only if `s` is central. -/
theorem isCrossed_counit_evalHom_iff {k G : Type*} [Field k] [Group G] (s : G) :
    IsCrossed (Bialgebra.counitAlgHom k (MonoidAlgebra k G)) (evalHom s) ↔
      ∀ x : G, x * s = s * x := by
  classical
  have hs (f : Hopf.Dual k (MonoidAlgebra k G)) : evalHom s f = f (MonoidAlgebra.single s 1) := rfl
  refine ⟨fun h x => ?_, fun h x f => ?_⟩
  · have e := h (MonoidAlgebra.single x 1) (groupForm k G (x * s))
    by_contra hx
    simp [hs, leftTranslates_apply, rightTranslates_apply, MonoidAlgebra.single_mul_single,
      groupForm_single, Ne.symm hx] at e
  · have hx := congr(TensorProduct.rid k _ $(sum_tmul_counit_eq (ℛ k x)))
    simp only [map_sum, TensorProduct.rid_tmul, one_smul] at hx
    have e₁ := congr(f ($(sum_counit_smul (ℛ k x)) * MonoidAlgebra.single s 1))
    have e₂ := congr(f (MonoidAlgebra.single s 1 * $hx))
    have hc := (MonoidAlgebra.single_commute (R := k) (r := 1) (fun y => (h y).symm)
      (fun r => Commute.one_left r) x).eq
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul,
      smul_eq_mul] at e₁ e₂
    rw [← (ℛ k x).eq]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, hs, leftTranslates_apply, rightTranslates_apply,
      Bialgebra.counitAlgHom_apply]
    rw [e₁, ← hc, ← e₂]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end CrossedPairSanity

end Published.DrinfeldDouble
