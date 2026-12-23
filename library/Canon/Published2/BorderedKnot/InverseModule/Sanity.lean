import Canon.Lemmas.Links2.BorderedKnot.InverseModule
import Canon.Published2.BorderedKnot.InverseModule
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tests of the inverse module of the canonical type `DD` bimodule

* The module consists of the linear maps of finite rank that exchange complementary idempotents.
* It is a complex: the differential preserves it and squares to zero.
* For every state the pair of the two complementary idempotents is a cycle.
* Values for one point: each term of the differential on its own.
-/

namespace Published2.BorderedKnot.InverseModuleSanity

open _root_.BorderedKnot SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- Different states have different complements. -/
theorem complement_injective :
    Function.Injective (complement : IdemState m k → IdemState m (m + 1 - k)) := fun x y e => by
  refine Subtype.ext (Finset.ext fun t => ?_)
  have h := Finset.ext_iff.1 (congrArg Subtype.val e) t
  have hx := x.le t
  have hy := y.le t
  simp only [complement, Finset.mem_sdiff, Finset.mem_range] at h
  by_cases ht : t < m + 1
  · simpa [ht, not_iff_not] using h
  · exact ⟨fun a => absurd (hx a) (by omega), fun a => absurd (hy a) (by omega)⟩

/-- The module consists of the maps of finite rank that exchange complementary idempotents. -/
theorem mem_inverseModule_iff
    (φ : SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) →ₗ[SliceField] SliceAlgebra m k S) :
    φ ∈ inverseModule m k S ↔ Module.Finite SliceField (LinearMap.range φ) ∧
      ∀ x ξ, idempotent x * φ ξ = φ (ξ * idempotent (complement x)) := by
  constructor
  · refine inverseModule_induction (p := fun φ => Module.Finite SliceField (LinearMap.range φ) ∧
      ∀ x ξ, idempotent x * φ ξ = φ (ξ * idempotent (complement x))) ?_ ?_ ?_
    · exact ⟨by rw [LinearMap.range_zero]; infer_instance, fun x ξ => by simp⟩
    · rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
      refine ⟨?_, fun x ξ => by simp [mul_add, h2, h4]⟩
      exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le φ ψ)
    · intro x a b h
      refine ⟨Submodule.finiteDimensional_of_le (S₂ := Submodule.span SliceField {b}) ?_,
        fun w ξ => ?_⟩
      · rintro _ ⟨ξ, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
      · rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, mul_smul_slice]
        by_cases hw : w = x
        · rw [hw, h.right, h.left]
        · have h1 : idempotent w * b = 0 := by
            rw [← h.right, ← mul_assoc, idempotent_eq, idempotent_eq, monomial_mul_of_ne hw,
              zero_mul]
          have h2 : complement w ≠ complement x := fun e => hw (complement_injective e)
          have h3 : a (ξ * idempotent (complement w)) = 0 := by
            rw [← h.left, mul_assoc, idempotent_eq, idempotent_eq, monomial_mul_of_ne h2, mul_zero,
              map_zero]
          rw [h1, h3, zero_smul, smul_zero]
  · rintro ⟨h1, h2⟩
    let v := Module.finBasis SliceField (LinearMap.range φ)
    have e : φ = ∑ x : IdemState m k, ∑ j, LinearMap.smulRight (v.coord j ∘ₗ φ.rangeRestrict ∘ₗ
        mulHom.flip (idempotent (complement x))) (idempotent x * (v j : SliceAlgebra m k S)) := by
      refine LinearMap.ext fun ξ => ?_
      have h3 : φ ξ = ∑ x : IdemState m k, idempotent x * φ ξ := by
        rw [← Finset.sum_mul]
        exact (one_mul _).symm
      rw [h3, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h4 : idempotent x * φ ξ = idempotent x * φ (ξ * idempotent (complement x)) := by
        rw [← h2, ← mul_assoc, idempotent_eq, monomial_mul (isWeight_zero x) (isWeight_zero x)]
      have h5 := congrArg Subtype.val
        (v.sum_repr (φ.rangeRestrict (ξ * idempotent (complement x))))
      rw [h4, LinearMap.sum_apply]
      refine (congrArg (idempotent x * ·) h5.symm).trans ?_
      simp only [Submodule.coe_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_smul_slice _ _ _
    rw [e]
    refine sum_mem fun x _ => sum_mem fun j _ => mem_inverseModule (x := x) ⟨fun ξ => ?_, ?_⟩
    · show v.coord j (φ.rangeRestrict
        (ξ * idempotent (complement x) * idempotent (complement x))) = _
      rw [mul_assoc, idempotent_eq, monomial_mul (isWeight_zero _) (isWeight_zero _)]
      rfl
    · rw [← mul_assoc, idempotent_eq, monomial_mul (isWeight_zero x) (isWeight_zero x)]

/-- The differential preserves the module and squares to zero on it. -/
theorem isComplex {φ : SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) →ₗ[SliceField]
    SliceAlgebra m k S} (hφ : φ ∈ inverseModule m k S) :
    inverseDifferential φ ∈ inverseModule m k S ∧
      inverseDifferential (inverseDifferential φ) = 0 :=
  ⟨inverseDifferential_mem hφ, inverseDifferential_inverseDifferential hφ⟩

/-- For every state `x` the map that takes the idempotent of the complementary state to that of `x`,
and all other pure elements to zero, is a cycle. -/
theorem exists_cycle (x : IdemState m k) : ∃ φ ∈ inverseModule m k S, inverseDifferential φ = 0 ∧
    φ (idempotent (complement x)) = idempotent x ∧
      ∀ p, p ≠ PureElement.idem (complement x) → φ (basisElem p) = 0 := by
  refine ⟨_, mem_inverseModule (isPair_idempotent x), inverseDifferential_idempotent x, ?_,
    fun p hp => ?_⟩
  · rw [LinearMap.smulRight_apply, idempotent, idempotentForm_basisElem, if_pos rfl]
    exact one_smul _ _
  · rw [LinearMap.smulRight_apply, idempotentForm_basisElem, if_neg hp]
    exact zero_smul _ _

/-! ### One point -/

/-- The differential of the algebra. -/
theorem inverseDifferential_one
    (φ : SliceAlgebra 1 (1 + 1 - 2) (Finset.Icc 1 1 \ {1}) →ₗ[SliceField] SliceAlgebra 1 2 {1}) :
    inverseDifferential φ 1 = differential (φ 1) := by
  have h : (leftShift 1 : SliceAlgebra 1 (1 + 1 - 2) (Finset.Icc 1 1 \ {1})) = 0 ∧
    (rightShift 1 : SliceAlgebra 1 (1 + 1 - 2) (Finset.Icc 1 1 \ {1})) = 0 := shift_eq_zero
  have h' : (varU 1 : SliceAlgebra 1 (1 + 1 - 2) (Finset.Icc 1 1 \ {1})) = 0 := varU_eq_zero
  show differential (φ 1) + φ (differential 1) + _ + _ + _ = _
  simp [differential_one, h, h']

/-- The differential of the dual algebra. -/
theorem inverseDifferential_genC
    (φ : SliceAlgebra 1 (1 + 1 - 0) (Finset.Icc 1 1 \ ∅) →ₗ[SliceField] SliceAlgebra 1 0 ∅) :
    inverseDifferential φ (genC 1) = φ (varU 1) := by
  show differential (φ (genC 1)) + φ (differential (genC 1)) + _ + _ + _ = _
  rw [differential_genC 1 (by simp) (by simp)]
  simp [differential_eq_zero, shift_eq_zero, varU_eq_zero]

/-- The variable times the dual of the exterior generator. -/
theorem differential_varU_genC
    (φ : SliceAlgebra 1 (1 + 1 - 2) (Finset.Icc 1 1 \ ∅) →ₗ[SliceField] SliceAlgebra 1 2 ∅)
    (hφ : φ (genC 1) = 1) : inverseDifferential φ 1 = varU 1 := by
  have h : (leftShift 1 : SliceAlgebra 1 (1 + 1 - 2) (Finset.Icc 1 1 \ ∅)) = 0 ∧
    (rightShift 1 : SliceAlgebra 1 (1 + 1 - 2) (Finset.Icc 1 1 \ ∅)) = 0 := shift_eq_zero
  show differential (φ 1) + φ (differential 1) + _ + _ + _ = _
  simp [differential_eq_zero, differential_one, h, hφ]

/-- The exterior generator times the dual of the variable. -/
theorem differential_genC_varU
    (φ : SliceAlgebra 1 (1 + 1 - 0) (Finset.Icc 1 1 \ {1}) →ₗ[SliceField] SliceAlgebra 1 0 {1})
    (h1 : φ (varU 1) = 1) (h2 : φ 1 = 0) : inverseDifferential φ 1 = genC 1 := by
  show differential (φ 1) + φ (differential 1) + _ + _ + _ = _
  simp [differential_one, shift_eq_zero, h1, h2]

/-- The left shift times the dual of the right shift. -/
theorem differential_leftShift_rightShift
    (φ : SliceAlgebra 1 (1 + 1 - 1) (Finset.Icc 1 1 \ ∅) →ₗ[SliceField] SliceAlgebra 1 1 ∅)
    (h1 : φ (rightShift 1) = 1) (h2 : φ (leftShift 1) = 0) (h3 : φ (genC 1) = 0) :
    inverseDifferential φ 1 = leftShift 1 := by
  show differential (φ 1) + φ (differential 1) + _ + _ + _ = _
  simp [differential_eq_zero, differential_one, h1, h2, h3]

end Published2.BorderedKnot.InverseModuleSanity
