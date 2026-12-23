/-
Tests for the automorphisms given by Eichler transformations.
-/
import Canon.Published3.LinearAlgebra.EichlerAutomorphism
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the automorphisms given by Eichler transformations

* When `a` belongs to a symplectic pair, the Eichler transformations are exactly the isometries that
  fix `a` and act trivially on the vectors orthogonal to `a` modulo `a`.
* The product of two of them: they form a Heisenberg group.
* Values in the standard symplectic module of rank four, where two of them do not commute.
-/

namespace Published3.EichlerAutomorphismSanity

/-! ### The unipotent radical of the stabiliser -/

/-- **The unipotent radical.** Let `a` and `b` be vectors with `ω(a, b) = 1`. An automorphism is an
Eichler transformation at `a` exactly when it preserves the form, fixes `a`, and moves every vector
orthogonal to `a` by a multiple of `a`. -/
theorem exists_eq_eichlerEquiv_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ω : LinearMap.BilinForm R M} (hω : ω.IsAlt) {a b : M} (hab : ω a b = 1) (φ : M ≃ₗ[R] M) :
    (∃ (r : M) (h : ω a r = 0) (k : R), φ = eichlerEquiv hω h k) ↔
      (∀ v w, ω (φ v) (φ w) = ω v w) ∧ φ a = a ∧
        ∀ v, ω a v = 0 → ∃ t : R, φ v = v + t • a := by
  constructor
  · rintro ⟨r, h, k, rfl⟩
    have hr : ω r a = 0 := by rw [← hω.neg_eq, h, neg_zero]
    refine ⟨apply_eichlerTransformation hω h k, ?_, fun v hv => ⟨ω r v, ?_⟩⟩
    · exact (eichlerTransformation_apply k a).trans (by simp [hω a, hr])
    · exact (eichlerTransformation_apply k v).trans (by simp [hv])
  · rintro ⟨h1, h2, h3⟩
    have hc : ω a (φ b - b) = 0 := by
      have h4 := h1 a b
      rw [h2] at h4
      rw [map_sub, h4, sub_self]
    refine ⟨φ b - b, hc, -ω (φ b - b) b, LinearEquiv.ext fun v => ?_⟩
    have hv : ω a (v - ω a v • b) = 0 := by
      rw [map_sub, map_smul, hab, smul_eq_mul, mul_one, sub_self]
    obtain ⟨t, ht⟩ := h3 _ hv
    have h5 : t = ω (φ b - b) (v - ω a v • b) := by
      have h6 := h1 (v - ω a v • b) b
      have h7 : φ b = b + (φ b - b) := by abel
      rw [ht, h7] at h6
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hab, hc,
        smul_eq_mul, mul_one, mul_zero, add_zero] at h6
      have h8 : ω (v - ω a v • b) (φ b - b) = -ω (φ b - b) (v - ω a v • b) := (hω.neg_eq _ _).symm
      linear_combination h6 - h8
    have h9 : φ v = φ (v - ω a v • b) + ω a v • φ b := by
      rw [← map_smul, ← map_add, sub_add_cancel]
    refine Eq.trans ?_ (eichlerTransformation_apply _ v).symm
    rw [h9, ht, h5, map_sub, map_smul]
    module

/-- **The Heisenberg group.** The product of two Eichler transformations at `a` belongs to the sum
of the vectors and to the sum of the scalars with the value of the form at the vectors. -/
theorem eichlerEquiv_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ω : LinearMap.BilinForm R M} (hω : ω.IsAlt) {a r r' : M} (h : ω a r = 0) (h' : ω a r' = 0)
    (h'' : ω a (r + r') = 0) (k k' : R) :
    eichlerEquiv hω h k * eichlerEquiv hω h' k' = eichlerEquiv hω h'' (k + k' + ω r r') :=
  LinearEquiv.toLinearMap_injective (eichlerTransformation_comp hω h h' k k')

/-! ### Values -/

/-- The standard symplectic form of `ℤ⁴`, with the symplectic pairs `e₀, e₁` and `e₂, e₃`. -/
def form : LinearMap.BilinForm ℤ (Fin 4 → ℤ) :=
  Matrix.toBilin' !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- The standard symplectic form is alternating. -/
theorem isAlt_form : form.IsAlt := fun v => by
  simp [form, Matrix.toBilin'_apply, Fin.sum_univ_four]
  ring

/-- The Eichler transformation at `e₀` with `r = e₂` and `k = 5`. -/
theorem values : ∀ i : Fin 4,
    eichlerEquiv isAlt_form (a := ![1, 0, 0, 0]) (r := ![0, 0, 1, 0]) (by decide +kernel) 5
      (Pi.single i 1) = ![![1, 0, 0, 0], ![5, 1, 1, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]] i := by
  decide +kernel

/-- The Eichler transformations at `e₀` with `r = e₂` and with `r = e₃` do not commute. -/
theorem not_commute :
    ¬ Commute
      (eichlerEquiv isAlt_form (a := ![1, 0, 0, 0]) (r := ![0, 0, 1, 0]) (by decide +kernel) 0)
      (eichlerEquiv isAlt_form (a := ![1, 0, 0, 0]) (r := ![0, 0, 0, 1]) (by decide +kernel)
        0) := by
  intro h
  have h1 := DFunLike.congr_fun h ![0, 1, 0, 0]
  revert h1
  decide +kernel

end Published3.EichlerAutomorphismSanity
