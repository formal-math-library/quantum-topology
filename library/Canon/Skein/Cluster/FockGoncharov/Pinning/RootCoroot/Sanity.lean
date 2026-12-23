import Canon.Lemmas.RootSystem.MarkTwoThree
import Canon.Lemmas.RootSystem.Walls.Maps
import Canon.Lemmas.AdditionalLemmas.Symmetrizer
import Canon.RootSystem.Basic
import Canon.Skein.Cluster.FockGoncharov.Pinning
import Canon.Skein.Cluster.FockGoncharov.Pinning.RootCoroot.Sanity.Witnesses

/-!
# Tests for the coroot pairing
-/

namespace AdditionalLemmas.RootCoroot

open Matrix.SpecialLinearGroup MatrixGroups QuantumGroup

variable {K : Type*} [Field K] {G : Type*} [Group G] {I : Type*} {M : CoxeterMatrix I}

/-- The diagonal matrices `diag(t, t⁻¹)` as a homomorphism. -/
def diagonalUnitHom : Kˣ →* SL(2, K) where
  toFun := diagonalUnit
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

variable [Fintype I] [DecidableEq I]

/-- The pairing with a coroot in terms of its coefficients on the simple coroots. -/
theorem sum_mul_corootPairing (C : CartanDatum I) {β : I → ℤ} (hβ : β ∈ C.roots) (γ : I → ℤ) :
    ∑ j, γ j * ∑ i, C.corootPairing β (Pi.single i 1) * C.cartan i j =
      C.corootPairing β (C.toWeight γ) := by
  rw [C.corootPairing_eq_sum_of_mem_roots hβ]
  simp_rw [CartanDatum.toWeight_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Two Cartan data with the same Cartan matrix give the same coroots, so the choice of the
symmetrizers is harmless. -/
theorem corootPairing_single_eq {C C' : CartanDatum I} (h : C'.cartan = C.cartan) {β : I → ℤ}
    (hβ : β ∈ C.roots) (i : I) :
    C'.corootPairing β (Pi.single i 1) = C.corootPairing β (Pi.single i 1) := by
  have hw : C'.toWeight = C.toWeight := by
    funext β i
    rw [CartanDatum.toWeight_apply, CartanDatum.toWeight_apply, h]
  have hr : C'.roots = C.roots := by
    unfold CartanDatum.roots CartanDatum.IsSimpleReflection
    rw [hw]
  have key : ∀ i, β i ≠ 0 → C'.rootNorm β * C.d i = C.rootNorm β * C'.d i := by
    refine C.roots_induction (P := fun β => ∀ i, β i ≠ 0 →
      C'.rootNorm β * C.d i = C.rootNorm β * C'.d i) (fun j i hi => ?_) (fun k β _ ih i hi => ?_) hβ
    · obtain rfl : i = j := by
        by_contra hij
        exact hi (Pi.single_eq_of_ne hij 1)
      rw [CartanDatum.rootNorm_single, CartanDatum.rootNorm_single]
      ring
    · have hk : C'.rootReflection k β = C.rootReflection k β := by
        rw [CartanDatum.rootReflection, CartanDatum.rootReflection, hw]
      rw [CartanDatum.rootNorm_rootReflection, ← hk, CartanDatum.rootNorm_rootReflection]
      by_cases hβi : β i = 0
      · obtain rfl : i = k := by
          by_contra hik
          exact hi (by rw [CartanDatum.rootReflection, Pi.sub_apply, hβi, Pi.smul_apply,
            Pi.single_eq_of_ne hik, smul_zero, sub_zero])
        have hsum : C.toWeight β i ≠ 0 := fun h0 => hi (by
          rw [CartanDatum.rootReflection, Pi.sub_apply, hβi, h0, zero_smul, Pi.zero_apply,
            sub_zero])
        rw [CartanDatum.toWeight_apply] at hsum
        obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
        have hij := right_ne_zero_of_mul hj
        have hj := ih j (left_ne_zero_of_mul hj)
        have h1 := C.symm i j
        have h2 := C'.symm i j
        rw [h] at h2
        have hji : C.cartan j i ≠ 0 := fun h0 => hij ((C.cartan_eq_zero_iff i j).mpr h0)
        have hd : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos j).ne'
        have h3 : (C'.d j : ℤ) * C.d i = C.d j * C'.d i := by
          refine mul_right_cancel₀ (mul_ne_zero hij hji) ?_
          linear_combination (C'.d j * C.cartan j i : ℤ) * h1 - (C.d j * C.cartan j i : ℤ) * h2
        refine mul_left_cancel₀ hd ?_
        linear_combination (C.d i : ℤ) * hj + C.rootNorm β * h3
      · exact ih i hβi
  have hN := C.rootNorm_pos_of_mem_roots hβ
  have hN' := C'.rootNorm_pos_of_mem_roots (hr ▸ hβ)
  refine mul_right_cancel₀ (mul_ne_zero hN.ne' hN'.ne') ?_
  have h1 := C.corootPairing_single_mul_rootNorm hβ i
  have h2 := C'.corootPairing_single_mul_rootNorm (hr ▸ hβ) i
  have h3 : β i * (C'.rootNorm β * C.d i) = β i * (C.rootNorm β * C'.d i) := by
    by_cases h0 : β i = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [key i h0]
  linear_combination C.rootNorm β * h2 - C'.rootNorm β * h1 - 2 * h3

/-- The coefficients `m_i` of the coroot of a root are the coefficients `n_i` of the root if the
Cartan matrix is symmetric. -/
theorem corootPairing_single_of_isSymm {C : CartanDatum I} (h : C.cartan.IsSymm) {β : I → ℤ}
    (hβ : β ∈ C.roots) (i : I) : C.corootPairing β (Pi.single i 1) = β i := by
  let C' : CartanDatum I := ⟨C.cartan, fun _ => 1, C.cartan_diag, C.cartan_nonpos, fun _ => one_pos,
    fun i j => by rw [h.apply]⟩
  rw [← corootPairing_single_eq (C := C) (C' := C') rfl hβ]
  have hβ' : β ∈ C'.roots := hβ
  obtain ⟨j, hj⟩ := C'.exists_rootNorm_eq_of_mem_roots hβ'
  have := C'.corootPairing_single_mul_rootNorm hβ' i
  rw [hj] at this
  exact mul_right_cancel₀ two_ne_zero (by simpa [C', mul_comm] using this)

theorem mem_roots_typeB2 {C : CartanDatum (Fin 2)} (hC : C.cartan = !![2, -1; -2, 2]) :
    ![1, 1] ∈ C.roots ∧ ![1, 2] ∈ C.roots := by
  have h0 := C.rootReflection_mem_roots 0 (C.single_mem_roots 1)
  have h1 := C.rootReflection_mem_roots 1 (C.single_mem_roots 0)
  constructor
  · convert h0 using 1
    funext i
    fin_cases i <;> simp [CartanDatum.rootReflection, CartanDatum.toWeight_apply, hC]
  · convert h1 using 1
    funext i
    fin_cases i <;> simp [CartanDatum.rootReflection, CartanDatum.toWeight_apply, hC]

end AdditionalLemmas.RootCoroot
