import Canon.LinearAlgebra.BilinearForm.Minkowski
import Canon.Published2.LorentzModel.Hyperboloid
import Canon.Published2.Spinor.DiracRepresentation
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-!
# Tests for the Dirac representation

* conjugation moves the gamma matrices as `SL(2, ℂ)` moves the Hermitian matrices;
* the representation is faithful, and its second half is equivalent to the complex conjugate of the
  first;
* the spin group of Minkowski space, in its Clifford algebra, acts on Dirac spinors by exactly the
  matrices of the representation.
-/

namespace Published2.Spinor.DiracTests

open Matrix LorentzModel CliffordAlgebra

open scoped MatrixGroups

/-- Conjugation with the matrix of `M` moves the gamma matrix of a Hermitian matrix `H` to that of
`M H Mᴴ`. -/
theorem diracRepresentation_mul_mul (M : SL(2, ℂ)) (H : Matrix (Fin 2) (Fin 2) ℂ) :
    diracRepresentation M * fromBlocks 0 H H.adjugate 0 * diracRepresentation M⁻¹ =
      fromBlocks 0 (M.1 * H * M.1ᴴ) (M.1 * H * M.1ᴴ).adjugate 0 := by
  change fromBlocks _ _ _ _ * _ * fromBlocks _ _ _ _ = _
  simp [fromBlocks_multiply, adjugate_mul_distrib, adjugate_conjTranspose, Matrix.mul_assoc]

/-- The Dirac representation is faithful. -/
theorem injective_diracRepresentation : Function.Injective diracRepresentation :=
  fun _ _ h => Subtype.ext (fromBlocks_inj.1 h).1

/-- The second half of the representation is equivalent to the complex conjugate of the first. -/
theorem diracRepresentation_mul_fromBlocks (M : SL(2, ℂ)) :
    diracRepresentation M * fromBlocks 1 0 0 !![0, 1; -1, 0] =
      fromBlocks 1 0 0 !![0, 1; -1, 0] * fromBlocks M.1 0 0 (M.1.map star) := by
  have h : (M⁻¹).1ᴴ * !![0, 1; -1, 0] = !![0, 1; -1, 0] * M.1.map star := by
    rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  change fromBlocks _ 0 0 _ * _ = _
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul, h]

/-- The square of a vector of Minkowski space. -/
noncomputable abbrev square : QuadraticForm ℝ (Fin 4 → ℝ) :=
  (MinkowskiSpace.form 4).toQuadraticMap

theorem det_hermitianMatrix (x : Fin 4 → ℝ) : (hermitianMatrix x).1.det = (square x : ℂ) := by
  have h : square x = x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 := by
    simp [square, MinkowskiSpace.form, Matrix.toBilin'_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
    ring
  rw [h, Matrix.det_fin_two]
  refine Complex.ext ?_ ?_ <;> simp [hermitianMatrix, -Complex.ofReal_sub, -Complex.ofReal_pow] <;> ring

/-- The adjugate of a matrix of size two depends linearly on the matrix. -/
def adj : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := adjugate
  map_add' A B := by simp only [adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c A := by simp only [adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem adj_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : adj (A * B) = adj B * adj A :=
  adjugate_mul_distrib A B

theorem adj_adj (A : Matrix (Fin 2) (Fin 2) ℂ) : adj (adj A) = A := by
  refine (adjugate_adjugate A (by simp)).trans ?_
  simp

theorem conjTranspose_adj (A : Matrix (Fin 2) (Fin 2) ℂ) : (adj A)ᴴ = adj Aᴴ :=
  adjugate_conjTranspose A

theorem conjTranspose_hermitianMatrix (x : Fin 4 → ℝ) : (hermitianMatrix x).1ᴴ = (hermitianMatrix x).1 :=
  (hermitianMatrix x).2

/-- The gamma matrices in chiral form: the matrix of a vector of Minkowski space. -/
noncomputable def gamma : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ where
  toFun x := fromBlocks 0 (hermitianMatrix x).1 (adj (hermitianMatrix x).1) 0
  map_add' x y := by simp [fromBlocks_add]
  map_smul' c x := by simp [fromBlocks_smul]

theorem gamma_mul_self (x : Fin 4 → ℝ) : gamma x * gamma x = algebraMap ℝ _ (square x) := by
  change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = _
  rw [fromBlocks_multiply, Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul]
  simp [adj, mul_adjugate, adjugate_mul, det_hermitianMatrix]

/-- The action of the Clifford algebra of Minkowski space on Dirac spinors. -/
noncomputable def cliffordAction :
    CliffordAlgebra square →ₐ[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  CliffordAlgebra.lift square ⟨gamma, gamma_mul_self⟩

/-- The even part of the Clifford algebra acts on the two Weyl spinors separately, and the reversal
of products is the adjugate on the first. -/
theorem exists_cliffordAction_eq {x : CliffordAlgebra square} (hx : x ∈ even square) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, cliffordAction x = fromBlocks A 0 0 (adj A)ᴴ ∧
      cliffordAction (reverse x) = fromBlocks (adj A) 0 0 Aᴴ := by
  induction x, hx using even_induction with
  | algebraMap r =>
    have h : adj (r • 1) = r • 1 := (map_smul adj r 1).trans (congrArg (r • ·) adjugate_one)
    refine ⟨r • 1, ?_, ?_⟩
    · rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul, h]
      simp
    · rw [reverse.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← fromBlocks_one,
        fromBlocks_smul, h]
      simp
  | add x y hx hy ihx ihy =>
    obtain ⟨A, hA, hA'⟩ := ihx
    obtain ⟨B, hB, hB'⟩ := ihy
    refine ⟨A + B, ?_, ?_⟩
    · rw [map_add, hA, hB, fromBlocks_add]
      simp
    · rw [map_add, map_add, hA', hB', fromBlocks_add]
      simp
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
    obtain ⟨A, hA, hA'⟩ := ih
    have h (m : Fin 4 → ℝ) : cliffordAction (ι square m) = gamma m := CliffordAlgebra.lift_ι_apply _ _ m
    refine ⟨(hermitianMatrix m₁).1 * adj (hermitianMatrix m₂).1 * A, ?_, ?_⟩
    · rw [map_mul, map_mul, hA, h, h]
      change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ * _ = _
      simp [fromBlocks_multiply, adj_mul, adj_adj, conjTranspose_adj, conjTranspose_hermitianMatrix,
        Matrix.mul_assoc]
    · rw [reverse.map_mul, reverse.map_mul, reverse_ι, reverse_ι, map_mul, map_mul, hA', h, h]
      change _ * (fromBlocks _ _ _ _ * fromBlocks _ _ _ _) = _
      simp [fromBlocks_multiply, adj_mul, adj_adj, conjTranspose_adj, conjTranspose_hermitianMatrix,
        Matrix.mul_assoc]

/-- The Dirac representation in terms of the adjugate. -/
theorem diracRepresentation_eq (M : SL(2, ℂ)) : diracRepresentation M = fromBlocks M.1 0 0 (adj M.1)ᴴ :=
  rfl

/-- The elements of the spin group act by matrices of the Dirac representation. -/
theorem exists_diracRepresentation_eq {x : CliffordAlgebra square} (hx : x ∈ spinGroup square) :
    ∃ M, diracRepresentation M = cliffordAction x := by
  obtain ⟨A, hA, hA'⟩ := exists_cliffordAction_eq (spinGroup.mem_even hx)
  have h := congrArg cliffordAction (spinGroup.star_mul_self_of_mem hx)
  rw [star_def, spinGroup.involute_eq hx, map_mul, hA, hA', map_one, fromBlocks_multiply, ← fromBlocks_one,
    fromBlocks_inj] at h
  have hd : A.det = 1 := by
    have h0 : A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← adjugate_mul]
      simpa [adj] using h.1
    simpa using congrFun (congrFun h0 0) 0
  exact ⟨⟨A, hd⟩, hA.symm⟩

/-- The product of two vectors is in the spin group if the product of their squares is one. -/
theorem ι_mul_ι_mem_spinGroup {v w : Fin 4 → ℝ} (h : square v * square w = 1) :
    ι square v * ι square w ∈ spinGroup square := by
  have hv : IsUnit (ι square v) := isUnit_ι_of_isUnit square (IsUnit.of_mul_eq_one _ h)
  have hw : IsUnit (ι square w) := isUnit_ι_of_isUnit square (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h))
  refine ⟨⟨⟨hv.unit * hw.unit, mul_mem (Subgroup.subset_closure ⟨v, rfl⟩) (Subgroup.subset_closure ⟨w, rfl⟩),
    rfl⟩, ?_⟩, ι_mul_ι_mem_evenOdd_zero square v w⟩
  have h1 (v w : Fin 4 → ℝ) (h : square v * square w = 1) :
      ι square w * ι square v * (ι square v * ι square w) = 1 := by
    rw [mul_assoc, ← mul_assoc (ι square v), ι_sq_scalar, Algebra.commutes, ← mul_assoc, ι_sq_scalar,
      ← map_mul, mul_comm, h, map_one]
  have h2 : star (ι square v * ι square w) = ι square w * ι square v := by
    simp
  exact Unitary.mem_iff.2 ⟨by rw [h2, h1 v w h], by rw [h2, h1 w v ((mul_comm _ _).trans h)]⟩

/-- The matrices of `SL(2, ℂ)` that act on Dirac spinors like an element of the spin group. -/
noncomputable def spinMatrices : Submonoid SL(2, ℂ) :=
  ((spinGroup square).map (cliffordAction : CliffordAlgebra square →* _)).comap diracRepresentation

/-- The product of a Hermitian matrix with the adjugate of another is the product of two vectors. -/
theorem mem_spinMatrices {M : SL(2, ℂ)} {H K : Matrix (Fin 2) (Fin 2) ℂ} (hH : Hᴴ = H) (hK : Kᴴ = K)
    (hd : H.det * K.det = 1) (hM : M.1 = H * adj K) : M ∈ spinMatrices := by
  obtain ⟨v, hv⟩ := hermitianMatrix.surjective ⟨H, hH⟩
  obtain ⟨w, hw⟩ := hermitianMatrix.surjective ⟨K, hK⟩
  have hv' : (hermitianMatrix v).1 = H := congrArg Subtype.val hv
  have hw' : (hermitianMatrix w).1 = K := congrArg Subtype.val hw
  rw [← hv', ← hw', det_hermitianMatrix, det_hermitianMatrix, ← Complex.ofReal_mul] at hd
  refine ⟨_, ι_mul_ι_mem_spinGroup (Complex.ofReal_injective hd), ?_⟩
  have h (m : Fin 4 → ℝ) : cliffordAction (ι square m) = gamma m := CliffordAlgebra.lift_ι_apply _ _ m
  change cliffordAction (_ * _) = _
  rw [map_mul, h, h, diracRepresentation_eq, hM, ← hv', ← hw']
  change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = _
  simp [fromBlocks_multiply, adj_mul, adj_adj, conjTranspose_adj, conjTranspose_hermitianMatrix]

/-- Every complex number is its absolute value times a number of absolute value one. -/
theorem exists_phase (b : ℂ) : ∃ u : ℂ, u * star u = 1 ∧ ‖b‖ * u = b := by
  refine ⟨Complex.exp (b.arg * Complex.I), ?_, Complex.norm_mul_exp_arg_mul_I b⟩
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  simp

/-- The upper triangular matrices with ones on the diagonal. -/
theorem upper_mem (b : ℂ) {M : SL(2, ℂ)} (hM : M.1 = !![1, b; 0, 1]) : M ∈ spinMatrices := by
  obtain ⟨u, hu, hb⟩ := exists_phase b
  have hu' : star u * u = 1 := (mul_comm _ _).trans hu
  refine mem_spinMatrices (H := !![(‖b‖ : ℂ), u; star u, 0]) (K := !![0, -u; -star u, 0]) ?_ ?_ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [det_fin_two_of, det_fin_two_of]
    linear_combination (u * star u + 1) * hu
  · rw [hM]
    change _ = _ * adjugate _
    rw [adjugate_fin_two_of, mul_fin_two]
    simp only [neg_neg, mul_zero, zero_mul, add_zero, zero_add, hu, hu', hb]

/-- The lower triangular matrices with ones on the diagonal. -/
theorem lower_mem (c : ℂ) {M : SL(2, ℂ)} (hM : M.1 = !![1, 0; c, 1]) : M ∈ spinMatrices := by
  obtain ⟨u, hu, hb⟩ := exists_phase c
  have hu' : star u * u = 1 := (mul_comm _ _).trans hu
  refine mem_spinMatrices (H := !![0, star u; u, (‖c‖ : ℂ)]) (K := !![0, -star u; -u, 0]) ?_ ?_ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [det_fin_two_of, det_fin_two_of]
    linear_combination (u * star u + 1) * hu
  · rw [hM]
    change _ = _ * adjugate _
    rw [adjugate_fin_two_of, mul_fin_two]
    simp only [neg_neg, mul_zero, zero_mul, add_zero, zero_add, hu, hu', hb]

/-- A matrix of `SL(2, ℂ)` with a lower left entry other than zero is a product of triangular
matrices. -/
theorem mem_of_ne_zero {M : SL(2, ℂ)} (hc : M 1 0 ≠ 0) : M ∈ spinMatrices := by
  have hd := M.det_coe
  rw [det_fin_two] at hd
  have h : M = ⟨!![1, (M 0 0 - 1) / M 1 0; 0, 1], by simp⟩ * ⟨!![1, 0; M 1 0, 1], by simp⟩ *
      ⟨!![1, (M 1 1 - 1) / M 1 0; 0, 1], by simp⟩ := by
    refine Subtype.ext ((eta_fin_two M.1).trans ?_)
    change _ = !![_, _; _, _] * !![_, _; _, _] * !![_, _; _, _]
    rw [mul_fin_two, mul_fin_two]
    congr! 5
    · field_simp
      ring
    · field_simp
      linear_combination -hd
    · ring
    · field_simp
      ring
  rw [h]
  exact mul_mem (mul_mem (upper_mem _ rfl) (lower_mem _ rfl)) (upper_mem _ rfl)

/-- The group `SL(2, ℂ)` is generated by triangular matrices. -/
theorem spinMatrices_eq_top : spinMatrices = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  by_cases hc : M 1 0 = 0
  · have hd := M.det_coe
    rw [det_fin_two, hc] at hd
    let L (c : ℂ) : SL(2, ℂ) := ⟨!![1, 0; c, 1], by simp⟩
    have hL : L 1 * L (-1) = 1 := by
      refine Subtype.ext ?_
      change !![_, _; _, _] * !![_, _; _, _] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [mul_fin_two, one_fin_two]
      simp
    rw [← mul_one M, ← hL, ← mul_assoc]
    refine mul_mem (mem_of_ne_zero fun h0 => ?_) (lower_mem _ rfl)
    have h1 : M 1 0 * 1 + M 1 1 * 1 = 0 := by
      rw [← h0, Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
      rfl
    rw [hc, zero_mul, zero_add, mul_one] at h1
    rw [h1, mul_zero, mul_zero, sub_zero] at hd
    exact zero_ne_one hd
  · exact mem_of_ne_zero hc

/-- The spin group of Minkowski space acts on Dirac spinors by the matrices of the Dirac
representation. -/
theorem map_spinGroup : (spinGroup square).map (cliffordAction : CliffordAlgebra square →* _) =
    MonoidHom.mrange diracRepresentation := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact exists_diracRepresentation_eq hx
  · rintro _ ⟨M, rfl⟩
    exact spinMatrices_eq_top.ge (Submonoid.mem_top M)

end Published2.Spinor.DiracTests
