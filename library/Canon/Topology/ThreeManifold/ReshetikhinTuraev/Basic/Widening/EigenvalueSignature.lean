import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic
import Mathlib.Analysis.Matrix.Spectrum

noncomputable section

namespace ReshetikhinTuraevEigenSignature

open Matrix QuadraticMap

lemma equivalent_congr {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (M P : Matrix n n K) (hP : IsUnit P) :
    QuadraticMap.Equivalent (Pᵀ * M * P).toQuadraticForm' M.toQuadraticForm' := by
  refine ⟨{ P.toLinearEquiv' hP.invertible with map_app' := fun x => ?_ }⟩
  change M.toQuadraticForm' (P *ᵥ x) = (Pᵀ * M * P).toQuadraticForm' x
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, dotProduct_comm x,
    ← Matrix.dotProduct_mulVec, dotProduct_comm]

lemma toQuadraticForm'_diagonal {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (w : n → K) :
    (Matrix.diagonal w).toQuadraticForm' = QuadraticMap.weightedSumSquares K w := by
  ext x
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec_diagonal,
    QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma exists_congr_diagonal_rat {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ)
    (hA : Aᵀ = A) : ∃ P : Matrix n n ℚ, IsUnit P ∧ ∃ w : n → ℚ, Pᵀ * A * P = diagonal w := by
  have hB : (Matrix.toLinearMap₂' ℚ A).IsSymm := ⟨fun x y => by
    rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', Matrix.dotProduct_mulVec,
      dotProduct_comm, ← Matrix.mulVec_transpose, hA]
    rfl⟩
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  have hcard : Fintype.card n = Module.finrank ℚ (n → ℚ) :=
    (Module.finrank_fintype_fun_eq_card ℚ).symm
  let v' := v.reindex (Fintype.equivFinOfCardEq hcard).symm
  have := (Pi.basisFun ℚ n).invertibleToMatrix v'
  refine ⟨(Pi.basisFun ℚ n).toMatrix v', isUnit_of_invertible _,
    fun i => Matrix.toLinearMap₂' ℚ A (v' i) (v' i), ?_⟩
  have hentry : ((Pi.basisFun ℚ n).toMatrix v')ᵀ * A * (Pi.basisFun ℚ n).toMatrix v' =
      Matrix.of fun i j => Matrix.toLinearMap₂' ℚ A (v' i) (v' j) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply,
      Pi.basisFun_repr, Matrix.of_apply, Matrix.toLinearMap₂'_apply, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [hentry]
  ext i j
  rw [Matrix.of_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · have hne : Fintype.equivFinOfCardEq hcard i ≠ Fintype.equivFinOfCardEq hcard j :=
      fun h' => h ((Fintype.equivFinOfCardEq hcard).injective h')
    simpa [v', Module.Basis.reindex_apply] using LinearMap.isOrthoᵢ_def.1 hv _ _ hne

lemma sigPos_sigNeg_of_congr_diagonal {K n : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype n] [DecidableEq n] (M P : Matrix n n K) (hP : IsUnit P)
    (w : n → K) (h : Pᵀ * M * P = diagonal w) :
    sigPos M.toQuadraticForm' = {i | 0 < w i}.ncard ∧
      sigNeg M.toQuadraticForm' = {i | w i < 0}.ncard := by
  have e : M.toQuadraticForm'.Equivalent (QuadraticMap.weightedSumSquares K w) := by
    have := (equivalent_congr M P hP).symm
    rwa [h, toQuadraticForm'_diagonal] at this
  exact ⟨QuadraticForm.sigPos_of_equiv_weightedSumSquares e,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares e⟩

theorem signature_eq_card_pos_sub_card_neg {n : Type*} [Fintype n] [DecidableEq n]
    (Λ : Matrix n n ℤ) (hΛ : (Λ.map (Int.cast : ℤ → ℝ)).IsHermitian) :
    Λ.intSignature = ({i | 0 < hΛ.eigenvalues i}.ncard : ℤ) -
      ({i | hΛ.eigenvalues i < 0}.ncard : ℤ) := by
  set B : Matrix n n ℝ := Λ.map (Int.cast : ℤ → ℝ) with hBdef
  set A : Matrix n n ℚ := Λ.map (Int.cast : ℤ → ℚ) with hAdef
  have hBs : Bᵀ = B := by
    have := hΛ.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hAs : Aᵀ = A := by
    ext i j
    have := congrFun (congrFun hBs i) j
    simp only [hBdef, Matrix.transpose_apply, Matrix.map_apply] at this
    simp only [hAdef, Matrix.transpose_apply, Matrix.map_apply]
    exact_mod_cast this
  obtain ⟨P, hP, w, hw⟩ := exists_congr_diagonal_rat A hAs
  have hAB : A.map (Rat.castHom ℝ) = B := by
    ext i j
    simp [hAdef, hBdef]
  have hwR : (P.map (Rat.castHom ℝ))ᵀ * B * P.map (Rat.castHom ℝ) =
      diagonal fun i => (Rat.castHom ℝ) (w i) := by
    have h' := congrArg (fun M : Matrix n n ℚ => M.map (Rat.castHom ℝ)) hw
    simp only [Matrix.map_mul, Matrix.transpose_map] at h'
    rw [hAB, Matrix.diagonal_map (map_zero _)] at h'
    exact h'
  have hPR : IsUnit (P.map (Rat.castHom ℝ)) := by
    have := hP.map (Rat.castHom ℝ).mapMatrix
    rwa [RingHom.mapMatrix_apply] at this
  have hU : ((hΛ.eigenvectorUnitary : Matrix n n ℝ))ᵀ * B * (hΛ.eigenvectorUnitary : Matrix n n ℝ) =
      diagonal hΛ.eigenvalues := by
    have hS := hΛ.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] at hS
    exact hS
  have hUu : IsUnit (hΛ.eigenvectorUnitary : Matrix n n ℝ) :=
    ⟨Unitary.toUnits hΛ.eigenvectorUnitary, rfl⟩
  obtain ⟨hQp, hQn⟩ := sigPos_sigNeg_of_congr_diagonal A P hP w hw
  obtain ⟨hRp, hRn⟩ := sigPos_sigNeg_of_congr_diagonal B _ hPR _ hwR
  obtain ⟨hEp, hEn⟩ := sigPos_sigNeg_of_congr_diagonal B _ hUu _ hU
  have hp : {i | 0 < w i}.ncard = {i | 0 < hΛ.eigenvalues i}.ncard := by
    rw [← hEp, hRp]
    simp [Rat.cast_pos]
  have hn : {i | w i < 0}.ncard = {i | hΛ.eigenvalues i < 0}.ncard := by
    rw [← hEn, hRn]
    simp [Rat.cast_lt_zero]
  rw [Matrix.intSignature, ← hAdef, hQp, hQn, hp, hn]

theorem signature_eq_card_pos_sub_card_neg_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    (Λ : Matrix n n ℤ) (hΛ : Λ.IsSymm) :
    Λ.intSignature =
      ({i | 0 < (Matrix.isHermitian_iff_isSymm.2 (hΛ.map (Int.cast : ℤ → ℝ))).eigenvalues i}.ncard
        : ℤ) -
      ({i | (Matrix.isHermitian_iff_isSymm.2 (hΛ.map (Int.cast : ℤ → ℝ))).eigenvalues i < 0}.ncard
        : ℤ) :=
  signature_eq_card_pos_sub_card_neg Λ _

end ReshetikhinTuraevEigenSignature

end
