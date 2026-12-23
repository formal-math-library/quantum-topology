import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Subfactor.Witnesses.MatrixAmplification

/-!
# Chains of three factors with finite indices

The diagonal of the diagonal, the diagonal of the matrices and the matrices over the matrices over
a factor of type II₁ form a chain `N ⊆ P ⊆ M` with both indices `(card ι) ^ 2`. The file also
gives a Jones tower of index `4`, in which consecutive levels differ.
-/

open scoped ENNReal

namespace MatrixAmplification

variable (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Nonempty ι] in
/-- The diagonal embedding is additive over finite sums. -/
theorem diag_sum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {v : ι → H →L[ℂ] K} (hv : IsIsometryFamily v) {κ : Type*} (s : Finset κ)
    (x : κ → H →L[ℂ] H) : diag v (∑ k ∈ s, x k) = ∑ k ∈ s, diag v (x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diag]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, diag_add hv, ih]

/-- The units of the inner matrices, repeated along the diagonal of the outer ones. -/
noncomputable def innerUnit (i j : ι) :
    PiLp 2 (fun _ : ι => PiLp 2 (fun _ : ι => H)) →L[ℂ]
      PiLp 2 (fun _ : ι => PiLp 2 (fun _ : ι => H)) :=
  diag (summand ι (PiLp 2 fun _ : ι => H)) (unit (summand ι H) i j)

omit [Nonempty ι] in
/-- The inner units are matrix units. -/
theorem isMatrixUnits_innerUnit : IsMatrixUnits (innerUnit (H := H) ι) := by
  have hv := isIsometryFamily_summand ι (PiLp 2 fun _ : ι => H)
  have hu := isMatrixUnits_unit (isIsometryFamily_summand ι H)
  refine ⟨fun i j k l => ?_, ?_, fun i j => ?_⟩
  · rw [innerUnit, innerUnit, diag_mul hv, hu.1]
    split_ifs
    · rfl
    · simp [diag]
  · simp only [innerUnit]
    rw [← diag_sum ι hv, hu.2.1, diag_one hv]
  · rw [innerUnit, innerUnit, star_diag, hu.2.2]

variable (M₀ : VonNeumannAlgebra H)

/-- The inner units cut out the diagonal of the diagonal. -/
theorem unitsCommutant_innerUnit :
    unitsCommutant (diagonalAlgebra ι (matrixAlgebra ι M₀)) (innerUnit ι) =
      diagonalAlgebra ι (diagonalAlgebra ι M₀) := by
  have hv := isIsometryFamily_summand ι (PiLp 2 fun _ : ι => H)
  have hu := isMatrixUnits_unit (isIsometryFamily_summand ι H)
  refine SetLike.ext fun T => ?_
  rw [mem_unitsCommutant_iff (isMatrixUnits_innerUnit ι), diagonalAlgebra,
    mem_diagonal_iff hv, diagonalAlgebra, mem_diagonal_iff hv]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hc⟩
    refine ⟨x, (mem_unitsCommutant_iff hu).2 ⟨hx, fun i j => diag_injective hv ?_⟩, rfl⟩
    rw [← diag_mul hv, ← diag_mul hv]
    exact hc i j
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, hc⟩ := (mem_unitsCommutant_iff hu).1 hx
    exact ⟨⟨x, hx, rfl⟩, fun i j => by rw [innerUnit, diag_mul hv, diag_mul hv, hc]⟩

/-- The inner units lie in the diagonal copy of the matrices. -/
theorem innerUnit_mem (i j : ι) :
    innerUnit ι i j ∈ diagonalAlgebra ι (matrixAlgebra ι M₀) :=
  (mem_diagonal_iff (isIsometryFamily_summand ι _)).2
    ⟨_, unit_mem_matrices (isIsometryFamily_summand ι H) M₀ i j, rfl⟩

/-- The diagonal of the diagonal lies in the diagonal of the matrices. -/
theorem diagonalAlgebra_le_diagonalAlgebra_matrixAlgebra :
    diagonalAlgebra ι (diagonalAlgebra ι M₀) ≤ diagonalAlgebra ι (matrixAlgebra ι M₀) := by
  rw [← unitsCommutant_innerUnit]
  exact unitsCommutant_le (isMatrixUnits_innerUnit ι)

/-- The index of the lower step of the chain. -/
theorem jonesIndex_diagonalAlgebra_diagonalAlgebra {M₀ : VonNeumannAlgebra H}
    (hM₀ : M₀.IsIIOneFactor) :
    VonNeumannAlgebra.jonesIndex (diagonalAlgebra ι (diagonalAlgebra ι M₀))
      (diagonalAlgebra ι (matrixAlgebra ι M₀)) = (Fintype.card ι : ℝ≥0∞) ^ 2 := by
  have h := jonesIndex_unitsCommutant (M := diagonalAlgebra ι (matrixAlgebra ι M₀))
    (isMatrixUnits_innerUnit ι) (innerUnit_mem ι M₀)
  rw [unitsCommutant_innerUnit] at h
  exact h (isIIOneFactor_diagonalAlgebra ι (isIIOneFactor_diagonalAlgebra ι hM₀)).2.2

/-- Three factors `N ⊆ P ⊆ M` of type II₁ with `[P : N] = 4` and `[M : P] = 4`. -/
theorem exists_chain_four_four :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N P M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ P.IsIIOneFactor ∧ M.IsIIOneFactor ∧
      N ≤ P ∧ P ≤ M ∧ VonNeumannAlgebra.jonesIndex N P = ENNReal.ofReal (2 ^ 2) ∧
      VonNeumannAlgebra.jonesIndex P M = ENNReal.ofReal (2 ^ 2) := by
  have h := GroupVonNeumann.isIIOneFactor_groupVN_perm_nat
  have h4 : ENNReal.ofReal ((2 : ℝ) ^ 2) = (Fintype.card (Fin 2) : ℝ≥0∞) ^ 2 := by
    rw [ENNReal.ofReal_pow zero_le_two, Fintype.card_fin]; norm_num
  have h1 := isIIOneFactor_matrixAlgebra (Fin 2) h
  exact ⟨_, _, _, _, _, _, _,
    isIIOneFactor_diagonalAlgebra (Fin 2) (isIIOneFactor_diagonalAlgebra (Fin 2) h),
    isIIOneFactor_diagonalAlgebra (Fin 2) h1, isIIOneFactor_matrixAlgebra (Fin 2) h1,
    diagonalAlgebra_le_diagonalAlgebra_matrixAlgebra (Fin 2) _,
    diagonalAlgebra_le_matrixAlgebra (Fin 2),
    (jonesIndex_diagonalAlgebra_diagonalAlgebra (Fin 2) h).trans h4.symm,
    (jonesIndex_diagonalAlgebra_matrixAlgebra (Fin 2) h1.2.2).trans h4.symm⟩

end MatrixAmplification

namespace Subfactor

open VonNeumannAlgebra

/-- A factor of type II₁ in a larger one with index `4`, with a Jones tower. -/
theorem exists_isJonesTower_four :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧ jonesIndex N M = ENNReal.ofReal (2 ^ 2) := by
  obtain ⟨H, _, _, _, N, P, M, hN, hP, -, hNP, -, hNP4, -⟩ :=
    MatrixAmplification.exists_chain_four_four
  obtain ⟨B, i₁, i₂, i₃, i₄, T, e, tr, hJ⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hN hP hNP (by rw [hNP4]; exact ENNReal.ofReal_ne_top)
  exact ⟨H, _, _, _, N, P, B, i₁, i₂, i₃, i₄, T, e, tr, hJ, hNP4⟩

/-- A chain with the indices `4` and `4`, with a Jones tower of the whole inclusion. -/
theorem exists_chain_isJonesTower :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N P M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧ P.IsIIOneFactor ∧ N ≤ P ∧ P ≤ M ∧
        jonesIndex N P = ENNReal.ofReal (2 ^ 2) ∧ jonesIndex P M = ENNReal.ofReal (2 ^ 2) := by
  obtain ⟨H, _, _, _, N, P, M, hN, hP, hM, hNP, hPM, h1, h2⟩ :=
    MatrixAmplification.exists_chain_four_four
  obtain ⟨τ, hτ⟩ := hM.2.2
  have hne : jonesIndex N M ≠ ⊤ := by
    rw [jonesIndex_mul_of_basis
      (fun _ _ _ _ hM' hle hτ' hne => exists_isQuasiBasis_of_jonesIndex_ne_top hM' hle hτ' hne)
      hN.1 hP.1 hM.1 hNP hPM hτ, h1, h2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨B, i₁, i₂, i₃, i₄, T, e, tr, hJ⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hN hM (hNP.trans hPM) hne
  exact ⟨H, _, _, _, N, P, M, B, i₁, i₂, i₃, i₄, T, e, tr, hJ, hP, hNP, hPM, h1, h2⟩

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- Adjoining an element of a subalgebra gives back the subalgebra. -/
theorem adjoin_union_singleton_of_mem {S : StarSubalgebra ℂ B} {x : B} (hx : x ∈ S) :
    StarAlgebra.adjoin ℂ ((S : Set B) ∪ {x}) = S :=
  le_antisymm
    (StarAlgebra.adjoin_le (Set.union_subset subset_rfl (Set.singleton_subset_iff.2 hx)))
    fun _ hy => StarAlgebra.subset_adjoin ℂ _ (Or.inl hy)

/-- In a Jones tower of index `4` a Jones projection lies outside the level below it and is
different from `1`, so consecutive levels differ. -/
theorem IsJonesTower.notMem_level_of_index_four {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} (h : IsJonesTower N M T e tr)
    (h4 : jonesIndex N M = ENNReal.ofReal (2 ^ 2)) (k : ℕ) :
    e (k + 1) ∉ T (k + 1) ∧ e (k + 1) ≠ 1 := by
  have key : e (k + 1) ∉ T (k + 1) := by
    intro hmem
    obtain ⟨r, hr, hre⟩ := h.isAlgebraic.exists_tau_pos
    have h1 := h.jonesIndex_eq
    rw [h4, hre, Complex.ofReal_re,
      ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (inv_pos.2 hr).le] at h1
    have h2 := h.isAlgebraic.markov k _ hmem
    rw [h.isAlgebraic.e_mul_self k, h.isAlgebraic.tr_e k, hre] at h2
    have h3 : r = r * r := by exact_mod_cast h2
    have h5 : r = 1 := mul_left_cancel₀ hr.ne' (by rw [mul_one, ← h3])
    rw [h5] at h1
    norm_num at h1
  exact ⟨key, fun h1 => key (h1 ▸ one_mem _)⟩

end Subfactor
