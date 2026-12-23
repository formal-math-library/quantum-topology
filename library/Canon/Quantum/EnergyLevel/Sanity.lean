import Canon.Quantum.EnergyLevel
import Canon.Quantum.GroundSpace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tests for the energy levels

The levels increase, they are the eigenvalues with their multiplicities, and these two properties
determine them; the level `i` is at most `μ` exactly when more than `i` levels, counted with
multiplicity, are. The values on diagonal operators, on a scalar and on an operator that is not
Hermitian are computed; the lowest level is the ground energy, taken as often as the dimension of
the ground space, and the list is the one of Mathlib for Hermitian matrices in reverse order.
-/

namespace Quantum.EnergyLevelTest

variable {ι : Type*} [Fintype ι] {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}

/-- The levels are listed in increasing order. -/
theorem energyLevel_monotone (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    Monotone (energyLevel H) := by
  intro i j hij
  unfold energyLevel
  split
  · next h => exact h.isSymmetric.eigenvalues_antitone _ (Fin.rev_le_rev.mpr hij)
  · exact le_rfl

/-- The number of levels equal to `μ` is the dimension of the eigenspace of `μ`. -/
theorem card_energyLevel_eq (hH : IsSelfAdjoint H) (μ : ℝ) :
    (Finset.univ.filter fun i => energyLevel H i = μ).card =
      Module.finrank ℂ (Module.End.eigenspace H.toLinearMap (μ : ℂ)) := by
  rw [← hH.isSymmetric.card_filter_eigenvalues_eq finrank_euclideanSpace (μ : ℂ)]
  refine Finset.card_equiv Fin.revPerm fun i => ?_
  simp [energyLevel, hH]

/-- An increasing list with the multiplicities of the eigenspaces is the list of the levels. -/
theorem energyLevel_eq_of_monotone (hH : IsSelfAdjoint H) (f : Fin (Fintype.card ι) → ℝ)
    (hf : Monotone f) (hcard : ∀ μ : ℝ, (Finset.univ.filter fun i => f i = μ).card =
      Module.finrank ℂ (Module.End.eigenspace H.toLinearMap (μ : ℂ))) :
    energyLevel H = f := by
  classical
  let e (μ : ℝ) : {i // energyLevel H i = μ} ≃ {i // f i = μ} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, card_energyLevel_eq hH, hcard])
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := Equiv.ofFiberEquiv e
  have hσ : f ∘ σ = energyLevel H := funext (Equiv.ofFiberEquiv_map e)
  have := Tuple.unique_monotone (f := f) (σ := σ) (τ := 1)
    (hσ ▸ energyLevel_monotone H) (by simpa using hf)
  rw [← hσ, this]
  rfl

/-- The eigenspace of a real diagonal operator has the dimension of the number of entries equal to
the eigenvalue. -/
theorem finrank_eigenspace_diagonal [DecidableEq ι] (a : ι → ℝ) (μ : ℝ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun i => (a i : ℂ))).toLinearMap (μ : ℂ)) =
      (Finset.univ.filter fun i => a i = μ).card := by
  classical
  have mem : ∀ v, v ∈ Module.End.eigenspace (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun i => (a i : ℂ))).toLinearMap (μ : ℂ) ↔
      ∀ i, a i ≠ μ → v.ofLp i = 0 := fun v => by
    rw [Module.End.mem_eigenspace_iff, PiLp.ext_iff]
    refine forall_congr' fun i => ?_
    simp [Matrix.mulVec_diagonal, eq_comm, or_iff_not_imp_left]
  let e : Module.End.eigenspace (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun i => (a i : ℂ))).toLinearMap (μ : ℂ) ≃ₗ[ℂ]
      ({i // a i = μ} → ℂ) :=
    { toFun := fun v i => (v : EuclideanSpace ℂ ι).ofLp i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨WithLp.toLp 2 fun i => if h : a i = μ then w ⟨i, h⟩ else 0,
        (mem _).mpr fun i hi => by simp [hi]⟩
      left_inv := fun v => Subtype.ext <| PiLp.ext fun i => by
        by_cases h : a i = μ
        · simp [h]
        · simpa [h] using ((mem v).mp v.2 i h).symm
      right_inv := fun w => funext fun i => by simp [i.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

/-- A real diagonal operator is Hermitian. -/
theorem isSelfAdjoint_diagonal [DecidableEq ι] (a : ι → ℝ) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i => (a i : ℂ))) := by
  refine IsSelfAdjoint.map ?_ _
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

/-- A diagonal operator with entries `1, 0, 1` has the levels `0, 1, 1`. -/
theorem energyLevel_diagonal_three :
    (fun i : Fin 3 => energyLevel (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun i : Fin 3 => ((![1, 0, 1] : Fin 3 → ℝ) i : ℂ)))
        (i.cast (Fintype.card_fin 3).symm)) = ![0, 1, 1] := by
  rw [energyLevel_eq_of_monotone (isSelfAdjoint_diagonal _)
    (fun i => (![0, 1, 1] : Fin 3 → ℝ) (i.cast (Fintype.card_fin 3))) ?_ ?_]
  · rfl
  · intro i j hij
    have key : Monotone (![0, 1, 1] : Fin 3 → ℝ) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    exact key (by simpa using hij)
  · intro μ
    rw [finrank_eigenspace_diagonal]
    refine Finset.card_equiv ((finCongr (Fintype.card_fin 3)).trans (Equiv.swap 0 1)) fun i => ?_
    revert i
    rw [(finCongr (Fintype.card_fin 3)).forall_congr_left]
    intro i
    fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]

/-- All levels of a scalar operator are equal to the scalar. -/
theorem energyLevel_scalar [DecidableEq ι] (c : ℝ) (i : Fin (Fintype.card ι)) :
    energyLevel (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun _ : ι => (c : ℂ))) i = c := by
  rw [energyLevel_eq_of_monotone (isSelfAdjoint_diagonal fun _ : ι => c) (fun _ => c)
    monotone_const fun μ => by
      rw [finrank_eigenspace_diagonal]
      by_cases h : c = μ <;> simp [h]]

/-- An operator that is not Hermitian has all levels `0`: here `i` times the identity. -/
theorem energyLevel_I (i : Fin (Fintype.card (Fin 2))) :
    energyLevel (Complex.I • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) i =
      0 := by
  unfold energyLevel
  rw [dif_neg]
  · rfl
  · intro h
    have := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
      (T (EuclideanSpace.single 0 1)).ofLp 0) h.star_eq
    norm_num [star_smul, Complex.ext_iff] at this

/-- The eigenvalues are the values of the levels. -/
theorem exists_energyLevel_eq_iff (hH : IsSelfAdjoint H) (μ : ℝ) :
    (∃ i, energyLevel H i = μ) ↔ Module.End.HasEigenvalue H.toLinearMap (μ : ℂ) := by
  rw [Module.End.hasEigenvalue_iff, ← Submodule.one_le_finrank_iff, ← card_energyLevel_eq hH,
    Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff]
  simp

/-- The lowest level of a Hermitian operator is the ground energy. -/
theorem energyLevel_eq_groundEnergy (hH : IsSelfAdjoint H) (i : Fin (Fintype.card ι))
    (hi : (i : ℕ) = 0) : energyLevel H i = groundEnergy H := by
  have hset : {μ : ℝ | Module.End.HasEigenvalue H.toLinearMap (μ : ℂ)} =
      Set.range (energyLevel H) := by
    ext μ
    exact (exists_energyLevel_eq_iff hH μ).symm
  have hleast : IsLeast (Set.range (energyLevel H)) (energyLevel H i) :=
    ⟨⟨i, rfl⟩, by
      rintro _ ⟨j, rfl⟩
      exact energyLevel_monotone H (Fin.le_def.mpr (by omega))⟩
  rw [groundEnergy]
  exact (hset ▸ hleast.csInf_eq).symm

/-- The level `i` is the `(i + 1)`-th smallest eigenvalue, multiplicities counted: it is at most `μ`
exactly when the eigenspaces of the eigenvalues up to `μ` give more than `i` levels. -/
theorem energyLevel_le_iff (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (i : Fin (Fintype.card ι)) (μ : ℝ) :
    energyLevel H i ≤ μ ↔ (i : ℕ) < (Finset.univ.filter fun j => energyLevel H j ≤ μ).card := by
  constructor
  · intro h
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j => energyLevel H j ≤ μ := fun j hj =>
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, (energyLevel_monotone H (Finset.mem_Iic.mp hj)).trans h⟩
    simpa [Fin.card_Iic] using Finset.card_le_card hsub
  · intro h
    by_contra hi
    have hsub : (Finset.univ.filter fun j => energyLevel H j ≤ μ) ⊆ Finset.Iio i := fun j hj =>
      Finset.mem_Iio.mpr (lt_of_not_ge fun hij =>
        hi ((energyLevel_monotone H hij).trans (Finset.mem_filter.mp hj).2))
    have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)
    omega

/-- With `g` the dimension of the ground space, the `g`-th smallest eigenvalue is still the ground
energy and the next one is larger. -/
theorem energyLevel_eq_groundEnergy_iff (hH : IsSelfAdjoint H) (i : Fin (Fintype.card ι)) :
    energyLevel H i = groundEnergy H ↔ (i : ℕ) < Module.finrank ℂ (groundSpace H) := by
  have h0 : ∀ j, groundEnergy H ≤ energyLevel H j := fun j =>
    energyLevel_eq_groundEnergy hH ⟨0, j.pos⟩ rfl ▸
      energyLevel_monotone H (Fin.le_def.mpr (Nat.zero_le _))
  rw [groundSpace, if_pos hH, ← card_energyLevel_eq hH, (h0 i).ge_iff_eq'.symm, energyLevel_le_iff]
  refine iff_of_eq (congrArg _ (congrArg _ (Finset.filter_congr fun j _ => ?_)))
  exact (h0 j).ge_iff_eq'

/-- The list is Mathlib's list of the eigenvalues of a Hermitian matrix, read backwards. -/
theorem energyLevel_eq_eigenvalues₀ [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : M.IsHermitian)
    (i : Fin (Fintype.card ι)) :
    energyLevel (Matrix.toEuclideanCLM (𝕜 := ℂ) M) i = hM.eigenvalues₀ i.rev := by
  have h : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) M) :=
    IsSelfAdjoint.map hM.isSelfAdjoint _
  simp [energyLevel, h, Matrix.IsHermitian.eigenvalues₀]
  rfl

end Quantum.EnergyLevelTest
