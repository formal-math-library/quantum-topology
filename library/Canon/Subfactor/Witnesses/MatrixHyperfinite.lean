import Canon.Subfactor.Witnesses.MatrixAmplification
import Canon.VonNeumann.Hyperfinite
import Canon.Lemmas.VonNeumann.WeakClosure

/-!
# Matrices over a hyperfinite von Neumann algebra

The `ι × ι` matrices over a hyperfinite von Neumann algebra `M₀` form a hyperfinite von Neumann
algebra: if `M₀` is the weak operator closure of the union of the finite-dimensional
`*`-algebras `A n`, the matrices over `M₀` are the weak operator closure of the union of the
algebras of the matrices with entries in `A n`.

* `MatrixAmplification.entryAlgebra hv A`: the operators all of whose matrix entries, with
  respect to an isometry family `v`, lie in the `*`-subalgebra `A`.
* `MatrixAmplification.isHyperfinite_matrices`, `MatrixAmplification.isHyperfinite_matrixAlgebra`:
  the matrices over a hyperfinite von Neumann algebra are hyperfinite.
-/

namespace MatrixAmplification

open ContinuousLinearMap

section Corner

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → H →L[ℂ] K}

omit [DecidableEq ι] [Fintype ι] in
/-- The matrix entries of a sum. -/
theorem entry_add (i j : ι) (S T : K →L[ℂ] K) :
    entry v i j (S + T) = entry v i j S + entry v i j T := by
  ext ξ
  rw [add_apply, entry_apply, entry_apply, entry_apply, add_apply, map_add]

omit [DecidableEq ι] [Fintype ι] in
/-- The matrix entries of a multiple. -/
theorem entry_smul (i j : ι) (c : ℂ) (T : K →L[ℂ] K) :
    entry v i j (c • T) = c • entry v i j T := by
  ext ξ
  rw [smul_apply, entry_apply, entry_apply, smul_apply, map_smul]

/-- The matrix entries of the identity. -/
theorem entry_one (hv : IsIsometryFamily v) (i j : ι) :
    entry v i j (1 : K →L[ℂ] K) = if i = j then 1 else 0 := by
  ext ξ
  rw [entry_apply, one_apply_eq_self, hv.adjoint_apply]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, one_apply_eq_self]
  · rw [if_neg hij, if_neg hij, zero_apply]

/-- The matrix entries of a product. -/
theorem entry_mul (hv : IsIsometryFamily v) (i j : ι) (S T : K →L[ℂ] K) :
    entry v i j (S * T) = ∑ l, entry v i l S * entry v l j T := by
  ext ξ
  rw [entry_apply, mul_apply_eq_comp, hv.apply_eq_sum_entry T j ξ, map_sum, map_sum, sum_apply]
  rfl

omit [DecidableEq ι] [Fintype ι] in
/-- The matrix entries of the adjoint. -/
theorem entry_star (i j : ι) (T : K →L[ℂ] K) :
    entry v i j (star T) = star (entry v j i T) := by
  unfold entry
  rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]

/-- The matrix entries of a matrix unit. -/
theorem entry_unit (hv : IsIsometryFamily v) (k l i j : ι) :
    entry v k l (unit v i j) = if k = i ∧ j = l then 1 else 0 := by
  ext ξ
  rw [entry_apply, unit_apply hv]
  by_cases hjl : j = l
  · by_cases hki : k = i
    · simp [hjl, hki, hv.adjoint_apply]
    · simp [hjl, hki, hv.adjoint_apply]
  · simp [hjl]

/-- The `*`-algebra of the operators on `K` all of whose matrix entries, with respect to an
isometry family, lie in the `*`-subalgebra `A`. -/
def entryAlgebra (hv : IsIsometryFamily v) (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (K →L[ℂ] K) where
  carrier := {T | ∀ i j, entry v i j T ∈ A}
  mul_mem' := by
    intro S T hS hT i j
    rw [entry_mul hv]
    exact sum_mem fun l _ => mul_mem (hS i l) (hT l j)
  add_mem' := by
    intro S T hS hT i j
    rw [entry_add]
    exact add_mem (hS i j) (hT i j)
  algebraMap_mem' := by
    intro c i j
    rw [Algebra.algebraMap_eq_smul_one, entry_smul, entry_one hv]
    split_ifs
    · rw [← Algebra.algebraMap_eq_smul_one]
      exact A.algebraMap_mem c
    · rw [smul_zero]
      exact zero_mem A
  star_mem' := by
    intro T hT i j
    rw [entry_star]
    exact star_mem (hT j i)

/-- Membership in `entryAlgebra`. -/
theorem mem_entryAlgebra_iff (hv : IsIsometryFamily v) {A : StarSubalgebra ℂ (H →L[ℂ] H)}
    {T : K →L[ℂ] K} : T ∈ entryAlgebra hv A ↔ ∀ i j, entry v i j T ∈ A :=
  Iff.rfl

/-- A larger algebra of entries gives a larger algebra of operators. -/
theorem entryAlgebra_mono (hv : IsIsometryFamily v) {A B : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : A ≤ B) : entryAlgebra hv A ≤ entryAlgebra hv B :=
  fun _ hT i j => h (hT i j)

/-- The operators with entries in a finite-dimensional algebra form a finite-dimensional
algebra. -/
theorem finiteDimensional_entryAlgebra (hv : IsIsometryFamily v)
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ A] :
    FiniteDimensional ℂ (entryAlgebra hv A) := by
  let φ : entryAlgebra hv A →ₗ[ℂ] (ι × ι → A) :=
    { toFun := fun T p => ⟨entry v p.1 p.2 T.1, T.2 p.1 p.2⟩
      map_add' := fun S T => funext fun p => Subtype.ext (entry_add p.1 p.2 S.1 T.1)
      map_smul' := fun c T => funext fun p => Subtype.ext (entry_smul p.1 p.2 c T.1) }
  refine FiniteDimensional.of_injective φ fun S T h => Subtype.ext (hv.ext fun j ξ => ?_)
  rw [hv.apply_eq_sum_entry S.1 j ξ, hv.apply_eq_sum_entry T.1 j ξ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : entry v i j S.1 = entry v i j T.1 :=
    congrArg Subtype.val (congrFun h (i, j))
  rw [h1]

variable {M₀ : VonNeumannAlgebra H}

/-- The matrices over a hyperfinite von Neumann algebra form a hyperfinite von Neumann algebra:
the matrices with entries in an increasing sequence of finite-dimensional `*`-algebras whose
union is dense in `M₀` form such a sequence for the matrices over `M₀`. -/
theorem isHyperfinite_matrices (hv : IsIsometryFamily v) [Nonempty ι] (hM₀ : M₀.IsHyperfiniteB) :
    (matrices v M₀).IsHyperfiniteB := by
  obtain ⟨A, hA, hfin, hcl⟩ := hM₀
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hB : Monotone fun n => entryAlgebra hv (A n) := fun m n hmn => entryAlgebra_mono hv (hA hmn)
  rw [WeakClosure.closure_image_iUnion A hA] at hcl
  have hM : (M₀ : Set (H →L[ℂ] H)) =
      Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) :=
    ContinuousLinearMapWOT.ofCLM_injective.image_injective hcl
  have hAM : ∀ n, ∀ a ∈ A n, a ∈ M₀ := fun n a ha => by
    have h1 : a ∈ (M₀ : Set (H →L[ℂ] H)) := by
      rw [hM]
      exact Set.subset_centralizer_centralizer (Set.mem_iUnion.2 ⟨n, ha⟩)
    exact h1
  refine ⟨fun n => entryAlgebra hv (A n), hB, fun n => finiteDimensional_entryAlgebra hv (A n), ?_⟩
  rw [WeakClosure.closure_image_iUnion (fun n => entryAlgebra hv (A n)) hB]
  congr 1
  ext T
  constructor
  · intro hT
    rw [Set.mem_centralizer_iff]
    intro S hS
    rw [Set.mem_centralizer_iff] at hS
    have hunit : ∀ i j, unit v i j * S = S * unit v i j := fun i j =>
      hS _ (Set.mem_iUnion.2 ⟨0, fun k l => by
        rw [entry_unit hv]
        split_ifs
        · exact one_mem _
        · exact zero_mem _⟩)
    have hSd := eq_diag_of_comm hv i₀ hunit
    have hs : entry v i₀ i₀ S ∈ M₀.commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro g hg
      have hg' : g ∈ Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) := by
        rw [← hM]
        exact hg
      refine (Set.mem_centralizer_iff.1 hg' _ (Set.mem_centralizer_iff.2 fun a ha => ?_)).symm
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
      have h1 := hS (diag v a) (Set.mem_iUnion.2 ⟨n, fun k l => by
        rw [entry_diag hv]
        split_ifs
        · exact hn
        · exact zero_mem _⟩)
      rw [hSd, diag_mul hv, diag_mul hv] at h1
      exact diag_injective hv h1
    have h2 := (VonNeumannAlgebra.mem_ofCommutant.1 hT) (diag v (entry v i₀ i₀ S))
      ⟨_, hs, rfl⟩
    rw [hSd]
    exact h2.1
  · intro hT
    show T ∈ matrices v M₀
    unfold matrices
    rw [VonNeumannAlgebra.mem_ofCommutant_of_star_mem]
    · rintro g ⟨y, hy, rfl⟩
      refine Set.mem_centralizer_iff.1 hT _ (Set.mem_centralizer_iff.2 fun R hR => ?_)
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hR
      have hR' : R ∈ matrices v M₀ := (mem_matrices_iff hv).2 fun i j => hAM n _ (hn i j)
      exact ((VonNeumannAlgebra.mem_ofCommutant.1 hR') (diag v y) ⟨y, hy, rfl⟩).1.symm
    · rintro g ⟨y, hy, rfl⟩
      exact ⟨star y, star_mem hy, (star_diag y).symm⟩

end Corner

section Concrete

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M₀ : VonNeumannAlgebra H}

/-- The `ι × ι` matrices over a hyperfinite von Neumann algebra are hyperfinite. -/
theorem isHyperfinite_matrixAlgebra [Nonempty ι] (hM₀ : M₀.IsHyperfiniteB) :
    (matrixAlgebra ι M₀).IsHyperfiniteB :=
  isHyperfinite_matrices (isIsometryFamily_summand ι H) hM₀

end Concrete

end MatrixAmplification
