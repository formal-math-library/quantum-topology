import Canon.Subfactor.Witnesses.MatrixHyperfinite

/-!
# The diagonal copy of a hyperfinite von Neumann algebra

The diagonal copy of a hyperfinite von Neumann algebra `M₀` in the matrices over it is
hyperfinite: if `M₀` is the weak operator closure of the union of the finite-dimensional
`*`-algebras `A n`, its diagonal copy is the weak operator closure of the union of the algebras
of the diagonal operators with entry in `A n`.

* `MatrixAmplification.diagAlgebra hv A`: the diagonal operators, with respect to an isometry
  family `v`, whose entry lies in the `*`-subalgebra `A`.
* `MatrixAmplification.isHyperfinite_diagonal`,
  `MatrixAmplification.isHyperfinite_diagonalAlgebra`: the diagonal copy of a hyperfinite von
  Neumann algebra is hyperfinite.
-/

namespace MatrixAmplification

open ContinuousLinearMap

section Corner

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → H →L[ℂ] K}

/-- The `*`-algebra of the diagonal operators on `K` whose entry, with respect to an isometry
family, lies in the `*`-subalgebra `A`. -/
def diagAlgebra (hv : IsIsometryFamily v) (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (K →L[ℂ] K) where
  carrier := {T | ∃ a ∈ A, T = diag v a}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, diag_mul hv a b⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, (diag_add hv a b).symm⟩
  algebraMap_mem' := by
    intro c
    refine ⟨algebraMap ℂ _ c, A.algebraMap_mem c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, diag_smul hv, diag_one hv]
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, star_mem ha, star_diag a⟩

/-- A larger algebra of entries gives a larger algebra of diagonal operators. -/
theorem diagAlgebra_mono (hv : IsIsometryFamily v) {A B : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : A ≤ B) : diagAlgebra hv A ≤ diagAlgebra hv B := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, h ha, rfl⟩

/-- The diagonal operators with entry in a finite-dimensional algebra form a finite-dimensional
algebra. -/
theorem finiteDimensional_diagAlgebra (hv : IsIsometryFamily v)
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ A] :
    FiniteDimensional ℂ (diagAlgebra hv A) := by
  let φ : A →ₗ[ℂ] diagAlgebra hv A :=
    { toFun := fun a => ⟨diag v a.1, a.1, a.2, rfl⟩
      map_add' := fun a b => Subtype.ext (diag_add hv a.1 b.1)
      map_smul' := fun c a => Subtype.ext (diag_smul hv c a.1) }
  refine Module.Finite.of_surjective φ ?_
  rintro ⟨_, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

variable {M₀ : VonNeumannAlgebra H}

/-- The diagonal copy of a hyperfinite von Neumann algebra is hyperfinite: the diagonal operators
with entry in an increasing sequence of finite-dimensional `*`-algebras whose union is dense in
`M₀` form such a sequence for the diagonal copy of `M₀`. -/
theorem isHyperfinite_diagonal (hv : IsIsometryFamily v) [Nonempty ι] (hM₀ : M₀.IsHyperfiniteB) :
    (diagonal v M₀).IsHyperfiniteB := by
  obtain ⟨A, hA, hfin, hcl⟩ := hM₀
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hB : Monotone fun n => diagAlgebra hv (A n) := fun m n hmn => diagAlgebra_mono hv (hA hmn)
  rw [WeakClosure.closure_image_iUnion A hA] at hcl
  have hM : (M₀ : Set (H →L[ℂ] H)) =
      Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) :=
    ContinuousLinearMapWOT.ofCLM_injective.image_injective hcl
  have hleft : ∀ (i j : ι) (a : H →L[ℂ] H) (S : K →L[ℂ] K),
      entry v i j (diag v a * S) = a * entry v i j S := by
    intro i j a S
    ext ξ
    rw [entry_apply, mul_apply_eq_comp, adjoint_diag_apply hv]
    rfl
  have hright : ∀ (i j : ι) (S : K →L[ℂ] K) (a : H →L[ℂ] H),
      entry v i j (S * diag v a) = entry v i j S * a := by
    intro i j S a
    ext ξ
    rw [entry_apply, mul_apply_eq_comp, diag_apply hv]
    rfl
  refine ⟨fun n => diagAlgebra hv (A n), hB, fun n => finiteDimensional_diagAlgebra hv (A n), ?_⟩
  rw [WeakClosure.closure_image_iUnion (fun n => diagAlgebra hv (A n)) hB]
  congr 1
  ext T
  constructor
  · intro hT
    obtain ⟨x, hx, rfl⟩ := (mem_diagonal_iff hv).1 hT
    have hx' : x ∈ Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) := by
      rw [← hM]
      exact hx
    rw [Set.mem_centralizer_iff]
    intro S hS
    rw [Set.mem_centralizer_iff] at hS
    have hent : ∀ i j, entry v i j S ∈ Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H))) := by
      intro i j
      rw [Set.mem_centralizer_iff]
      intro a ha
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
      have h1 := hS (diag v a) (Set.mem_iUnion.2 ⟨n, a, hn, rfl⟩)
      rw [← hleft, ← hright, h1]
    refine hv.ext fun j ξ => ?_
    rw [hv.apply_eq_sum_entry (S * diag v x) j ξ, hv.apply_eq_sum_entry (diag v x * S) j ξ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hright, hleft, Set.mem_centralizer_iff.1 hx' _ (hent i j)]
  · intro hT
    rw [Set.mem_centralizer_iff] at hT
    have hunit : ∀ i j, unit v i j * T = T * unit v i j := fun i j =>
      hT _ (Set.mem_centralizer_iff.2 fun R hR => by
        obtain ⟨n, a, -, rfl⟩ := Set.mem_iUnion.1 hR
        exact (unit_mul_diag hv i j a).symm)
    have hTd := eq_diag_of_comm hv i₀ hunit
    refine (mem_diagonal_iff hv).2 ⟨entry v i₀ i₀ T, ?_, hTd⟩
    have hmem : entry v i₀ i₀ T ∈
        Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) := by
      rw [Set.mem_centralizer_iff]
      intro y hy
      have h1 : diag v y * diag v (entry v i₀ i₀ T) = diag v (entry v i₀ i₀ T) * diag v y := by
        rw [← hTd]
        refine hT (diag v y) (Set.mem_centralizer_iff.2 fun R hR => ?_)
        obtain ⟨n, a, ha, rfl⟩ := Set.mem_iUnion.1 hR
        rw [diag_mul hv, diag_mul hv, Set.mem_centralizer_iff.1 hy a (Set.mem_iUnion.2 ⟨n, ha⟩)]
      rw [diag_mul hv, diag_mul hv] at h1
      exact diag_injective hv h1
    have hmem' : entry v i₀ i₀ T ∈ (M₀ : Set (H →L[ℂ] H)) := by
      rw [hM]
      exact hmem
    exact hmem'

end Corner

section Concrete

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M₀ : VonNeumannAlgebra H}

/-- The diagonal copy of a hyperfinite von Neumann algebra in the `ι × ι` matrices over it is
hyperfinite. -/
theorem isHyperfinite_diagonalAlgebra [Nonempty ι] (hM₀ : M₀.IsHyperfiniteB) :
    (diagonalAlgebra ι M₀).IsHyperfiniteB :=
  isHyperfinite_diagonal (isIsometryFamily_summand ι H) hM₀

end Concrete

end MatrixAmplification
