import Canon.Quantum.GroundSpace
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Hamiltonian
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.PauliString
import Canon.Quantum.Pauli.Sanity
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Tests for the ground space of a Hamiltonian

* Hermitian operators on `ℂ^ι`: their eigenvalues are real, there is a least one when `ι` is not
  empty, the ground space is its eigenspace, ground states exist, and they are exactly the
  vectors of least energy (the variational principle). Excited states are orthogonal to the
  ground states, and the span of the eigenspaces of the higher eigenvalues is a complement of
  the ground space.
* Operators that are not Hermitian have the zero ground space: the nilpotent Jordan block, whose
  least real eigenvalue has an eigenvector, the normal operator with the eigenvalues `0` and `i`,
  and multiplication by `i`.
* Many-body quantum systems `(L, b, H)`: the coordinates of the basis `b` carry the ground state
  manifold of the system onto the ground space of the operator of the matrix `H` on `ℂ^ι`, and
  every ground space of a Hermitian operator on `ℂ^ι` arises in this way.
* Diagonal Hamiltonians: the ground energy is the least diagonal entry and the ground states are
  the vectors supported on the basis vectors of least energy; a two-level system with energies
  `1` and `2`.
* Hamiltonians `-A` with `A` Hermitian and `A * A = 1`; fields along `x` and `z` on one qubit of
  a register and the ferromagnetic Ising bond `-σᶻ σᶻ`, whose ground space on two qubits is
  spanned by `|00⟩` and `|11⟩`.
* The spin-`1/2` Heisenberg Hamiltonian `J ∑ (σˣ σˣ + σʸ σʸ + σᶻ σᶻ)`: on a single bond with
  `J > 0` the ground energy is `-3 J` and the ground states are the singlets of the two qubits,
  on two qubits the line of `|01⟩ - |10⟩`; the aligned state `|0…0⟩` is not a ground state for
  `J > 0` and is one for `J < 0`; on the kagome lattice on the torus there are ground states.
* Sums of positive semi-definite operators, in particular of orthogonal projections, with a
  common non-zero null vector: the ground states are the common null vectors.
* Invariance under a unitary change of basis; a unitary symmetry of the Hamiltonian preserves
  the ground space, and a Hermitian symmetry decomposes it into its eigenspaces.
* Independent modes with energies `εₖ ≥ 0`: the ground states of the Hamiltonian
  `∑ εₖ (nₖ - 1/2)` are its eigenvectors of eigenvalue `-(1/2) ∑ εₖ`, and the vacuum is one; for
  `εₖ > 0` they are the states annihilated by all the occupation numbers `nₖ`.
* Sums of commuting orthogonal projections: the energy levels are natural numbers, so there is
  a gap of at least `1` above the ground energy.
* Quadratic Hamiltonians `(i / 4) ∑ Aⱼₖ cⱼ cₖ` of Majorana operators: with `B` the square root of
  `-1` belonging to `A`, the ground states are the vectors killed by the operators
  `∑ⱼ Pⱼₖ cⱼ` with `P = (1 - i B) / 2`; on one qubit this is the line of `|0⟩`.
* Adding a real constant to the Hamiltonian does not change the ground states; for a real
  multiple of the identity every state is a ground state.
-/

namespace Quantum

namespace GroundSpaceTest

open Module.End

/-! ### Hermitian operators -/

section Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The energy `⟪ψ, T ψ⟫` of a vector for a symmetric operator `T` on a finite-dimensional space,
in an orthonormal basis `b i` of eigenvectors of `T` with eigenvalues `μ i`: it is the sum of the
`μ i * ‖⟪b i, ψ⟫‖ ^ 2`. -/
theorem re_inner_apply_eq_sum (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (ψ : E) :
    (inner ℂ ψ (T ψ)).re =
      ∑ i, hT.eigenvalues rfl i * ‖inner ℂ (hT.eigenvectorBasis rfl i) ψ‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis rfl).sum_inner_mul_inner ψ (T ψ), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hT (hT.eigenvectorBasis rfl i) ψ, hT.apply_eigenvectorBasis, inner_smul_left,
    RCLike.conj_ofReal, ← inner_conj_symm ψ, mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow]
  exact Complex.re_ofReal_mul _ _

/-- The set of real eigenvalues of an operator on a finite-dimensional space is finite. -/
theorem finite_real_eigenvalues (T : E →ₗ[ℂ] E) :
    {μ : ℝ | HasEigenvalue T (μ : ℂ)}.Finite :=
  (finite_hasEigenvalue T).preimage Complex.ofReal_injective.injOn

variable [CompleteSpace E]

omit [FiniteDimensional ℂ E] in
/-- Every eigenvalue of a Hermitian operator is real: the infimum of its real eigenvalues is
taken over all its eigenvalues. -/
theorem ofReal_re_eq_of_hasEigenvalue (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) {μ : ℂ}
    (hμ : HasEigenvalue (H : E →ₗ[ℂ] E) μ) : ((μ.re : ℝ) : ℂ) = μ :=
  Complex.conj_eq_iff_re.mp (hH.isSymmetric.conj_eigenvalue_eq_self hμ)

/-- The ground energy of a Hermitian operator on a non-zero finite-dimensional Hilbert space is
its least eigenvalue. -/
theorem isLeast_groundEnergy [Nontrivial E] (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) :
    IsLeast {μ : ℝ | HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)} (groundEnergy H) := by
  have hne : {μ : ℝ | HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)}.Nonempty :=
    ⟨_, hH.isSymmetric.hasEigenvalue_eigenvalues rfl ⟨0, Module.finrank_pos⟩⟩
  exact ⟨hne.csInf_mem (finite_real_eigenvalues _),
    fun μ hμ => csInf_le (finite_real_eigenvalues _).bddBelow hμ⟩

/-- The ground energy of a Hermitian operator on a finite-dimensional Hilbert space is at most
the real part of each of its eigenvalues, real by `ofReal_re_eq_of_hasEigenvalue`. -/
theorem groundEnergy_le_re (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) {μ : ℂ}
    (hμ : HasEigenvalue (H : E →ₗ[ℂ] E) μ) : groundEnergy H ≤ μ.re := by
  refine csInf_le (finite_real_eigenvalues _).bddBelow ?_
  rw [Set.mem_ofPred_eq, ofReal_re_eq_of_hasEigenvalue H hH hμ]
  exact hμ

/-- The variational principle: for a Hermitian operator `H` on a finite-dimensional Hilbert
space, the energy `⟪ψ, H ψ⟫` of every vector is at least the ground energy times `‖ψ‖ ^ 2`. -/
theorem groundEnergy_mul_norm_sq_le (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ : E) :
    groundEnergy H * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (H ψ)).re := by
  have h := re_inner_apply_eq_sum (H : E →ₗ[ℂ] E) hH.isSymmetric ψ
  rw [ContinuousLinearMap.coe_coe] at h
  rw [h, ← (hH.isSymmetric.eigenvectorBasis rfl).sum_sq_norm_inner_right ψ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact csInf_le (finite_real_eigenvalues _).bddBelow
    (hH.isSymmetric.hasEigenvalue_eigenvalues rfl i)

/-- For a Hermitian operator `H` on a finite-dimensional Hilbert space, a vector whose energy
`⟪ψ, H ψ⟫` is the ground energy times `‖ψ‖ ^ 2` is an eigenvector for the ground energy, or
zero. -/
theorem apply_eq_groundEnergy_smul_of_re_inner_eq (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ : E)
    (hψ : (inner ℂ ψ (H ψ)).re = groundEnergy H * ‖ψ‖ ^ 2) : H ψ = (groundEnergy H : ℂ) • ψ := by
  have hT := hH.isSymmetric
  have h := re_inner_apply_eq_sum (H : E →ₗ[ℂ] E) hT ψ
  rw [ContinuousLinearMap.coe_coe, hψ, ← (hT.eigenvectorBasis rfl).sum_sq_norm_inner_right ψ,
    Finset.mul_sum] at h
  have hnn : ∀ i ∈ Finset.univ,
      0 ≤ hT.eigenvalues rfl i * ‖inner ℂ (hT.eigenvectorBasis rfl i) ψ‖ ^ 2 -
        groundEnergy H * ‖inner ℂ (hT.eigenvectorBasis rfl i) ψ‖ ^ 2 := by
    intro i _
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (csInf_le (finite_real_eigenvalues _).bddBelow
      (hT.hasEigenvalue_eigenvalues rfl i))) (by positivity)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by
    rw [Finset.sum_sub_distrib, h, sub_self])
  conv_lhs => rw [← (hT.eigenvectorBasis rfl).sum_repr' ψ]
  conv_rhs => rw [← (hT.eigenvectorBasis rfl).sum_repr' ψ]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hz i (Finset.mem_univ i)
  rw [← sub_mul, mul_eq_zero] at hi
  have hb := hT.apply_eigenvectorBasis rfl i
  rw [ContinuousLinearMap.coe_coe] at hb
  rw [map_smul, hb, smul_comm]
  rcases hi with hi | hi
  · rw [sub_eq_zero.mp hi]
    rfl
  · have hc : inner ℂ (hT.eigenvectorBasis rfl i) ψ = 0 := by
      simpa using hi
    rw [hc, zero_smul, smul_zero, smul_zero]

end Energy

section Hermitian

variable {ι : Type*} [Fintype ι]

/-- When a Hermitian operator `H` on `ℂ^ι` has a smallest real eigenvalue `λ₀`, the ground space
of `H` is the eigenspace of `H` for `λ₀`. -/
theorem groundSpace_eq_eigenspace_of_isLeast (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hH : IsSelfAdjoint H) (μ₀ : ℝ)
    (h : IsLeast {μ : ℝ | HasEigenvalue
      (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ)} μ₀) :
    groundSpace H = eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ₀ : ℂ) :=
  groundSpace_eq_of_isLeast H hH μ₀ h

/-- A Hermitian operator on `ℂ^ι`, for a non-empty set `ι` of configurations, has a smallest
eigenvalue, and its ground space is the eigenspace of that eigenvalue. -/
theorem exists_isLeast_and_groundSpace_eq [Nonempty ι]
    (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hH : IsSelfAdjoint H) :
    ∃ μ₀ : ℝ, IsLeast {μ : ℝ | HasEigenvalue
        (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ)} μ₀ ∧
      groundSpace H = eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ₀ : ℂ) :=
  ⟨groundEnergy H, isLeast_groundEnergy H hH, groundSpace_eq_eigenspace hH⟩

/-- A Hermitian operator on `ℂ^ι`, for a non-empty set `ι` of configurations, has a non-zero
ground state. -/
theorem groundSpace_ne_bot [Nonempty ι] (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hH : IsSelfAdjoint H) : groundSpace H ≠ ⊥ := by
  rw [groundSpace_eq_eigenspace hH]
  exact (isLeast_groundEnergy H hH).1

/-- The ground states of a Hermitian operator `H` on `ℂ^ι` are exactly the vectors of least
energy: those with `⟪ψ, H ψ⟫` equal to the ground energy times `‖ψ‖ ^ 2`. -/
theorem mem_groundSpace_iff_re_inner_eq (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hH : IsSelfAdjoint H) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ groundSpace H ↔ (inner ℂ ψ (H ψ)).re = groundEnergy H * ‖ψ‖ ^ 2 := by
  rw [mem_groundSpace_iff hH]
  constructor
  · intro h
    rw [h, inner_smul_right, Complex.re_ofReal_mul]
    exact congrArg (groundEnergy H * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) ψ)
  · exact apply_eq_groundEnergy_smul_of_re_inner_eq H hH ψ

/-- Excited states are orthogonal to the ground states: an eigenvector of a Hermitian operator
on `ℂ^ι` for a real eigenvalue other than the ground energy is orthogonal to every ground
state. -/
theorem inner_eq_zero_of_mem_groundSpace (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hH : IsSelfAdjoint H) {μ : ℝ} (hμ : μ ≠ groundEnergy H) {φ ψ : EuclideanSpace ℂ ι}
    (hφ : H φ = (μ : ℂ) • φ) (hψ : ψ ∈ groundSpace H) : inner ℂ ψ φ = 0 := by
  have h0 : H ψ = (groundEnergy H : ℂ) • ψ := apply_eq_smul_of_mem_groundSpace hψ
  have h1 : inner ℂ (H ψ) φ = inner ℂ ψ (H φ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hH.adjoint_eq]
  rw [h0, hφ, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
  have h2 : ((groundEnergy H : ℂ) - (μ : ℂ)) * inner ℂ ψ φ = 0 := by rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (Complex.ofReal_injective (sub_eq_zero.mp h3)).symm hμ
  · exact h3

/-- The ground state manifold and the excited states: for a Hermitian operator `H` on `ℂ^ι`, the
span of the eigenspaces of the eigenvalues above the ground energy is a complement of the ground
space. -/
theorem isCompl_groundSpace_iSup_eigenspace (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hH : IsSelfAdjoint H) :
    IsCompl (groundSpace H)
      (⨆ (μ : ℝ) (_ : groundEnergy H < μ),
        eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ)) := by
  have hT := hH.isSymmetric
  refine ⟨?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rw [Submodule.disjoint_def]
    intro ψ hψ hψ'
    have horth : ∀ φ ∈ (⨆ (μ : ℝ) (_ : groundEnergy H < μ),
        eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ)),
        inner ℂ ψ φ = 0 := by
      intro φ hφ
      refine Submodule.iSup_induction _ (motive := fun φ => inner ℂ ψ φ = 0) hφ ?_ ?_ ?_
      · intro μ φ hφ
        refine Submodule.iSup_induction _ (motive := fun φ => inner ℂ ψ φ = 0) hφ ?_ ?_ ?_
        · intro hμ φ hφ
          exact inner_eq_zero_of_mem_groundSpace H hH hμ.ne' (mem_eigenspace_iff.mp hφ) hψ
        · exact inner_zero_right _
        · intro φ₁ φ₂ h₁ h₂
          rw [inner_add_right, h₁, h₂, add_zero]
      · exact inner_zero_right _
      · intro φ₁ φ₂ h₁ h₂
        rw [inner_add_right, h₁, h₂, add_zero]
    exact inner_self_eq_zero.mp (horth ψ hψ')
  · have htop : (⨆ μ : ℂ, eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) μ) = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp hT.orthogonalComplement_iSup_eigenspaces_eq_bot
    rw [← htop]
    refine iSup_le fun μ => ?_
    by_cases hμ : HasEigenvalue (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) μ
    · have hre := ofReal_re_eq_of_hasEigenvalue H hH hμ
      rcases (groundEnergy_le_re H hH hμ).eq_or_lt with h | h
      · refine le_sup_of_le_left ?_
        rw [groundSpace_eq_eigenspace hH, h, hre]
      · refine le_sup_of_le_right ?_
        rw [← hre]
        exact le_iSup₂_of_le μ.re h le_rfl
    · have h0 : eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) μ = ⊥ :=
        not_not.mp hμ
      rw [h0]
      exact bot_le

end Hermitian

/-! ### Operators that are not Hermitian -/

section NotHermitian

/-- The nilpotent Jordan block of size two is not Hermitian. -/
theorem not_isSelfAdjoint_jordan :
    ¬ IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 0, 0]) := by
  intro h
  rw [IsSelfAdjoint, ← map_star] at h
  have h1 := congrFun (congrFun (Matrix.toEuclideanCLM.injective h) 0) 1
  simp at h1

/-- The nilpotent Jordan block of size two has ground energy `0`, its only eigenvalue. -/
theorem groundEnergy_jordan :
    groundEnergy (Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 0, 0]) = 0 := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine hasEigenvalue_of_hasEigenvector (x := EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      ⟨mem_eigenspace_iff.mpr ?_, by simp⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · intro μ hμ
    obtain ⟨ψ, hψ⟩ := hμ.exists_hasEigenvector
    have h := hψ.apply_eq_smul
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v.ofLp 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v.ofLp 1) h
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    by_contra hne
    have hμ0 : μ ≠ 0 := fun h' => hne h'.ge
    have hψ1 : ψ.ofLp 1 = 0 := by
      rcases h1 with h1 | h1
      · exact absurd h1 hμ0
      · exact h1
    have hψ0 : ψ.ofLp 0 = 0 := by
      rw [hψ1] at h0
      rcases mul_eq_zero.mp h0.symm with h2 | h2
      · exact absurd (Complex.ofReal_eq_zero.mp h2) hμ0
      · exact h2
    apply hψ.2
    ext i
    fin_cases i
    · exact hψ0
    · exact hψ1

/-- The first basis vector is an eigenvector of the nilpotent Jordan block of size two for its
ground energy `0`, the least of its real eigenvalues. -/
theorem single_zero_mem_eigenspace_jordan :
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈
      eigenspace ((Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 0, 0] :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
        ((groundEnergy (Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 0, 0]) : ℝ) : ℂ) := by
  rw [groundEnergy_jordan, mem_eigenspace_iff]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- The nilpotent Jordan block of size two is the Hamiltonian of no system: its ground space is
the zero subspace. -/
theorem groundSpace_jordan :
    groundSpace (Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 0, 0]) = ⊥ :=
  groundSpace_of_not_isSelfAdjoint not_isSelfAdjoint_jordan

/-- The first basis vector, an eigenvector of the nilpotent Jordan block of size two for the
least of its real eigenvalues, is not a ground state of it. -/
theorem single_zero_notMem_groundSpace_jordan :
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∉
      groundSpace (Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 0, 0]) := by
  rw [groundSpace_jordan, Submodule.mem_bot]
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v.ofLp 0) h
  simp at h0

/-- The diagonal operator with the eigenvalues `0` and `i` is normal, but not Hermitian: although
`0` is its least real eigenvalue, it has no non-zero ground state. -/
theorem groundSpace_diagonal_zero_I :
    IsStarNormal (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![0, Complex.I])) ∧
      HasEigenvalue ((Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![0, Complex.I]) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) 0 ∧
      groundSpace (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![0, Complex.I])) = ⊥ := by
  refine ⟨⟨?_⟩, ?_, groundSpace_of_not_isSelfAdjoint fun h => ?_⟩
  · rw [← map_star, Commute, SemiconjBy, ← map_mul, ← map_mul, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  · refine hasEigenvalue_of_hasEigenvector (x := EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      ⟨mem_eigenspace_iff.mpr ?_, by simp⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · rw [IsSelfAdjoint, ← map_star] at h
    have h1 := congrFun (congrFun (Matrix.toEuclideanCLM.injective h) 1) 1
    simp [Complex.ext_iff] at h1
    norm_num at h1

variable {ι : Type*} [Fintype ι]

/-- Multiplication by `i` on `ℂ^ι`, which is not Hermitian when `ι` is not empty and whose only
eigenvalue is not real, has no non-zero ground state. -/
theorem groundSpace_I_smul_one :
    groundSpace (Complex.I • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) = ⊥ := by
  by_cases hH : IsSelfAdjoint (Complex.I • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
  · rw [groundSpace_eq_eigenspace hH]
    by_contra hne
    obtain ⟨ψ, hψ⟩ := HasEigenvalue.exists_hasEigenvector hne
    have h := hψ.apply_eq_smul
    simp only [ContinuousLinearMap.coe_coe, smul_apply, one_apply_eq_self] at h
    have h1 : (Complex.I - ((groundEnergy (Complex.I •
        (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) : ℝ) : ℂ)) • ψ = 0 := by
      rw [sub_smul, h, sub_self]
    have h2 := congrArg Complex.im (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hψ.2))
    simp at h2
  · exact groundSpace_of_not_isSelfAdjoint hH

end NotHermitian

/-! ### Many-body quantum systems -/

section ManyBody

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- In the coordinates of its basis, the Hamiltonian of a many-body quantum system `(L, b, H)` is
the operator of the matrix `H` on `ℂ^ι`. -/
theorem repr_operator (S : ManyBodyQuantumSystem ι L) (ψ : L) :
    S.basis.repr (S.operator ψ) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) S.hamiltonian (S.basis.repr ψ) := by
  ext i
  rw [Matrix.ofLp_toEuclideanCLM, ManyBodyQuantumSystem.operator, Matrix.toLin_apply, map_sum,
    WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The operator on `ℂ^ι` of the Hamiltonian of a many-body quantum system is Hermitian. -/
theorem isSelfAdjoint_toEuclideanCLM_hamiltonian (S : ManyBodyQuantumSystem ι L) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) S.hamiltonian) := by
  rw [IsSelfAdjoint, ← map_star]
  exact congrArg _ S.isHermitian

/-- A complex number is an eigenvalue of the Hamiltonian of a many-body quantum system exactly
when it is an eigenvalue of the operator of its matrix on `ℂ^ι`. -/
theorem hasEigenvalue_operator_iff (S : ManyBodyQuantumSystem ι L) (μ : ℂ) :
    HasEigenvalue S.operator μ ↔
      HasEigenvalue ((Matrix.toEuclideanCLM (𝕜 := ℂ) S.hamiltonian :
          EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
        EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) μ := by
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := h.exists_hasEigenvector
    refine hasEigenvalue_of_hasEigenvector (x := S.basis.repr ψ) ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [ContinuousLinearMap.coe_coe, ← repr_operator, hψ.apply_eq_smul, map_smul]
    · exact fun h0 => hψ.2 (S.basis.repr.map_eq_zero_iff.mp h0)
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    refine hasEigenvalue_of_hasEigenvector (x := S.basis.repr.symm x)
      ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
    · apply S.basis.repr.injective
      have hx' := hx.apply_eq_smul
      rw [ContinuousLinearMap.coe_coe] at hx'
      rw [repr_operator, LinearIsometryEquiv.apply_symm_apply, map_smul,
        LinearIsometryEquiv.apply_symm_apply, hx']
    · exact fun h0 => hx.2 (S.basis.repr.symm.map_eq_zero_iff.mp h0)

/-- The ground energy of a many-body quantum system `(L, b, H)` is the ground energy of the
operator of the matrix `H` on `ℂ^ι`. -/
theorem groundEnergy_eq_groundEnergy (S : ManyBodyQuantumSystem ι L) :
    S.groundEnergy = groundEnergy (Matrix.toEuclideanCLM (𝕜 := ℂ) S.hamiltonian) := by
  unfold ManyBodyQuantumSystem.groundEnergy ManyBodyQuantumSystem.energyLevels groundEnergy
  congr 1
  ext μ
  exact hasEigenvalue_operator_iff S μ

/-- The ground space gives back the ground state manifold of a many-body quantum system
`(L, b, H)`: a vector of `L` is a ground state of the system exactly when its coordinates in the
basis `b` form a ground state of the operator of the matrix `H` on `ℂ^ι`. -/
theorem mem_groundStateSpace_iff_repr_mem_groundSpace (S : ManyBodyQuantumSystem ι L) (ψ : L) :
    ψ ∈ S.groundStateSpace ↔
      S.basis.repr ψ ∈ groundSpace (Matrix.toEuclideanCLM (𝕜 := ℂ) S.hamiltonian) := by
  rw [mem_groundSpace_iff (isSelfAdjoint_toEuclideanCLM_hamiltonian S), ← repr_operator,
    ← groundEnergy_eq_groundEnergy, ← map_smul, S.basis.repr.injective.eq_iff,
    ManyBodyQuantumSystem.groundStateSpace, mem_eigenspace_iff]

/-- The coordinates of the basis of a many-body quantum system `(L, b, H)` carry its ground
state manifold onto the ground space of the operator of the matrix `H` on `ℂ^ι`. -/
theorem map_repr_groundStateSpace (S : ManyBodyQuantumSystem ι L) :
    S.groundStateSpace.map S.basis.repr.toLinearEquiv.toLinearMap =
      groundSpace (Matrix.toEuclideanCLM (𝕜 := ℂ) S.hamiltonian) := by
  ext x
  obtain ⟨ψ, rfl⟩ := S.basis.repr.surjective x
  rw [← mem_groundStateSpace_iff_repr_mem_groundSpace, Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, h⟩
    rwa [← S.basis.repr.injective h]
  · intro hψ
    exact ⟨ψ, hψ, rfl⟩

/-- The many-body quantum system with Hilbert space `ℂ^ι`, its standard basis and a Hermitian
operator `H` as Hamiltonian. -/
noncomputable def standardSystem (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hH : IsSelfAdjoint H) : ManyBodyQuantumSystem ι (EuclideanSpace ℂ ι) where
  basis := EuclideanSpace.basisFun ι ℂ
  hamiltonian := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm H
  isHermitian := by
    have h : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (star ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm H)) = H := by
      rw [map_star, StarAlgEquiv.apply_symm_apply]
      exact hH
    have h' := congrArg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm h
    rwa [StarAlgEquiv.symm_apply_apply] at h'

/-- The ground space of a Hermitian operator `H` on `ℂ^ι` is the ground state manifold of the
many-body quantum system `(ℂ^ι, standard basis, H)`. -/
theorem groundSpace_eq_groundStateSpace (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hH : IsSelfAdjoint H) : groundSpace H = (standardSystem H hH).groundStateSpace := by
  ext ψ
  rw [mem_groundStateSpace_iff_repr_mem_groundSpace]
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (standardSystem H hH).hamiltonian = H :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).apply_symm_apply H
  have h2 : (standardSystem H hH).basis.repr ψ = ψ := rfl
  rw [h1, h2]

end ManyBody

/-! ### Diagonal Hamiltonians -/

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A diagonal Hamiltonian with real diagonal entries is Hermitian. -/
theorem isSelfAdjoint_diagonal (d : n → ℝ) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i => (d i : ℂ))) := by
  rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 2
  funext i
  exact Complex.conj_ofReal (d i)

/-- The ground energy of a diagonal Hamiltonian with real diagonal entries `d i` is the least of
the `d i`. -/
theorem groundEnergy_diagonal (d : n → ℝ) (m : ℝ) (hm : IsLeast (Set.range d) m) :
    groundEnergy (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i => (d i : ℂ))) = m := by
  have key : {μ : ℝ | HasEigenvalue ((Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun i => (d i : ℂ)) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
      EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) (μ : ℂ)} = Set.range d := by
    ext μ
    rw [Set.mem_ofPred_eq, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, hasEigenvalue_toLin_diagonal_iff]
    simp only [Complex.ofReal_inj, Set.mem_range]
  rw [groundEnergy, key]
  exact hm.csInf_eq

/-- A vector is a ground state of a diagonal Hamiltonian with real diagonal entries `d i` exactly
when its coordinates vanish at all `i` where `d i` is not the least diagonal entry. -/
theorem mem_groundSpace_diagonal (d : n → ℝ) (m : ℝ) (hm : IsLeast (Set.range d) m)
    (ψ : EuclideanSpace ℂ n) :
    ψ ∈ groundSpace (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i => (d i : ℂ))) ↔
      ∀ i, d i ≠ m → ψ.ofLp i = 0 := by
  rw [mem_groundSpace_iff (isSelfAdjoint_diagonal d), groundEnergy_diagonal d m hm]
  constructor
  · intro h i hi
    have h1 := congrArg (fun v : EuclideanSpace ℂ n => v.ofLp i) h
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, PiLp.smul_apply,
      smul_eq_mul] at h1
    have h2 : ((d i : ℂ) - (m : ℂ)) * ψ.ofLp i = 0 := by rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (Complex.ofReal_injective (sub_eq_zero.mp h3)) hi
    · exact h3
  · intro h
    ext i
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : d i = m
    · rw [hi]
    · rw [h i hi, mul_zero, mul_zero]

/-- The two-level Hamiltonian with energies `1` and `2`, as a diagonal Hamiltonian with real
diagonal entries. -/
theorem diagonal_one_two :
    (Matrix.diagonal ![(1 : ℂ), 2] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal fun i => ((![1, 2] : Fin 2 → ℝ) i : ℂ) := by
  congr 1
  funext i
  fin_cases i <;> simp

/-- Among the energies `1` and `2` the least is `1`. -/
theorem isLeast_range_one_two : IsLeast (Set.range (![1, 2] : Fin 2 → ℝ)) 1 := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp

/-- The two-level Hamiltonian with energies `1` and `2` has ground energy `1`. -/
theorem groundEnergy_diagonal_one_two :
    groundEnergy (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![(1 : ℂ), 2])) = 1 := by
  rw [diagonal_one_two]
  exact groundEnergy_diagonal _ 1 isLeast_range_one_two

/-- For the two-level Hamiltonian with energies `1` and `2`, the basis vector of energy `1` is a
ground state. -/
theorem single_zero_mem_groundSpace_diagonal_one_two :
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈
      groundSpace (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![(1 : ℂ), 2])) := by
  rw [diagonal_one_two, mem_groundSpace_diagonal _ 1 isLeast_range_one_two]
  intro i hi
  fin_cases i
  · simp at hi
  · simp

/-- For the two-level Hamiltonian with energies `1` and `2`, the basis vector of energy `2` is not
a ground state. -/
theorem single_one_notMem_groundSpace_diagonal_one_two :
    EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∉
      groundSpace (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![(1 : ℂ), 2])) := by
  rw [diagonal_one_two, mem_groundSpace_diagonal _ 1 isLeast_range_one_two]
  intro h
  have h1 := h 1 (by simp)
  simp at h1

/-- The ground space of the two-level Hamiltonian with energies `1` and `2` is the line of the
basis vector of energy `1`. -/
theorem groundSpace_diagonal_one_two :
    groundSpace (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal ![(1 : ℂ), 2])) =
      Submodule.span ℂ {EuclideanSpace.single (0 : Fin 2) (1 : ℂ)} := by
  ext ψ
  rw [diagonal_one_two, mem_groundSpace_diagonal _ 1 isLeast_range_one_two,
    Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨ψ.ofLp 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simpa using (h 1 (by simp)).symm
  · rintro ⟨a, rfl⟩ i hi
    fin_cases i
    · simp at hi
    · simp

end Diagonal

/-! ### Hermitian involutions, Pauli operators and the Ising bond -/

section Involution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If `A` squares to the identity and fixes a non-zero vector, the ground energy of `-A` is
`-1`. -/
theorem groundEnergy_neg_of_mul_self_eq_one (A : E →L[ℂ] E) (hA : A * A = 1)
    (h0 : ∃ ψ, ψ ≠ 0 ∧ A ψ = ψ) : groundEnergy (-A) = -1 := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨ψ, hψ0, hψ⟩ := h0
    refine hasEigenvalue_of_hasEigenvector (x := ψ) ⟨mem_eigenspace_iff.mpr ?_, hψ0⟩
    simp [hψ]
  · intro μ hμ
    obtain ⟨ψ, hψ⟩ := hμ.exists_hasEigenvector
    have h1 : A ψ = -((μ : ℂ) • ψ) := by
      have h := hψ.apply_eq_smul
      simp only [ContinuousLinearMap.coe_coe, neg_apply] at h
      rw [← h, neg_neg]
    have h2 : A (A ψ) = ψ := by
      rw [← mul_apply_eq_comp, hA, one_apply_eq_self]
    rw [h1, map_neg, map_smul, h1, smul_neg, neg_neg, smul_smul] at h2
    have h3 : ((μ : ℂ) * (μ : ℂ) - 1) • ψ = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    have h4 : (μ : ℂ) * (μ : ℂ) - 1 = 0 := (smul_eq_zero.mp h3).resolve_right hψ.2
    have h5 : μ * μ = 1 := by exact_mod_cast sub_eq_zero.mp h4
    nlinarith

end Involution

section Qubits

variable {ι : Type*} [Fintype ι]

/-- If a Hermitian operator `A` on `ℂ^ι` squares to the identity and fixes a non-zero vector, the
ground states of `-A` are the vectors fixed by `A`. -/
theorem mem_groundSpace_neg_of_mul_self_eq_one (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hs : IsSelfAdjoint A) (hA : A * A = 1) (h0 : ∃ ψ, ψ ≠ 0 ∧ A ψ = ψ) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ groundSpace (-A) ↔ A ψ = ψ := by
  rw [mem_groundSpace_iff
      (IsSelfAdjoint.neg (R := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) hs),
    groundEnergy_neg_of_mul_self_eq_one A hA h0]
  simp

variable [DecidableEq ι]

/-- A field along `x` on one qubit: the ground states of `-σˣ` at the qubit `e` are the states
that are invariant under the flip of the bit `e`. -/
theorem mem_groundSpace_neg_pauliX (e : ι) (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    ψ ∈ groundSpace (-pauliX e) ↔ ∀ x, ψ.ofLp (x + Pi.single e 1) = ψ.ofLp x := by
  rw [pauliX_eq_pauliXString, mem_groundSpace_neg_of_mul_self_eq_one _ (star_pauliXString _)
    (pauliXString_mul_self _), pauliXString_apply_eq_self_iff]
  refine ⟨WithLp.toLp 2 fun _ => 1, fun h => ?_, ?_⟩
  · simpa using congrArg (fun v : EuclideanSpace ℂ (ι → ZMod 2) => v.ofLp 0) h
  · rw [pauliXString_apply_eq_self_iff]
    intro x
    rfl

/-- A field along `z` on one qubit: the ground states of `-σᶻ` at the qubit `e` are the states
supported on the bit strings whose bit at `e` is `0`. -/
theorem mem_groundSpace_neg_pauliZ (e : ι) (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    ψ ∈ groundSpace (-pauliZ e) ↔ ∀ x : ι → ZMod 2, x e ≠ 0 → ψ.ofLp x = 0 := by
  rw [pauliZ_eq_pauliZString, mem_groundSpace_neg_of_mul_self_eq_one _ (star_pauliZString _)
    (pauliZString_mul_self _), pauliZString_apply_eq_self_iff]
  · simp only [single_dotProduct, one_mul]
  · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    rw [pauliZString_apply_eq_self_iff]
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    simp [hx0]

/-- A ferromagnetic Ising bond: the ground states of `-σᶻ σᶻ` on the qubits `e` and `f` are the
states supported on the bit strings whose bits at `e` and `f` agree. -/
theorem mem_groundSpace_neg_pauliZ_mul_pauliZ (e f : ι) (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    ψ ∈ groundSpace (-(pauliZ e * pauliZ f)) ↔ ∀ x : ι → ZMod 2, x e ≠ x f → ψ.ofLp x = 0 := by
  rw [pauliZ_eq_pauliZString, pauliZ_eq_pauliZString, pauliZString_mul,
    mem_groundSpace_neg_of_mul_self_eq_one _ (star_pauliZString _) (pauliZString_mul_self _),
    pauliZString_apply_eq_self_iff]
  · simp only [add_dotProduct, single_dotProduct, one_mul, ne_eq, CharTwo.add_eq_zero]
  · refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    rw [pauliZString_apply_eq_self_iff]
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    simp [hx0]

/-- The ferromagnetic Ising bond on two qubits has a two-dimensional ground space, spanned by
`|00⟩` and `|11⟩`. -/
theorem groundSpace_ising_two_qubits :
    groundSpace (-(pauliZ (0 : Fin 2) * pauliZ 1)) =
      Submodule.span ℂ {EuclideanSpace.single ![0, 0] 1, EuclideanSpace.single ![1, 1] 1} := by
  ext ψ
  rw [mem_groundSpace_neg_pauliZ_mul_pauliZ, Submodule.mem_span_pair]
  have hx : ∀ x : Fin 2 → ZMod 2, x = ![x 0, x 1] := fun x => by
    funext i
    fin_cases i <;> rfl
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  constructor
  · intro h
    refine ⟨ψ.ofLp ![0, 0], ψ.ofLp ![1, 1], ?_⟩
    ext x
    rw [hx x]
    rcases h2 (x 0) with h0 | h0 <;> rcases h2 (x 1) with h1 | h1 <;> rw [h0, h1]
    · simp
    · rw [h ![0, 1] (by simp)]
      simp
    · rw [h ![1, 0] (by simp)]
      simp
    · simp
  · rintro ⟨a, b, rfl⟩ x hx'
    rw [hx x] at hx' ⊢
    rcases h2 (x 0) with h0 | h0 <;> rcases h2 (x 1) with h1 | h1 <;> rw [h0, h1] at hx' ⊢
    · simp at hx'
    · simp
    · simp
    · simp at hx'

end Qubits

/-! ### The Heisenberg Hamiltonian -/

section Heisenberg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exchange term `σˣ σˣ + σʸ σʸ + σᶻ σᶻ` of two different qubits `e` and `f` in coordinates:
it fixes the coordinates at the bit strings whose bits at `e` and `f` agree, and at the others it
is twice the exchange of the two bits minus the identity. -/
theorem exchange_apply {e f : ι} (h : e ≠ f) (ψ : EuclideanSpace ℂ (ι → ZMod 2))
    (x : ι → ZMod 2) :
    (PauliTest.exchange e f ψ).ofLp x =
      if x e = x f then ψ.ofLp x
      else 2 * ψ.ofLp (x + Pi.single e 1 + Pi.single f 1) - ψ.ofLp x := by
  simp only [PauliTest.exchange, add_apply, mul_apply_eq_comp, PiLp.add_apply,
    PauliTest.pauliX_apply, PauliTest.pauliY_apply, PauliTest.pauliZ_apply, Pi.add_apply,
    Pi.single_eq_of_ne h.symm, add_zero]
  rcases PauliTest.bit_cases (x e) with h0 | h0 <;>
    rcases PauliTest.bit_cases (x f) with h1 | h1 <;>
    simp only [h0, h1, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, mul_one, one_mul,
      if_true, zero_ne_one, one_ne_zero, if_false]
  · linear_combination ψ.ofLp (x + Pi.single e 1 + Pi.single f 1) * Complex.I_sq
  · linear_combination -ψ.ofLp (x + Pi.single e 1 + Pi.single f 1) * Complex.I_sq
  · linear_combination -ψ.ofLp (x + Pi.single e 1 + Pi.single f 1) * Complex.I_sq
  · linear_combination ψ.ofLp (x + Pi.single e 1 + Pi.single f 1) * Complex.I_sq

omit [Fintype ι] in
/-- Flipping the bits of a bit string at two different qubits `e` and `f`, which exchanges them
when they differ, is an involution, and it does not change whether the two bits agree. -/
theorem flip_flip {e f : ι} (h : e ≠ f) (x : ι → ZMod 2) :
    x + Pi.single e 1 + Pi.single f 1 + Pi.single e 1 + Pi.single f 1 = x ∧
      ((x + Pi.single e 1 + Pi.single f 1 : ι → ZMod 2) e =
        (x + Pi.single e 1 + Pi.single f 1 : ι → ZMod 2) f ↔ x e = x f) := by
  refine ⟨?_, ?_⟩
  · rw [add_right_comm (x + Pi.single e 1), add_assoc x, ZModModule.add_self, add_zero, add_assoc,
      ZModModule.add_self, add_zero]
  · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h.symm,
      add_zero]
    rcases PauliTest.bit_cases (x e) with h0 | h0 <;>
      rcases PauliTest.bit_cases (x f) with h1 | h1 <;> simp [h0, h1]

/-- The real eigenvalues of the Heisenberg bond `J (σˣ σˣ + σʸ σʸ + σᶻ σᶻ)` on two different
qubits are among `J`, on the triplet, and `-3 J`, on the singlet. -/
theorem eq_or_eq_of_hasEigenvalue_heisenberg_bond {e f : ι} (h : e ≠ f) (J : ℝ) {μ : ℝ}
    (hμ : HasEigenvalue (((J : ℂ) • PauliTest.exchange e f :
      EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
      EuclideanSpace ℂ (ι → ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) (μ : ℂ)) :
    μ = J ∨ μ = -3 * J := by
  obtain ⟨ψ, hψ⟩ := hμ.exists_hasEigenvector
  have hψ' : ∀ x : ι → ZMod 2,
      (J : ℂ) * (PauliTest.exchange e f ψ).ofLp x = (μ : ℂ) * ψ.ofLp x := fun x => by
    simpa using congrArg (fun v : EuclideanSpace ℂ (ι → ZMod 2) => v.ofLp x) hψ.apply_eq_smul
  obtain ⟨x, hx⟩ : ∃ x, ψ.ofLp x ≠ 0 := by
    by_contra hall
    refine hψ.2 (PiLp.ext fun x => ?_)
    by_contra hx
    exact hall ⟨x, hx⟩
  by_cases hef : x e = x f
  · left
    have h1 := hψ' x
    rw [exchange_apply h, if_pos hef] at h1
    exact Complex.ofReal_injective (mul_right_cancel₀ hx h1).symm
  · have h1 := hψ' x
    have h2 := hψ' (x + Pi.single e 1 + Pi.single f 1)
    rw [exchange_apply h, if_neg hef] at h1
    rw [exchange_apply h, if_neg (fun h' => hef ((flip_flip h x).2.mp h')), (flip_flip h x).1]
      at h2
    by_cases hsum : ψ.ofLp x + ψ.ofLp (x + Pi.single e 1 + Pi.single f 1) = 0
    · right
      have h3 : ψ.ofLp (x + Pi.single e 1 + Pi.single f 1) = -ψ.ofLp x := by
        linear_combination hsum
      rw [h3] at h1
      have h4 : ((-3 * J : ℝ) : ℂ) * ψ.ofLp x = (μ : ℂ) * ψ.ofLp x := by
        push_cast
        linear_combination h1
      exact Complex.ofReal_injective (mul_right_cancel₀ hx h4).symm
    · left
      have h4 : (J : ℂ) * (ψ.ofLp x + ψ.ofLp (x + Pi.single e 1 + Pi.single f 1)) =
          (μ : ℂ) * (ψ.ofLp x + ψ.ofLp (x + Pi.single e 1 + Pi.single f 1)) := by
        linear_combination h1 + h2
      exact Complex.ofReal_injective (mul_right_cancel₀ hsum h4).symm

/-- The Heisenberg bond `J (σˣ σˣ + σʸ σʸ + σᶻ σᶻ)` with a real coupling `J` is Hermitian. -/
theorem isSelfAdjoint_heisenberg_bond (e f : ι) (J : ℝ) :
    IsSelfAdjoint ((J : ℂ) • PauliTest.exchange e f) :=
  (show IsSelfAdjoint (J : ℂ) from Complex.conj_ofReal J).smul (PauliTest.star_exchange e f)

/-- The antiferromagnetic Heisenberg bond: for `J > 0` the ground energy of
`J (σˣ σˣ + σʸ σʸ + σᶻ σᶻ)` on two different qubits is `-3 J`, the energy of the singlet. -/
theorem groundEnergy_heisenberg_bond {e f : ι} (h : e ≠ f) {J : ℝ} (hJ : 0 < J) :
    groundEnergy ((J : ℂ) • PauliTest.exchange e f) = -3 * J := by
  refine groundEnergy_eq_of_isLeast _ _ ⟨?_, fun μ hμ => ?_⟩
  · have hy : (Pi.single f 1 : ι → ZMod 2) e ≠ (Pi.single f 1 : ι → ZMod 2) f := by
      simp [Pi.single_eq_of_ne h]
    refine hasEigenvalue_of_hasEigenvector
      (x := EuclideanSpace.single (Pi.single f 1 : ι → ZMod 2) (1 : ℂ) -
        EuclideanSpace.single (Pi.single f 1 + Pi.single f 1 + Pi.single e 1) 1)
      ⟨mem_eigenspace_iff.mpr ?_, fun h0 => ?_⟩
    · rw [ContinuousLinearMap.coe_coe, smul_apply, PauliTest.exchange_apply_singlet h _ hy,
        smul_smul]
      congr 1
      push_cast
      ring
    · have h1 := congrArg
        (fun v : EuclideanSpace ℂ (ι → ZMod 2) => v.ofLp (Pi.single f 1)) h0
      have h2 : (Pi.single f 1 : ι → ZMod 2) ≠ Pi.single f 1 + Pi.single f 1 + Pi.single e 1 :=
        fun h' => by simpa [Pi.single_eq_of_ne h] using congrFun h' e
      simp [h2] at h1
  · rcases eq_or_eq_of_hasEigenvalue_heisenberg_bond h J hμ with rfl | rfl
    · linarith
    · exact le_rfl

/-- The antiferromagnetic Heisenberg bond: for `J > 0` the ground states of
`J (σˣ σˣ + σʸ σʸ + σᶻ σᶻ)` on two different qubits `e` and `f` are the singlets of the two
qubits: the states that vanish at the bit strings whose bits at `e` and `f` agree and change sign
when these two bits are exchanged. -/
theorem mem_groundSpace_heisenberg_bond {e f : ι} (h : e ≠ f) {J : ℝ} (hJ : 0 < J)
    (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    ψ ∈ groundSpace ((J : ℂ) • PauliTest.exchange e f) ↔
      ∀ x : ι → ZMod 2, (x e = x f → ψ.ofLp x = 0) ∧
        (x e ≠ x f → ψ.ofLp (x + Pi.single e 1 + Pi.single f 1) = -ψ.ofLp x) := by
  have hJ' : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ.ne'
  rw [mem_groundSpace_iff (isSelfAdjoint_heisenberg_bond e f J), groundEnergy_heisenberg_bond h hJ,
    PiLp.ext_iff]
  refine forall_congr' fun x => ?_
  rw [smul_apply, PiLp.smul_apply, PiLp.smul_apply, exchange_apply h, smul_eq_mul, smul_eq_mul]
  push_cast
  by_cases hef : x e = x f
  · rw [if_pos hef]
    refine ⟨fun h1 => ⟨fun _ => ?_, fun h2 => absurd hef h2⟩, fun h1 => ?_⟩
    · have h2 : (4 * (J : ℂ)) * ψ.ofLp x = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hJ')
    · rw [h1.1 hef]
      ring
  · rw [if_neg hef]
    refine ⟨fun h1 => ⟨fun h2 => absurd h2 hef, fun _ => ?_⟩, fun h1 => ?_⟩
    · have h2 : (2 * (J : ℂ)) *
          (ψ.ofLp (x + Pi.single e 1 + Pi.single f 1) + ψ.ofLp x) = 0 := by
        linear_combination h1
      exact eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hJ'))
    · rw [h1.2 hef]
      ring

/-- On two qubits, the ground space of the antiferromagnetic Heisenberg bond is the line of the
singlet `|01⟩ - |10⟩`. -/
theorem groundSpace_heisenberg_two_qubits {J : ℝ} (hJ : 0 < J) :
    groundSpace ((J : ℂ) • PauliTest.exchange (0 : Fin 2) 1) =
      Submodule.span ℂ {EuclideanSpace.single ![0, 1] 1 - EuclideanSpace.single ![1, 0] 1} := by
  ext ψ
  rw [mem_groundSpace_heisenberg_bond (by decide) hJ, Submodule.mem_span_singleton]
  have hx : ∀ x : Fin 2 → ZMod 2, x = ![x 0, x 1] := fun x => by
    funext i
    fin_cases i <;> rfl
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h10 : (![0, 1] : Fin 2 → ZMod 2) + Pi.single 0 1 + Pi.single 1 1 = ![1, 0] := by decide
  have h01 : (![1, 0] : Fin 2 → ZMod 2) + Pi.single 0 1 + Pi.single 1 1 = ![0, 1] := by decide
  constructor
  · intro h
    refine ⟨ψ.ofLp ![0, 1], ?_⟩
    ext x
    rw [hx x]
    rcases h2 (x 0) with h0 | h0 <;> rcases h2 (x 1) with h1 | h1 <;> rw [h0, h1]
    · rw [(h ![0, 0]).1 rfl]
      simp
    · simp
    · have h3 := (h ![0, 1]).2 (by decide)
      rw [h10] at h3
      rw [h3]
      simp
    · rw [(h ![1, 1]).1 rfl]
      simp
  · rintro ⟨a, rfl⟩ x
    rw [hx x]
    rcases h2 (x 0) with h0 | h0 <;> rcases h2 (x 1) with h1 | h1 <;> rw [h0, h1]
    · exact ⟨fun _ => by simp, fun h3 => absurd rfl h3⟩
    · exact ⟨fun h3 => absurd h3 (by decide), fun _ => by rw [h10]; simp⟩
    · exact ⟨fun h3 => absurd h3 (by decide), fun _ => by rw [h01]; simp⟩
    · exact ⟨fun _ => by simp, fun h3 => absurd rfl h3⟩

/-- The state `|0…0⟩` with all the spins aligned is not a ground state of an antiferromagnetic
Heisenberg bond. -/
theorem single_zero_notMem_groundSpace_heisenberg_bond {e f : ι} (h : e ≠ f) {J : ℝ}
    (hJ : 0 < J) :
    EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ) ∉
      groundSpace ((J : ℂ) • PauliTest.exchange e f) := by
  rw [mem_groundSpace_heisenberg_bond h hJ]
  intro h0
  simpa using (h0 0).1 rfl

/-- The ferromagnetic Heisenberg bond: for `J < 0` the state `|0…0⟩` with all the spins aligned
is a ground state of `J (σˣ σˣ + σʸ σʸ + σᶻ σᶻ)` on two different qubits. -/
theorem single_zero_mem_groundSpace_heisenberg_bond_of_neg {e f : ι} (h : e ≠ f) {J : ℝ}
    (hJ : J < 0) :
    EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ) ∈
      groundSpace ((J : ℂ) • PauliTest.exchange e f) := by
  have happ : ((J : ℂ) • PauliTest.exchange e f) (EuclideanSpace.single 0 1) =
      (J : ℂ) • EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ) := by
    rw [smul_apply, PauliTest.exchange_apply_single_of_eq h 0 rfl]
  have hE : groundEnergy ((J : ℂ) • PauliTest.exchange e f) = J := by
    refine groundEnergy_eq_of_isLeast _ _ ⟨?_, fun μ hμ => ?_⟩
    · exact hasEigenvalue_of_hasEigenvector
        (x := EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ))
        ⟨mem_eigenspace_iff.mpr happ, by simp⟩
    · rcases eq_or_eq_of_hasEigenvalue_heisenberg_bond h J hμ with rfl | rfl
      · exact le_rfl
      · linarith
  rw [mem_groundSpace_iff (isSelfAdjoint_heisenberg_bond e f J), hE, happ]

/-- The Heisenberg Hamiltonian on the kagome lattice on the torus has a non-zero ground state. -/
theorem groundSpace_kagomeHeisenberg_ne_bot (L : ℕ) [NeZero L] (J : ℝ) :
    groundSpace (PauliTest.kagomeHeisenberg L J) ≠ ⊥ :=
  groundSpace_ne_bot _ (PauliTest.star_kagomeHeisenberg L J)

end Heisenberg

/-! ### Sums of positive semi-definite operators -/

section Positive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A positive semi-definite operator annihilates the vectors of energy zero: if `⟪ψ, T ψ⟫ = 0`,
then `T ψ = 0`. -/
theorem apply_eq_zero_of_isPositive (T : E →L[ℂ] E) (hT : T.IsPositive) (ψ : E)
    (h : (inner ℂ ψ (T ψ)).re = 0) : T ψ = 0 := by
  have hsa : ∀ x y : E, inner ℂ x (T y) = inner ℂ (T x) y := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_left, hT.isSelfAdjoint.adjoint_eq]
  have key : ∀ s : ℝ, 0 ≤ (inner ℂ (T ψ) (T (T ψ))).re * (s * s) + (-2 * ‖T ψ‖ ^ 2) * s + 0 := by
    intro s
    have h0 : 0 ≤ (inner ℂ (ψ - (s : ℂ) • T ψ) (T (ψ - (s : ℂ) • T ψ))).re :=
      hT.re_inner_nonneg_right (ψ - (s : ℂ) • T ψ)
    have h1 : (inner ℂ (ψ - (s : ℂ) • T ψ) (T (ψ - (s : ℂ) • T ψ))).re =
        (inner ℂ (T ψ) (T (T ψ))).re * (s * s) + (-2 * ‖T ψ‖ ^ 2) * s + 0 := by
      have h2 : inner ℂ ψ (T (T ψ)) = ((‖T ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hsa, inner_self_eq_norm_sq_to_K]
        norm_cast
      have h3 : inner ℂ (T ψ) (T ψ) = ((‖T ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, h2, h3, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h]
      ring
    rwa [h1] at h0
  have hd := discrim_le_zero key
  rw [discrim] at hd
  have h4 : ‖T ψ‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖T ψ‖ ^ 2)]
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)

omit [CompleteSpace E] in
/-- The ground energy of a sum of positive semi-definite operators that annihilate a common
non-zero vector is `0`. -/
theorem groundEnergy_sum_of_isPositive {κ : Type*} [Fintype κ] (T : κ → E →L[ℂ] E)
    (hT : ∀ i, (T i).IsPositive) (h0 : ∃ ψ, ψ ≠ 0 ∧ ∀ i, T i ψ = 0) :
    groundEnergy (∑ i, T i) = 0 := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨φ, hφ0, hφ⟩ := h0
    refine hasEigenvalue_of_hasEigenvector (x := φ) ⟨mem_eigenspace_iff.mpr ?_, hφ0⟩
    simp [hφ]
  · intro μ hμ
    obtain ⟨φ, hφ⟩ := hμ.exists_hasEigenvector
    have h := hφ.apply_eq_smul
    rw [ContinuousLinearMap.coe_coe] at h
    have h1 : (inner ℂ φ ((∑ i, T i) φ)).re = μ * ‖φ‖ ^ 2 := by
      rw [h, inner_smul_right, Complex.re_ofReal_mul]
      exact congrArg (μ * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) φ)
    rw [sum_apply, inner_sum, Complex.re_sum] at h1
    have hpos : 0 < ‖φ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hφ.2) 2
    have hnn : 0 ≤ ∑ i, (inner ℂ φ (T i φ)).re :=
      Finset.sum_nonneg fun i _ => (hT i).re_inner_nonneg_right φ
    rw [h1] at hnn
    exact nonneg_of_mul_nonneg_left hnn hpos

end Positive

section PositiveGround

variable {ι : Type*} [Fintype ι]

/-- The ground states of a sum of positive semi-definite operators on `ℂ^ι` that annihilate a
common non-zero vector are the vectors annihilated by all of them. -/
theorem mem_groundSpace_sum_of_isPositive {κ : Type*} [Fintype κ]
    (T : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hT : ∀ i, (T i).IsPositive)
    (h0 : ∃ ψ, ψ ≠ 0 ∧ ∀ i, T i ψ = 0) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ groundSpace (∑ i, T i) ↔ ∀ i, T i ψ = 0 := by
  rw [mem_groundSpace_iff (isSelfAdjoint_sum _ fun i _ => (hT i).isSelfAdjoint),
    groundEnergy_sum_of_isPositive T hT h0, Complex.ofReal_zero, zero_smul]
  constructor
  · intro h i
    have h1 : (inner ℂ ψ ((∑ i, T i) ψ)).re = 0 := by rw [h, inner_zero_right, Complex.zero_re]
    rw [sum_apply, inner_sum, Complex.re_sum] at h1
    exact apply_eq_zero_of_isPositive (T i) (hT i) ψ
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hT i).re_inner_nonneg_right ψ).mp h1 i
        (Finset.mem_univ i))
  · intro h
    rw [sum_apply]
    exact Finset.sum_eq_zero fun i _ => h i

/-- In particular, the ground states of a sum of orthogonal projections on `ℂ^ι` that annihilate
a common non-zero vector are the vectors annihilated by all of them. -/
theorem mem_groundSpace_sum_of_isStarProjection {κ : Type*} [Fintype κ]
    (P : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hP : ∀ i, IsStarProjection (P i))
    (h0 : ∃ ψ, ψ ≠ 0 ∧ ∀ i, P i ψ = 0) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ groundSpace (∑ i, P i) ↔ ∀ i, P i ψ = 0 :=
  mem_groundSpace_sum_of_isPositive P (fun i => .of_isStarProjection (hP i)) h0 ψ

end PositiveGround

/-! ### Unitary changes of basis and symmetries -/

section Unitary

variable {ι : Type*} [Fintype ι]

/-- The conjugate `U H U†` of an operator `H` on `ℂ^ι` by a unitary `U` is Hermitian exactly when
`H` is. -/
theorem isSelfAdjoint_conj_iff {U : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hU : U ∈ unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
    (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    IsSelfAdjoint (U * H * star U) ↔ IsSelfAdjoint H := by
  constructor
  · intro h
    have h1 := h.conjugate' U
    rwa [mul_assoc, mul_assoc, Unitary.star_mul_self_of_mem hU, mul_one, ← mul_assoc,
      Unitary.star_mul_self_of_mem hU, one_mul] at h1
  · intro h
    exact h.conjugate U

/-- The ground energy does not change under a unitary change of basis: `U H U†` has the same
ground energy as `H`. -/
theorem groundEnergy_conj {U : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hU : U ∈ unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
    (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    groundEnergy (U * H * star U) = groundEnergy H := by
  have hUU : ∀ ψ, (star U) (U ψ) = ψ := fun ψ => by
    rw [← mul_apply_eq_comp, Unitary.star_mul_self_of_mem hU, one_apply_eq_self]
  have hUU' : ∀ ψ, U ((star U) ψ) = ψ := fun ψ => by
    rw [← mul_apply_eq_comp, Unitary.mul_star_self_of_mem hU, one_apply_eq_self]
  have key : ∀ μ : ℂ, HasEigenvalue ((U * H * star U : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) μ ↔
      HasEigenvalue (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) μ := by
    intro μ
    constructor
    · intro h
      obtain ⟨ψ, hψ⟩ := h.exists_hasEigenvector
      refine hasEigenvalue_of_hasEigenvector (x := star U ψ) ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
      · have h1 := hψ.apply_eq_smul
        simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp] at h1
        have h2 := congrArg (⇑(star U)) h1
        rwa [hUU, map_smul] at h2
      · intro h0
        apply hψ.2
        rw [← hUU' ψ, h0, map_zero]
    · intro h
      obtain ⟨ψ, hψ⟩ := h.exists_hasEigenvector
      refine hasEigenvalue_of_hasEigenvector (x := U ψ) ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
      · have h1 := hψ.apply_eq_smul
        simp only [ContinuousLinearMap.coe_coe] at h1
        simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp]
        rw [hUU, h1, map_smul]
      · intro h0
        apply hψ.2
        rw [← hUU ψ, h0, map_zero]
  simp only [groundEnergy, key]

/-- The ground space is carried along by a unitary change of basis: the ground states of
`U H U†` are the images under `U` of the ground states of `H`. -/
theorem mem_groundSpace_conj {U : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hU : U ∈ unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
    (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (ψ : EuclideanSpace ℂ ι) :
    U ψ ∈ groundSpace (U * H * star U) ↔ ψ ∈ groundSpace H := by
  have hUU : ∀ φ, (star U) (U φ) = φ := fun φ => by
    rw [← mul_apply_eq_comp, Unitary.star_mul_self_of_mem hU, one_apply_eq_self]
  have hinj : Function.Injective U := fun a b hab => by
    rw [← hUU a, hab, hUU]
  by_cases hH : IsSelfAdjoint H
  · rw [mem_groundSpace_iff ((isSelfAdjoint_conj_iff hU H).mpr hH), mem_groundSpace_iff hH,
      groundEnergy_conj hU, mul_apply_eq_comp, mul_apply_eq_comp, hUU, ← map_smul, hinj.eq_iff]
  · rw [groundSpace_of_not_isSelfAdjoint hH,
      groundSpace_of_not_isSelfAdjoint (mt (isSelfAdjoint_conj_iff hU H).mp hH),
      Submodule.mem_bot, Submodule.mem_bot, map_eq_zero_iff U hinj]

/-- A unitary symmetry of a Hamiltonian preserves its ground space: if `U H U† = H`, then `U`
maps the ground states of `H` to ground states of `H`. -/
theorem apply_mem_groundSpace_of_conj_eq {U : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hU : U ∈ unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
    (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (h : U * H * star U = H)
    {ψ : EuclideanSpace ℂ ι} (hψ : ψ ∈ groundSpace H) : U ψ ∈ groundSpace H := by
  have h1 := (mem_groundSpace_conj hU H ψ).mpr hψ
  rwa [h] at h1

/-- A Hermitian symmetry `K` of a Hermitian Hamiltonian `H` on `ℂ^ι`, an operator that commutes
with `H`: the ground space of `H` is spanned by the ground states that are eigenvectors of
`K`. -/
theorem iSup_groundSpace_inf_eigenspace_of_commute
    (H K : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hH : IsSelfAdjoint H)
    (hK : IsSelfAdjoint K) (hHK : Commute H K) :
    (⨆ γ : ℂ, groundSpace H ⊓
      eigenspace (K : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) γ) = groundSpace H := by
  rw [groundSpace_eq_eigenspace hH]
  exact hK.isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
    (LinearMap.ext fun ψ =>
      congrArg (fun A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι => A ψ) hHK.eq)

end Unitary

/-! ### Independent modes -/

section FreeModes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hamiltonian `∑ εₖ (nₖ - 1/2)` of independent modes with energies `εₖ`, where
`nₖ = (1 - σᶻₖ) / 2` is the occupation number of the mode `k`, is diagonal in the basis of bit
strings: on the bit string `x` its energy is the sum of `εₖ / 2` over the occupied modes minus the
sum of `εₖ / 2` over the empty ones. -/
theorem free_modes_eq_diagonal (ε : ι → ℝ) :
    ∑ k, (ε k : ℂ) • ((1 / 2 : ℂ) • (1 - pauliZ k) - (1 / 2 : ℂ) • 1) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x : ι → ZMod 2 =>
        ((∑ k, ε k * (if x k = 0 then -(1 / 2) else 1 / 2) : ℝ) : ℂ)) := by
  ext ψ x
  simp only [sum_apply, smul_apply, sub_apply, one_apply_eq_self, WithLp.ofLp_sum,
    WithLp.ofLp_smul, WithLp.ofLp_sub, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    pauliZ_eq_pauliZString, pauliZString_apply, single_dotProduct, one_mul,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> push_cast <;> ring

omit [DecidableEq ι] in
/-- Among the energies of the bit strings for independent modes with energies `εₖ ≥ 0`, the least
is `-(1/2) ∑ εₖ`, the energy of the bit string with all the modes empty. -/
theorem isLeast_free_modes (ε : ι → ℝ) (hε : ∀ k, 0 ≤ ε k) :
    IsLeast (Set.range fun x : ι → ZMod 2 =>
      ∑ k, ε k * (if x k = 0 then -(1 / 2) else 1 / 2)) (-(1 / 2) * ∑ k, ε k) := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · simp only [Pi.zero_apply, if_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rintro _ ⟨x, rfl⟩
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs
    · exact le_of_eq (by ring)
    · nlinarith [hε k]

/-- For independent modes with energies `εₖ ≥ 0`, the ground energy of `∑ εₖ (nₖ - 1/2)` is
`-(1/2) ∑ εₖ`. -/
theorem groundEnergy_free_modes (ε : ι → ℝ) (hε : ∀ k, 0 ≤ ε k) :
    groundEnergy (∑ k, (ε k : ℂ) • ((1 / 2 : ℂ) • (1 - pauliZ k) - (1 / 2 : ℂ) • 1)) =
      -(1 / 2) * ∑ k, ε k := by
  rw [free_modes_eq_diagonal]
  exact groundEnergy_diagonal _ _ (isLeast_free_modes ε hε)

/-- For independent modes with energies `εₖ ≥ 0`, the vacuum `|0…0⟩`, in which all the modes are
empty, is a ground state of `∑ εₖ (nₖ - 1/2)`. -/
theorem single_zero_mem_groundSpace_free_modes (ε : ι → ℝ) (hε : ∀ k, 0 ≤ ε k) :
    EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ) ∈
      groundSpace (∑ k, (ε k : ℂ) • ((1 / 2 : ℂ) • (1 - pauliZ k) - (1 / 2 : ℂ) • 1)) := by
  have h0 : ∑ k, ε k * (if (0 : ι → ZMod 2) k = 0 then -(1 / 2) else 1 / 2) =
      -(1 / 2) * ∑ k, ε k := by
    simp only [Pi.zero_apply, if_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [free_modes_eq_diagonal, mem_groundSpace_diagonal _ _ (isLeast_free_modes ε hε)]
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx h0
  simp [hx0]

/-- For independent modes with energies `εₖ ≥ 0`, the ground states of `∑ εₖ (nₖ - 1/2)` are its
eigenvectors of eigenvalue `-(1/2) ∑ εₖ`: this is the energy of the ground states. -/
theorem mem_groundSpace_free_modes_iff (ε : ι → ℝ) (hε : ∀ k, 0 ≤ ε k)
    (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    ψ ∈ groundSpace (∑ k, (ε k : ℂ) • ((1 / 2 : ℂ) • (1 - pauliZ k) - (1 / 2 : ℂ) • 1)) ↔
      (∑ k, (ε k : ℂ) • ((1 / 2 : ℂ) • (1 - pauliZ k) - (1 / 2 : ℂ) • 1)) ψ =
        ((-(1 / 2) * ∑ k, ε k : ℝ) : ℂ) • ψ := by
  rw [free_modes_eq_diagonal, mem_groundSpace_iff (isSelfAdjoint_diagonal _),
    groundEnergy_diagonal _ _ (isLeast_free_modes ε hε)]

/-- For independent modes with energies `εₖ > 0`, the ground states of `∑ εₖ (nₖ - 1/2)` are the
states in which every mode is empty: those annihilated by all the occupation numbers
`nₖ = (1 - σᶻₖ) / 2`. -/
theorem mem_groundSpace_free_modes_iff_forall (ε : ι → ℝ) (hε : ∀ k, 0 < ε k)
    (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    ψ ∈ groundSpace (∑ k, (ε k : ℂ) • ((1 / 2 : ℂ) • (1 - pauliZ k) - (1 / 2 : ℂ) • 1)) ↔
      ∀ k, ((1 / 2 : ℂ) • (1 - pauliZ k) :
        EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) ψ = 0 := by
  have hn : ∀ (k : ι) (x : ι → ZMod 2), (((1 / 2 : ℂ) • (1 - pauliZ k) :
      EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) ψ).ofLp x =
      if x k = 0 then 0 else ψ.ofLp x := by
    intro k x
    simp only [smul_apply, sub_apply, one_apply_eq_self, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pauliZ_eq_pauliZString, pauliZString_apply,
      single_dotProduct, one_mul]
    split_ifs <;> ring
  rw [free_modes_eq_diagonal,
    mem_groundSpace_diagonal _ _ (isLeast_free_modes ε fun k => (hε k).le)]
  constructor
  · intro h k
    ext x
    rw [hn]
    split_ifs with hx
    · rfl
    · refine h x fun hE => ?_
      have hlt : ∑ j, ε j * (if (0 : ι → ZMod 2) j = 0 then -(1 / 2) else 1 / 2) <
          ∑ j, ε j * (if x j = 0 then -(1 / 2) else 1 / 2) := by
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
        · rw [Pi.zero_apply, if_pos rfl]
          split_ifs
          · exact le_rfl
          · nlinarith [hε j]
        · rw [Pi.zero_apply, if_pos rfl, if_neg hx]
          nlinarith [hε k]
      have h0 : ∑ j, ε j * (if (0 : ι → ZMod 2) j = 0 then -(1 / 2) else 1 / 2) =
          -(1 / 2) * ∑ j, ε j := by
        simp only [Pi.zero_apply, if_true, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h0, hE] at hlt
      exact lt_irrefl _ hlt
  · intro h x hx
    have hx0 : ∃ k, x k ≠ 0 := by
      by_contra hall
      have hall' : ∀ k, x k = 0 := fun k => by_contra fun hk => hall ⟨k, hk⟩
      apply hx
      simp only [hall', if_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    obtain ⟨k, hk⟩ := hx0
    have h1 := congrArg (fun v : EuclideanSpace ℂ (ι → ZMod 2) => v.ofLp x) (h k)
    simp only [hn, if_neg hk] at h1
    exact h1

end FreeModes

/-! ### Constants -/

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The real eigenvalues of an operator `H` are bounded below by `-‖H‖`. -/
theorem neg_norm_le_of_hasEigenvalue (H : E →L[ℂ] E) {μ : ℝ}
    (hμ : HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)) : -‖H‖ ≤ μ := by
  obtain ⟨ψ, hψ⟩ := hμ.exists_hasEigenvector
  have h := hψ.apply_eq_smul
  rw [ContinuousLinearMap.coe_coe] at h
  have h1 : |μ| * ‖ψ‖ ≤ ‖H‖ * ‖ψ‖ := by
    have h2 := H.le_opNorm ψ
    rwa [h, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h2
  have h3 : |μ| ≤ ‖H‖ := le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hψ.2)
  exact neg_le_of_abs_le h3

/-- Adding the real constant `c` to an operator moves its eigenspaces from `μ - c` to `μ`. -/
theorem eigenspace_add_smul_one (H : E →L[ℂ] E) (c : ℝ) (μ : ℂ) :
    eigenspace ((H + (c : ℂ) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E) μ =
      eigenspace (H : E →ₗ[ℂ] E) (μ - c) := by
  ext ψ
  simp only [mem_eigenspace_iff, ContinuousLinearMap.coe_coe, add_apply, smul_apply,
    one_apply_eq_self, sub_smul, eq_sub_iff_add_eq]

/-- Adding the real constant `c` to an operator that has a real eigenvalue raises its ground
energy by `c`. -/
theorem groundEnergy_add_smul_one (H : E →L[ℂ] E) (c : ℝ)
    (hne : {μ : ℝ | HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)}.Nonempty) :
    groundEnergy (H + (c : ℂ) • (1 : E →L[ℂ] E)) = groundEnergy H + c := by
  have hev : ∀ μ : ℝ, HasEigenvalue ((H + (c : ℂ) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)
      (μ : ℂ) ↔ HasEigenvalue (H : E →ₗ[ℂ] E) ((μ - c : ℝ) : ℂ) := by
    intro μ
    rw [hasEigenvalue_iff, hasEigenvalue_iff, eigenspace_add_smul_one, Complex.ofReal_sub]
  have hset : {μ : ℝ | HasEigenvalue ((H + (c : ℂ) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)
      (μ : ℂ)} = (fun μ => μ + c) '' {μ : ℝ | HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)} := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_image, hev]
    exact ⟨fun h => ⟨μ - c, h, sub_add_cancel μ c⟩,
      fun ⟨ν, hν, hνμ⟩ => by rwa [← hνμ, add_sub_cancel_right]⟩
  have hbdd : BddBelow {μ : ℝ | HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)} :=
    ⟨-‖H‖, fun μ hμ => neg_norm_le_of_hasEigenvalue H hμ⟩
  rw [groundEnergy, hset]
  exact ((OrderIso.addRight c).map_csInf' hne hbdd).symm

/-- A real multiple `c` of the identity on a non-zero space has ground energy `c`. -/
theorem groundEnergy_smul_one [Nontrivial E] (c : ℝ) :
    groundEnergy ((c : ℂ) • (1 : E →L[ℂ] E)) = c := by
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : E)
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine hasEigenvalue_of_hasEigenvector (x := ψ) ⟨mem_eigenspace_iff.mpr ?_, hψ⟩
    simp
  · intro μ hμ
    obtain ⟨φ, hφ⟩ := hμ.exists_hasEigenvector
    have h := hφ.apply_eq_smul
    simp only [ContinuousLinearMap.coe_coe, smul_apply, one_apply_eq_self] at h
    have h1 : ((c : ℂ) - (μ : ℂ)) • φ = 0 := by rw [sub_smul, h, sub_self]
    have h2 := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hφ.2)
    exact (Complex.ofReal_injective h2).le

/-- An operator without real eigenvalues has ground energy `0`, by convention. -/
theorem groundEnergy_of_forall_not_hasEigenvalue (H : E →L[ℂ] E)
    (h : ∀ μ : ℝ, ¬ HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)) : groundEnergy H = 0 := by
  have h' : {μ : ℝ | HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)} = ∅ :=
    Set.eq_empty_of_forall_notMem h
  rw [groundEnergy, h', Real.sInf_empty]

end Shift

section Constants

variable {ι : Type*} [Fintype ι]

/-- Adding a real constant to an operator on `ℂ^ι` does not change whether it is Hermitian. -/
theorem isSelfAdjoint_add_smul_one_iff (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (c : ℝ) :
    IsSelfAdjoint (H + (c : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) ↔
      IsSelfAdjoint H := by
  have hc : IsSelfAdjoint ((c : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) :=
    (show IsSelfAdjoint (c : ℂ) from Complex.conj_ofReal c).smul
      (IsSelfAdjoint.one (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
  constructor
  · intro h
    have h1 := IsSelfAdjoint.sub (R := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) h hc
    rwa [add_sub_cancel_right] at h1
  · intro h
    exact IsSelfAdjoint.add (R := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) h hc

/-- Adding a real constant to a Hamiltonian on `ℂ^ι` does not change its ground states. -/
theorem groundSpace_add_smul_one (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (c : ℝ) :
    groundSpace (H + (c : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) =
      groundSpace H := by
  by_cases hH : IsSelfAdjoint H
  · rw [groundSpace_eq_eigenspace ((isSelfAdjoint_add_smul_one_iff H c).mpr hH),
      groundSpace_eq_eigenspace hH, eigenspace_add_smul_one]
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact Subsingleton.elim _ _
    · rw [groundEnergy_add_smul_one H c ⟨_, (isLeast_groundEnergy H hH).1⟩, Complex.ofReal_add,
        add_sub_cancel_right]
  · rw [groundSpace_of_not_isSelfAdjoint hH,
      groundSpace_of_not_isSelfAdjoint (mt (isSelfAdjoint_add_smul_one_iff H c).mp hH)]

/-- For a real multiple of the identity of `ℂ^ι` every vector is a ground state. -/
theorem groundSpace_smul_one (c : ℝ) :
    groundSpace ((c : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) = ⊤ := by
  have hc : IsSelfAdjoint ((c : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) :=
    (show IsSelfAdjoint (c : ℂ) from Complex.conj_ofReal c).smul
      (IsSelfAdjoint.one (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  · rw [groundSpace_eq_eigenspace hc, groundEnergy_smul_one, eq_top_iff]
    intro ψ _
    rw [mem_eigenspace_iff]
    simp

end Constants

/-! ### Sums of commuting projections -/

section CommutingProjections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An eigenvalue of a sum of commuting idempotents is a natural number, at most the number of
summands. -/
theorem exists_nat_of_apply_sum_eq_smul {κ : Type*} (P : κ → E →L[ℂ] E)
    (hP : ∀ i, IsIdempotentElem (P i)) (hc : ∀ i j, Commute (P i) (P j)) (s : Finset κ) (μ : ℂ)
    (φ : E) (hφ : φ ≠ 0) (h : (∑ i ∈ s, P i) φ = μ • φ) : ∃ n ≤ s.card, μ = n := by
  classical
  induction s using Finset.induction generalizing μ φ with
  | empty =>
    exact ⟨0, le_rfl, by simpa [hφ] using h.symm⟩
  | @insert a s has ih =>
    rw [Finset.sum_insert has, add_apply] at h
    have hcomm : (∑ i ∈ s, P i) (P a φ) = P a ((∑ i ∈ s, P i) φ) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
        (Commute.sum_left s _ _ fun i _ => hc i a).eq]
    have hs : (∑ i ∈ s, P i) φ = μ • φ - P a φ := eq_sub_of_add_eq' h
    have hPP : P a (P a φ) = P a φ := by rw [← mul_apply_eq_comp, (hP a).eq]
    rw [Finset.card_insert_of_notMem has]
    rcases eq_or_ne (P a φ) 0 with h0 | h0
    · obtain ⟨n, hn, rfl⟩ := ih μ φ hφ (by rw [hs, h0, sub_zero])
      exact ⟨n, hn.trans s.card.le_succ, rfl⟩
    · have hs' : (∑ i ∈ s, P i) (P a φ) = (μ - 1) • P a φ := by
        rw [hcomm, hs, map_sub, map_smul, hPP, sub_smul, one_smul]
      obtain ⟨n, hn, hμ⟩ := ih (μ - 1) (P a φ) h0 hs'
      exact ⟨n + 1, Nat.succ_le_succ hn, by rw [Nat.cast_succ, ← hμ, sub_add_cancel]⟩

end CommutingProjections

section Gap

variable {ι : Type*} [Fintype ι]

/-- A sum of commuting orthogonal projections has an energy gap of at least `1`, whatever the
number of summands and whether or not they have a common null vector: an energy level other than
the ground energy lies at least `1` above it. -/
theorem groundEnergy_add_one_le_of_commute [Nonempty ι] {κ : Type*} [Fintype κ]
    (P : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hP : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, Commute (P i) (P j)) {μ : ℝ}
    (hμ : HasEigenvalue ((∑ i, P i : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ))
    (hne : μ ≠ groundEnergy (∑ i, P i)) : groundEnergy (∑ i, P i) + 1 ≤ μ := by
  have hsa : IsSelfAdjoint (∑ i, P i) := isSelfAdjoint_sum (R := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) _ fun i _ => (hP i).isSelfAdjoint
  have hint : ∀ ν : ℝ, HasEigenvalue ((∑ i, P i : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (ν : ℂ) → ∃ n : ℕ, ν = n := by
    intro ν hν
    obtain ⟨φ, hφ⟩ := hν.exists_hasEigenvector
    obtain ⟨n, -, hn⟩ := exists_nat_of_apply_sum_eq_smul P (fun i => (hP i).isIdempotentElem) hc
      Finset.univ ν φ hφ.2 hφ.apply_eq_smul
    exact ⟨n, by exact_mod_cast hn⟩
  have hleast := isLeast_groundEnergy _ hsa
  have hlt : groundEnergy (∑ i, P i) < μ := lt_of_le_of_ne (hleast.2 hμ) (Ne.symm hne)
  obtain ⟨n, hn⟩ := hint μ hμ
  obtain ⟨m, hm⟩ := hint _ hleast.1
  rw [hm, hn] at hlt ⊢
  exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt) : m + 1 ≤ n)

/-- When commuting orthogonal projections have a common non-zero null vector, the states above
the ground space of their sum have energy at least `1`: an eigenvector that is not a ground state
has an energy `μ ≥ 1`. -/
theorem one_le_of_notMem_groundSpace [Nonempty ι] {κ : Type*} [Fintype κ]
    (P : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hP : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, Commute (P i) (P j)) (h0 : ∃ ψ, ψ ≠ 0 ∧ ∀ i, P i ψ = 0) {μ : ℝ}
    {φ : EuclideanSpace ℂ ι} (hφ : (∑ i, P i) φ = (μ : ℂ) • φ)
    (hnot : φ ∉ groundSpace (∑ i, P i)) : 1 ≤ μ := by
  have hE : groundEnergy (∑ i, P i) = 0 :=
    groundEnergy_sum_of_isPositive P (fun i => .of_isStarProjection (hP i)) h0
  have hφ0 : φ ≠ 0 := fun h => hnot (h ▸ Submodule.zero_mem _)
  have hne : μ ≠ groundEnergy (∑ i, P i) := fun h => hnot
    ((mem_groundSpace_iff (isSelfAdjoint_sum (R := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) _ fun i _ => (hP i).isSelfAdjoint) φ).mpr
      (by rw [hφ, h]))
  have h1 := groundEnergy_add_one_le_of_commute P hP hc
    (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hφ, hφ0⟩) hne
  rwa [hE, zero_add] at h1

end Gap

/-! ### Quadratic Hamiltonians of Majorana operators -/

section Quadratic

open Matrix
open scoped ComplexConjugate ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

variable (c : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)

omit [DecidableEq κ] in
/-- The adjoint of a combination `∑ zⱼ cⱼ` of Hermitian operators is `∑ conj zⱼ cⱼ`. -/
theorem star_sum_smul (hsa : ∀ j, IsSelfAdjoint (c j)) (z : κ → ℂ) :
    star (∑ j, z j • c j) = ∑ j, star (z j) • c j := by
  refine (star_sum (R := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) _ _).trans ?_
  exact Finset.sum_congr rfl fun j _ => by rw [star_smul, (hsa j).star_eq]

omit [Fintype κ] [DecidableEq κ] in
/-- Scalars come out of a composite of operators on `ℂ^ι`. -/
theorem smul_comp_smul (x y : ℂ) (f g : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    x • f * y • g = (x * y) • (f * g) := by
  refine ContinuousLinearMap.ext fun θ => ?_
  simp only [_root_.smul_apply, mul_apply_eq_comp, map_smul, smul_smul, mul_comm y x]

omit [Fintype κ] [DecidableEq κ] in
/-- A sum of scalars acts on an operator on `ℂ^ι` as the sum of the multiples. -/
theorem sum_smul_operator {τ : Type*} (s : Finset τ) (x : τ → ℂ)
    (f : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    (∑ i ∈ s, x i) • f = ∑ i ∈ s, x i • f :=
  Finset.sum_smul (R := ℂ) (M := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)

/-- For operators with `cⱼ cₖ + cₖ cⱼ = 2 δⱼₖ`, the anticommutator of `∑ zⱼ cⱼ` and `∑ wⱼ cⱼ` is
twice `∑ zⱼ wⱼ`. -/
theorem sum_smul_mul_add (hcl : ∀ j k, c j * c k + c k * c j = if j = k then 2 • 1 else 0)
    (z w : κ → ℂ) :
    (∑ j, z j • c j) * (∑ j, w j • c j) + (∑ j, w j • c j) * (∑ j, z j • c j) =
      (2 * (z ⬝ᵥ w)) • 1 := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun j k => (w j • c j) * _),
    ← Finset.sum_add_distrib, dotProduct, Finset.mul_sum,
    Finset.sum_smul (R := ℂ) (M := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ x, z j • c j * w x • c x + w x • c x * z j • c j =
      if j = x then (z j * w x) • ((2 : ℕ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
      else 0 := by
    intro x
    rw [smul_comp_smul, smul_comp_smul, mul_comm (w x) (z j)]
    refine (smul_add (z j * w x) _ _).symm.trans ?_
    rw [hcl]
    split_ifs
    · rfl
    · exact smul_zero _
  simp only [hterm]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ j), ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  push_cast
  ring

omit [DecidableEq κ] in
/-- A finite family of operators that square to zero and anticommute with each other has a common
non-zero null vector. -/
theorem exists_forall_apply_eq_zero [Nonempty ι] {τ : Type*}
    (a : τ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (ha : ∀ m n, a m * a n + a n * a m = 0) (s : Finset τ) :
    ∃ φ, φ ≠ 0 ∧ ∀ m ∈ s, a m φ = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨φ, hφ⟩ := exists_ne (0 : EuclideanSpace ℂ ι)
    exact ⟨φ, hφ, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨φ, hφ0, hφ⟩ := ih
    rcases eq_or_ne (a x φ) 0 with h | h
    · exact ⟨φ, hφ0, (Finset.forall_mem_insert _ _ _).mpr ⟨h, hφ⟩⟩
    · refine ⟨a x φ, h, (Finset.forall_mem_insert _ _ _).mpr ⟨?_, fun m hm => ?_⟩⟩
      · have h2 := DFunLike.congr_fun (ha x x) φ
        simp only [_root_.add_apply, mul_apply_eq_comp, _root_.zero_apply] at h2
        rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at h2
      · have h2 := DFunLike.congr_fun (ha m x) φ
        simp only [_root_.add_apply, mul_apply_eq_comp, _root_.zero_apply, hφ m hm, map_zero, add_zero] at h2
        exact h2

/-- Kitaev's condition for the ground states of a quadratic Hamiltonian. Let `cⱼ` be Majorana
operators, `A` a real skew-symmetric matrix without zero mode, `B` the real skew-symmetric square
root of `-1` that commutes with `A` and makes `-A B` positive definite, and `P = (1 - i B) / 2`.
The ground states of `(i / 4) ∑ Aⱼₖ cⱼ cₖ` are the vectors `ψ` with `∑ⱼ Pⱼₖ cⱼ ψ = 0` for every
`k`. -/
theorem mem_groundSpace_quadratic_iff [Nonempty ι] (hsa : ∀ j, IsSelfAdjoint (c j))
    (hcl : ∀ j k, c j * c k + c k * c j = if j = k then 2 • 1 else 0)
    (A B : Matrix κ κ ℝ) (hA : Aᵀ = -A) (hB : Bᵀ = -B) (hB2 : B * B = -1) (hAB : Commute A B)
    (hpos : ∀ y : κ → ℂ, y ≠ 0 → 0 < (star y ⬝ᵥ -(A * B).map Complex.ofReal *ᵥ y).re)
    (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ groundSpace ((Complex.I / 4) • ∑ j, ∑ k, (A j k : ℂ) • (c j * c k)) ↔
      ∀ k, ∑ j, ((1 / 2 : ℂ) • (1 - Complex.I • B.map Complex.ofReal)) j k • c j ψ = 0 := by
  let M : Matrix κ κ ℂ := Complex.I • A.map Complex.ofReal
  let S : Matrix κ κ ℂ := Complex.I • B.map Complex.ofReal
  have hskew : ∀ (X : Matrix κ κ ℝ), Xᵀ = -X →
      (Complex.I • X.map Complex.ofReal : Matrix κ κ ℂ).IsHermitian ∧
      (Complex.I • X.map Complex.ofReal : Matrix κ κ ℂ)ᵀ =
        -(Complex.I • X.map Complex.ofReal) ∧
      ∀ j k, conj ((Complex.I • X.map Complex.ofReal : Matrix κ κ ℂ) j k) =
        -(Complex.I • X.map Complex.ofReal : Matrix κ κ ℂ) j k := by
    intro X hX
    have h : ∀ j k, X k j = -X j k := fun j k => congrFun (congrFun hX j) k
    refine ⟨?_, ?_, fun j k => by simp⟩
    · ext j k
      simp [h j k]
    · ext j k
      simp [h j k]
  obtain ⟨hMh, hMt, hMc⟩ := hskew A hA
  obtain ⟨hSh, -, -⟩ := hskew B hB
  have hmap : ∀ X Y : Matrix κ κ ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun X Y =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have hS2 : S * S = 1 := by
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, ← hmap, hB2]
    ext j k
    by_cases hjk : j = k <;> simp [hjk, Matrix.one_apply]
  have hMS : M * S = -(A * B).map Complex.ofReal := by
    simp [M, S, smul_smul, Complex.I_mul_I, hmap]
  have hSM : S * M = M * S := by
    simp only [M, S, Matrix.smul_mul, Matrix.mul_smul, ← hmap, hAB.eq]
  -- eigenvectors of `M` of positive and of negative eigenvalue are eigenvectors of `S`
  have sign : ∀ (z : κ → ℂ) (μ ε : ℝ), M *ᵥ z = (μ : ℂ) • z → ε * ε = 1 → ε * μ < 0 →
      S *ᵥ z = (-ε : ℂ) • z := by
    intro z μ ε hz hε hμ
    have hy : S *ᵥ z + (ε : ℂ) • z = 0 := by
      by_contra hy
      have hSy : S *ᵥ (S *ᵥ z + (ε : ℂ) • z) = (ε : ℂ) • (S *ᵥ z + (ε : ℂ) • z) := by
        rw [mulVec_add, mulVec_smul, mulVec_mulVec, hS2, one_mulVec, smul_add, smul_smul,
          ← Complex.ofReal_mul, hε, Complex.ofReal_one, one_smul, add_comm]
      have hMy : M *ᵥ (S *ᵥ z + (ε : ℂ) • z) = (μ : ℂ) • (S *ᵥ z + (ε : ℂ) • z) := by
        rw [mulVec_add, mulVec_smul, mulVec_mulVec, ← hSM, ← mulVec_mulVec, hz, mulVec_smul,
          smul_comm, smul_add]
      have h := hpos _ hy
      rw [← hMS, ← mulVec_mulVec, hSy, mulVec_smul, hMy, smul_smul, dotProduct_smul,
        smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul] at h
      have hnn : 0 ≤ (star (S *ᵥ z + (ε : ℂ) • z) ⬝ᵥ (S *ᵥ z + (ε : ℂ) • z)).re :=
        (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).1
      nlinarith
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hy
  let l : κ → ℝ := hMh.eigenvalues
  let u : κ → κ → ℂ := fun m => ⇑(hMh.eigenvectorBasis m)
  have hu : ∀ m, M *ᵥ u m = (l m : ℂ) • u m := fun m => by
    rw [Complex.coe_smul]
    exact hMh.mulVec_eigenvectorBasis m
  have horth : ∀ m n, u m ⬝ᵥ star (u n) = if n = m then 1 else 0 := fun m n => by
    have h := orthonormal_iff_ite.mp hMh.eigenvectorBasis.orthonormal n m
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    exact h
  have hexp : ∀ z : κ → ℂ, z = ∑ m, (z ⬝ᵥ star (u m)) • u m := fun z => by
    have h := congrArg (fun v : EuclideanSpace ℂ κ => ⇑v)
      (hMh.eigenvectorBasis.sum_repr' (WithLp.toLp 2 z)).symm
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct] at h
    exact h
  have hl : ∀ m, l m ≠ 0 := by
    intro m h0
    have hz : M *ᵥ u m = 0 := by rw [hu m, h0, Complex.ofReal_zero, zero_smul]
    have hne : u m ≠ 0 := fun h => hMh.eigenvectorBasis.orthonormal.ne_zero m (by
      ext j
      exact congrFun h j)
    have h := hpos (u m) hne
    rw [← hMS, ← hSM, ← mulVec_mulVec, hz, mulVec_zero, dotProduct_zero] at h
    simp at h
  -- the annihilation operators
  let w : κ → κ → ℂ := fun m => if l m < 0 then u m else star (u m)
  have hw : ∀ m, M *ᵥ w m = ((-|l m| : ℝ) : ℂ) • w m := by
    intro m
    by_cases hm : l m < 0
    · simp only [w, if_pos hm, abs_of_neg hm, neg_neg, hu]
    · simp only [w, if_neg hm, abs_of_nonneg (not_lt.mp hm)]
      ext j
      have h := congrArg conj (congrFun (hu m) j)
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hMc,
        neg_mul, Finset.sum_neg_distrib, Complex.conj_ofReal, M] at h
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply, RCLike.star_def,
        Complex.ofReal_neg, neg_mul]
      rw [← h, neg_neg]
  have hiso : ∀ m n, w m ⬝ᵥ w n = 0 := by
    intro m n
    have h : w m ⬝ᵥ M *ᵥ w n = -((M *ᵥ w m) ⬝ᵥ w n) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hMt, neg_mulVec, neg_dotProduct]
    rw [hw, hw, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      eq_neg_iff_add_eq_zero, ← add_mul, ← Complex.ofReal_add] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (by
      linarith [abs_pos.mpr (hl m), abs_pos.mpr (hl n)]))
  let a : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := fun m => ∑ j, w m j • c j
  have hanti : ∀ m n, a m * a n + a n * a m = 0 := fun m n => by
    rw [sum_smul_mul_add c hcl, hiso, mul_zero]
    exact zero_smul ℂ (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
  let T : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    fun m => ((|l m| / 4 : ℝ) : ℂ) • (star (a m) * a m)
  let C : ℝ := ∑ m, if l m < 0 then l m / 2 else 0
  -- the Hamiltonian in terms of them
  have hH : (Complex.I / 4) • ∑ j, ∑ k, (A j k : ℂ) • (c j * c k) =
      ∑ m, T m + (C : ℂ) • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
    have hspec : ∀ j k, M j k = ∑ m, (l m : ℂ) * u m j * star (u m k) := by
      intro j k
      have h := congrFun (congrArg (M *ᵥ ·) (hexp (Pi.single k 1))) j
      simp only [mulVec_single, mulVec_sum, mulVec_smul, hu, Finset.sum_apply, Pi.smul_apply,
        single_dotProduct, Pi.star_apply, one_mul, smul_eq_mul, MulOpposite.op_one, one_smul,
        Matrix.col_apply] at h
      rw [h]
      exact Finset.sum_congr rfl fun m _ => by ring
    have h1 : (Complex.I / 4) • ∑ j, ∑ k, (A j k : ℂ) • (c j * c k) =
        ∑ m, ((l m / 4 : ℝ) : ℂ) • ((∑ j, u m j • c j) * ∑ j, star (u m j) • c j) := by
      have hterm : ∀ m j k, ((l m / 4 : ℝ) : ℂ) • (u m j • c j * star (u m k) • c k) =
          (((l m / 4 : ℝ) : ℂ) * (u m j * star (u m k))) • (c j * c k) := fun m j k => by
        rw [smul_comp_smul, smul_smul]
      simp only [Finset.sum_mul_sum, Finset.smul_sum, smul_smul, hterm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      have h := hspec j k
      simp only [M, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h
      calc Complex.I / 4 * (A j k : ℂ) = (Complex.I * (A j k : ℂ)) / 4 := by ring
        _ = _ := by
          rw [h, Finset.sum_div]
          exact Finset.sum_congr rfl fun m _ => by push_cast; ring
    rw [h1, Complex.ofReal_sum, sum_smul_operator, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : l m < 0
    · have h2 := sum_smul_mul_add c hcl (u m) (star (u m))
      rw [horth, if_pos rfl] at h2
      simp only [Pi.star_apply] at h2
      simp only [T, a, w, if_pos hm, abs_of_neg hm, star_sum_smul c hsa]
      rw [eq_sub_of_add_eq h2, smul_sub, smul_smul, sub_eq_neg_add, ← neg_smul]
      push_cast
      ring_nf
    · simp only [T, a, w, if_neg hm, abs_of_nonneg (not_lt.mp hm), star_sum_smul c hsa,
        Pi.star_apply, star_star, Complex.ofReal_zero]
      refine ((congrArg (_ + ·) (zero_smul ℂ (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))).trans ?_).symm
      exact add_zero _
  have hT : ∀ m, (T m).IsPositive := fun m => by
    refine ContinuousLinearMap.IsPositive.smul_of_nonneg ?_
      (Complex.zero_le_real.mpr (by positivity))
    simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
      ContinuousLinearMap.isPositive_adjoint_comp_self (a m)
  have hTker : ∀ m φ, T m φ = 0 ↔ a m φ = 0 := by
    intro m φ
    have hc0 : ((|l m| / 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero (abs_ne_zero.mpr (hl m)) four_ne_zero)
    simp only [T, _root_.smul_apply, smul_eq_zero_iff_right hc0, mul_apply_eq_comp]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    have h2 := congrArg (fun v => inner ℂ φ v) h
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_zero_right, inner_self_eq_zero] at h2
    exact h2
  obtain ⟨φ, hφ0, hφ⟩ := exists_forall_apply_eq_zero a hanti Finset.univ
  rw [hH, groundSpace_add_smul_one, mem_groundSpace_sum_of_isPositive T hT
    ⟨φ, hφ0, fun m => (hTker m φ).mpr (hφ m (Finset.mem_univ m))⟩]
  simp only [hTker]
  -- the negative eigenspace of `M` is the range of `P = (1 - S) / 2`
  have hPv : ∀ (z : κ → ℂ) (θ : EuclideanSpace ℂ ι),
      (∑ j, z j • c j) θ = ∑ j, z j • c j θ := fun z θ => by simp [_root_.sum_apply]
  constructor
  · intro h k
    let v : κ → ℂ := fun j => ((1 / 2 : ℂ) • (1 - S)) j k
    have hv : S *ᵥ v = -v := by
      have hv' : v = ((1 / 2 : ℂ) • (1 - S)) *ᵥ Pi.single k 1 := by
        ext j
        simp [v]
      rw [hv', mulVec_mulVec, Matrix.mul_smul, mul_sub, hS2, mul_one, ← neg_mulVec, ← smul_neg,
        neg_sub]
    have hzero : ∀ m, v ⬝ᵥ star (u m) ≠ 0 → l m < 0 := by
      intro m hm
      by_contra hneg
      have hlm : 0 < l m := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm (hl m))
      have hSu := sign (u m) (l m) (-1) (hu m) (by norm_num) (by linarith)
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_smul] at hSu
      have h3 : v ⬝ᵥ star (u m) = (S *ᵥ v) ⬝ᵥ star (u m) := by
        conv_lhs => rw [← hSu]
        rw [star_mulVec, hSh.eq, ← dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
      rw [hv, neg_dotProduct] at h3
      exact hm (by linear_combination h3 / 2)
    change ∑ j, v j • c j ψ = 0
    rw [← hPv, hexp v]
    rw [hPv]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← Finset.smul_sum, ← hPv]
    rcases eq_or_ne (v ⬝ᵥ star (u m)) 0 with h0 | h0
    · rw [h0, zero_smul]
    · have h1 := h m
      simp only [a, w, if_pos (hzero m h0)] at h1
      rw [h1, smul_zero]
  · intro h m
    have hSw := sign (w m) (-|l m|) 1 (hw m) (by norm_num)
      (by linarith [abs_pos.mpr (hl m)])
    simp only [Complex.ofReal_one, neg_smul, one_smul] at hSw
    have hfix : ((1 / 2 : ℂ) • (1 - S)) *ᵥ w m = w m := by
      rw [smul_mulVec, sub_mulVec, one_mulVec, hSw, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
      norm_num
    change (∑ j, w m j • c j) ψ = 0
    rw [hPv, ← hfix]
    simp only [mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [mul_comm _ (w m k), mul_smul]
    rw [← Finset.smul_sum]
    exact (congrArg (w m k • ·) (h k)).trans (smul_zero _)

/-- The Pauli operators `σˣ` and `σʸ` of one qubit are Majorana operators; for
`A = [[0, ε], [-ε, 0]]` with `ε > 0` and `B = [[0, 1], [-1, 0]]` the condition of
`mem_groundSpace_quadratic_iff` singles out the line of `|0⟩`, as does the Hamiltonian `-(ε/2) σᶻ`
that this quadratic Hamiltonian equals. -/
theorem mem_groundSpace_quadratic_one_qubit {ε : ℝ} (hε : 0 < ε)
    (ψ : EuclideanSpace ℂ (Unit → ZMod 2)) :
    ψ ∈ groundSpace ((Complex.I / 4) • ∑ j, ∑ k, ((!![0, ε; -ε, 0] j k : ℝ) : ℂ) •
        (![pauliX (), pauliY ()] j * ![pauliX (), pauliY ()] k)) ↔ ψ.ofLp 1 = 0 := by
  rw [mem_groundSpace_quadratic_iff ![pauliX (), pauliY ()] ?_ ?_ _ !![0, 1; -1, 0]]
  · have h2 : ∀ x : Unit → ZMod 2, x = 0 ∨ x = 1 := fun x =>
      (PauliTest.bit_cases (x ())).imp (fun h => funext fun _ => h) fun h => funext fun _ => h
    simp only [Fin.forall_fin_two, Fin.sum_univ_two]
    simp [PiLp.ext_iff, PauliTest.pauliX_apply, PauliTest.pauliY_apply]
    have h10 : (1 : Unit → ZMod 2) + Pi.single () 1 = 0 := funext fun _ => by
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.one_apply, Pi.zero_apply]; decide
    have h01 : (0 : Unit → ZMod 2) + Pi.single () 1 = 1 := funext fun _ => by simp
    refine ⟨fun h => ?_, fun h => ⟨fun i => ?_, fun i => ?_⟩⟩
    · have h0 := h.1 0
      rw [h01] at h0
      simp only [Pi.zero_apply, ZMod.val_zero, pow_zero, mul_one] at h0
      linear_combination h0 + (1 / 2 : ℂ) * ψ.ofLp 1 * Complex.I_mul_I
    all_goals rcases h2 i with rfl | rfl
    all_goals simp only [h01, h10, h, Pi.zero_apply, Pi.one_apply, ZMod.val_zero, ZMod.val_one,
      pow_zero, pow_one]
    · ring
    · linear_combination (1 / 2 : ℂ) * ψ.ofLp 0 * Complex.I_mul_I
    · ring
    · ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · unfold Commute SemiconjBy
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro y hy
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    obtain h | h : 0 < Complex.normSq (y 0) ∨ 0 < Complex.normSq (y 1) := by
      by_contra! h
      exact hy (funext <| Fin.forall_fin_two.mpr
        ⟨Complex.normSq_eq_zero.mp (le_antisymm h.1 (Complex.normSq_nonneg _)),
          Complex.normSq_eq_zero.mp (le_antisymm h.2 (Complex.normSq_nonneg _))⟩)
    all_goals
      have h' := mul_pos hε h
      rw [Complex.normSq_apply] at h'
      nlinarith [mul_nonneg hε.le (mul_self_nonneg (y 0).re),
        mul_nonneg hε.le (mul_self_nonneg (y 0).im), mul_nonneg hε.le (mul_self_nonneg (y 1).re),
        mul_nonneg hε.le (mul_self_nonneg (y 1).im)]
  · exact Fin.forall_fin_two.mpr ⟨PauliTest.star_pauliX (), PauliTest.star_pauliY ()⟩
  · have hxy : pauliX () * pauliY () + pauliY () * pauliX () = 0 :=
      add_eq_zero_iff_eq_neg.mpr (PauliTest.pauliX_mul_pauliY_eq_neg ())
    have hyx : pauliY () * pauliX () + pauliX () * pauliY () = 0 := (add_comm _ _).trans hxy
    simp [Fin.forall_fin_two, PauliTest.pauliX_mul_self, PauliTest.pauliY_mul_self, hxy, hyx,
      one_add_one_eq_two]

end Quadratic

end GroundSpaceTest

end Quantum
