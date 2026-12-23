import Canon.Published.Quantum.GappedGroundVector
import Canon.Lemmas.Links.Quantum.SpectralGap
import Canon.Quantum.HallConductance

/-!
# Tests for gapped ground states

* In terms of energies: the energy of `Ψ` is an eigenvalue, and the mean energy of the unit vectors
  orthogonal to `Ψ` is at least `Δ` higher.
* For an operator on `ℂ^ι` this says that the ground level is simple with the gap `Δ`, and that `Ψ`
  is a unit vector in it.
* The operator `-|Ψ⟩⟨Ψ|` has the ground state `Ψ` with the gap `1` and no larger one; `Ψ` is not the
  ground state of `|Ψ⟩⟨Ψ|`, and a multiple of the identity has no gapped ground state when the space
  has more than one dimension.
* Two gapped ground states of one Hamiltonian differ by a phase.
-/

namespace Published.Quantum

open scoped InnerProductSpace

namespace GappedGroundVectorTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : E →L[ℂ] E} {Ψ Φ : E} {Δ : ℝ}

/-- The gap read off the mean energies: a unit vector orthogonal to the ground state has a mean
energy at least `Δ` above that of the ground state. -/
theorem isGappedGroundVector_iff :
    IsGappedGroundVector H Ψ Δ ↔ IsSelfAdjoint H ∧ ‖Ψ‖ = 1 ∧ 0 < Δ ∧ ∃ E₀ : ℝ,
      H Ψ = (E₀ : ℂ) • Ψ ∧ ∀ φ, ⟪Ψ, φ⟫_ℂ = 0 → (E₀ + Δ) * ‖φ‖ ^ 2 ≤ (⟪φ, H φ⟫_ℂ).re := by
  constructor
  · rintro ⟨h1, h2, h3, E₀, h4, h5⟩
    refine ⟨h1, h2, h3, E₀, ?_, fun φ hφ => le_inner_of_gap h1 h3 h5 ?_⟩
    · exact Module.End.mem_eigenspace_iff.mp (h4 ▸ Submodule.mem_span_singleton_self Ψ)
    · rw [h4, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hφ
  · rintro ⟨h1, h2, h3, E₀, h4, h5⟩
    exact ⟨h1, h2, h3, E₀, gap_of_le_inner h1 h2 h3 h4 h5⟩

/-- The ground states of one gapped Hamiltonian differ by a phase. -/
theorem exists_phase {Δ' : ℝ} (h : IsGappedGroundVector H Ψ Δ)
    (h' : IsGappedGroundVector H Φ Δ') : ∃ c : ℂ, ‖c‖ = 1 ∧ Φ = c • Ψ := by
  obtain ⟨h1, h2, h3, E₀, h4, h5⟩ := isGappedGroundVector_iff.mp h
  obtain ⟨-, h2', h3', E₁, h4', h5'⟩ := isGappedGroundVector_iff.mp h'
  have h6 : E₁ = E₀ := by
    by_contra hne
    have h7 : ⟪H Ψ, Φ⟫_ℂ = ⟪Ψ, H Φ⟫_ℂ := h1.isSymmetric Ψ Φ
    rw [h4, h4', inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h7
    have h8 : ⟪Ψ, Φ⟫_ℂ = 0 := by
      by_contra h0
      exact hne (Complex.ofReal_injective (mul_right_cancel₀ h0 h7)).symm
    have h9 := h5 Φ h8
    have h9' := h5' Ψ (inner_eq_zero_symm.mp h8)
    rw [h4', inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
      inner_self_eq_norm_sq, h2'] at h9
    rw [h4, inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
      inner_self_eq_norm_sq, h2] at h9'
    linarith
  have h7 : Φ ∈ Module.End.eigenspace (H : E →ₗ[ℂ] E) (E₀ : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr (h6 ▸ h4')
  rw [(gap_of_le_inner h1 h2 h3 h4 h5).1] at h7
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h7
  exact ⟨c, by simpa [norm_smul, h2] using h2', rfl⟩

/-- The operator `-|Ψ⟩⟨Ψ|` has the ground state `Ψ`, with the gap `1`. -/
theorem isGappedGroundVector_neg_projection (hΨ : ‖Ψ‖ = 1) :
    IsGappedGroundVector (-(ℂ ∙ Ψ).starProjection) Ψ 1 := by
  refine isGappedGroundVector_iff.mpr ⟨(isSelfAdjoint_starProjection _).neg, hΨ, one_pos, -1, ?_,
    fun φ hφ => ?_⟩
  · simp [Submodule.starProjection_unit_singleton ℂ hΨ, inner_self_eq_norm_sq_to_K, hΨ]
  · simp [Submodule.starProjection_unit_singleton ℂ hΨ, hφ]

/-- The mean energy of a unit vector orthogonal to the ground state is at least `Δ` above that of
the ground state. -/
theorem le_inner (h : IsGappedGroundVector H Ψ Δ) (h0 : ⟪Ψ, Φ⟫_ℂ = 0) :
    ((⟪Ψ, H Ψ⟫_ℂ).re + Δ) * ‖Φ‖ ^ 2 ≤ (⟪Φ, H Φ⟫_ℂ).re := by
  obtain ⟨-, hΨ, -, E₀, h4, h5⟩ := isGappedGroundVector_iff.mp h
  rw [h4, inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq, hΨ, one_pow, mul_one]
  exact h5 Φ h0

/-- The gap of `-|Ψ⟩⟨Ψ|` is not larger than `1`, on a space with more than one dimension. -/
theorem not_isGappedGroundVector_neg_projection (hΦ : Φ ≠ 0) (h : ⟪Ψ, Φ⟫_ℂ = 0) (hΔ : 1 < Δ) :
    ¬ IsGappedGroundVector (-(ℂ ∙ Ψ).starProjection) Ψ Δ := by
  intro h'
  have h1 := le_inner h' h
  have hn : 0 < ‖Φ‖ ^ 2 := by positivity
  simp [Submodule.starProjection_unit_singleton ℂ h'.norm_eq_one, inner_self_eq_norm_sq_to_K,
    h'.norm_eq_one, h] at h1
  nlinarith

/-- The highest level is not the ground level: `Ψ` is not the ground state of `|Ψ⟩⟨Ψ|`. -/
theorem not_isGappedGroundVector_projection (hΦ : Φ ≠ 0) (h : ⟪Ψ, Φ⟫_ℂ = 0) :
    ¬ IsGappedGroundVector (ℂ ∙ Ψ).starProjection Ψ Δ := by
  intro h'
  have h1 := le_inner h' h
  have hn : 0 < ‖Φ‖ ^ 2 := by positivity
  simp [Submodule.starProjection_unit_singleton ℂ h'.norm_eq_one, inner_self_eq_norm_sq_to_K,
    h'.norm_eq_one, h] at h1
  nlinarith [h'.pos]

/-- A multiple of the identity has no gapped ground state on a space with more than one
dimension. -/
theorem not_isGappedGroundVector_smul_one (hΦ : Φ ≠ 0) (h : ⟪Ψ, Φ⟫_ℂ = 0) (r : ℝ) :
    ¬ IsGappedGroundVector ((r : ℂ) • (1 : E →L[ℂ] E)) Ψ Δ := by
  intro h'
  have h1 := le_inner h' h
  have hn : 0 < ‖Φ‖ ^ 2 := by positivity
  have h2 : ∀ x, ((r : ℂ) • (1 : E →L[ℂ] E)) x = (r : ℂ) • x := fun _ => rfl
  rw [h2, h2, inner_smul_right, inner_smul_right, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, inner_self_eq_norm_sq, h'.norm_eq_one] at h1
  nlinarith [h'.pos]

/-- In a system with one state every unit vector is a ground state, and every positive number is a
gap. -/
theorem isGappedGroundVector_zero_iff (z : ℂ) (Δ : ℝ) :
    IsGappedGroundVector (0 : ℂ →L[ℂ] ℂ) z Δ ↔ ‖z‖ = 1 ∧ 0 < Δ := by
  refine ⟨fun h => ⟨h.norm_eq_one, h.pos⟩, fun h => isGappedGroundVector_iff.mpr
    ⟨IsSelfAdjoint.zero _, h.1, h.2, 0, by simp, fun φ hφ => ?_⟩⟩
  have hz : z ≠ 0 := fun h0 => by simp [h0] at h
  have h1 : φ = 0 := by simpa [hz] using hφ
  simp [h1]

/-- The two-level system with the Hamiltonian `|1⟩⟨1|` has the ground state `|0⟩`, with the gap `1`. -/
theorem isGappedGroundVector_two_levels :
    IsGappedGroundVector (ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) (EuclideanSpace.single 0 1) 1 := by
  refine isGappedGroundVector_iff.mpr ⟨?_, by simp, one_pos, 0, by simp, fun φ hφ => ?_⟩
  · refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => ?_
    simp [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, mul_comm]
  · have h0 : φ 0 = 0 := by simpa [EuclideanSpace.inner_single_left] using hφ
    rw [EuclideanSpace.norm_sq_eq]
    simp [h0, inner_smul_right, EuclideanSpace.inner_single_right, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

/-- A Hamiltonian is self-adjoint: the operator `|0⟩⟨1|` has no ground state, although `0` is its
only eigenvalue and `|0⟩` its only eigenvector. -/
theorem not_isGappedGroundVector_smulRight :
    ¬ IsGappedGroundVector (ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) (EuclideanSpace.single 0 1) 1 := by
  intro h
  have h1 := h.isSelfAdjoint.isSymmetric (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
  simp at h1

/-- For a finite system in coordinates: the ground level is simple with the gap `Δ`, and `Ψ` is a unit
vector in the ground space. -/
theorem isGappedGroundVector_iff_hasGappedUniqueGround {ι : Type*} [Fintype ι]
    {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {Ψ : EuclideanSpace ℂ ι} :
    IsGappedGroundVector H Ψ Δ ↔
      Quantum.HasGappedUniqueGround H Δ ∧ Ψ ∈ Quantum.groundSpace H ∧ ‖Ψ‖ = 1 := by
  have hspec : ∀ μ : ℝ, Module.End.HasEigenvalue
      (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ) ↔ μ ∈ spectrum ℝ H := fun μ => by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff, spectrum.mem_iff,
      Module.End.isUnit_iff, ContinuousLinearMap.isUnit_iff_bijective]
    have h : ⇑(algebraMap ℂ (Module.End ℂ (EuclideanSpace ℂ ι)) μ - H) =
        ⇑(algebraMap ℝ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) μ - H) := by
      funext x
      simp [Algebra.algebraMap_eq_smul_one]
    rw [h]
  constructor
  · rintro ⟨h1, h2, h3, E₀, h4, h5⟩
    have hΨ : Ψ ≠ 0 := fun h => by simp [h] at h2
    have h6 : E₀ ∈ spectrum ℝ H := (hspec E₀).mp fun h => hΨ <| by
      simpa [h4, Submodule.span_singleton_eq_bot] using h
    have h7 : Quantum.groundEnergy H = E₀ := by
      have h8 : {μ : ℝ | Module.End.HasEigenvalue
          (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ)} = spectrum ℝ H :=
        Set.ext hspec
      rw [Quantum.groundEnergy, h8]
      refine IsLeast.csInf_eq ⟨h6, fun μ hμ => ?_⟩
      rcases h5 hμ with rfl | h
      · exact le_rfl
      · exact (le_add_of_nonneg_right h3.le).trans h
    have h8 : Quantum.groundSpace H = ℂ ∙ Ψ := by
      rw [Quantum.groundSpace, if_pos h1, h7, h4]
    refine ⟨⟨h3, h8 ▸ finrank_span_singleton hΨ, fun μ hμ hne => ?_⟩,
      h8 ▸ Submodule.mem_span_singleton_self Ψ, h2⟩
    rw [h7] at hne ⊢
    exact (h5 ((hspec μ).mp hμ)).resolve_left hne
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    have hΨ : Ψ ≠ 0 := fun h => by simp [h] at h5
    have h6 : IsSelfAdjoint H := by
      by_contra h
      rw [Quantum.groundSpace, if_neg h, finrank_bot] at h2
      exact zero_ne_one h2
    have h7 : Quantum.groundSpace H = ℂ ∙ Ψ :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr h4)
        (by rw [finrank_span_singleton hΨ, h2])).symm
    refine ⟨h6, h5, h1, Quantum.groundEnergy H, ?_, fun μ hμ => ?_⟩
    · rw [← h7, Quantum.groundSpace, if_pos h6]
    · by_cases hne : μ = Quantum.groundEnergy H
      · exact Or.inl hne
      · exact Or.inr (h3 μ ((hspec μ).mpr hμ) hne)

end GappedGroundVectorTest

end Published.Quantum
