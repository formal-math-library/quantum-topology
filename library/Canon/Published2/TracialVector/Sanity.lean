/-
Tests for separating tracial vectors.
-/
import Canon.Lemmas.Links2.VonNeumann.MatrixCommutant
import Canon.Lemmas.Links2.VonNeumann.SeparatingVector
import Canon.Lemmas.Links2.VonNeumann.TracialVectorTrace
import Canon.Published2.TracialVector
import Canon.Subfactor.Witnesses.GroupVonNeumann

/-!
# Tests for separating tracial vectors

* the link with traces on a von Neumann algebra, and the form with a cyclic vector of the commutant;
* the von Neumann algebra of a discrete group;
* the square matrices acting on `ℂⁿ ⊗ ℂⁿ`, and the diagonal matrices;
* the algebra of all operators has no such vector.
-/

namespace Published2.TracialVectorSanity

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Link. A vector is a separating tracial vector exactly when its vector functional is a normal
faithful tracial state. -/
theorem isSeparatingTracialVector_iff_isTrace (M : VonNeumannAlgebra H) (ξ : H) :
    IsSeparatingTracialVector M ξ ↔ M.IsTrace fun x => ⟪ξ, x ξ⟫_ℂ :=
  Published2.isSeparatingTracialVector_iff_isTrace M ξ

/-- Property. Among the tracial unit vectors the separating ones are those that are cyclic for the
commutant. -/
theorem isSeparatingTracialVector_iff_dense (M : VonNeumannAlgebra H) (ξ : H) :
    IsSeparatingTracialVector M ξ ↔ ‖ξ‖ = 1 ∧
      (∀ x ∈ M, ∀ y ∈ M, ⟪ξ, (x * y) ξ⟫_ℂ = ⟪ξ, (y * x) ξ⟫_ℂ) ∧
        Dense {v : H | ∃ r ∈ M.commutant, r ξ = v} := by
  rw [← SeparatingVector.eq_zero_iff_dense]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Example. For the von Neumann algebra of a discrete group the vector of the neutral element is a
separating tracial vector. -/
theorem isSeparatingTracialVector_delta {G : Type*} [Group G] :
    IsSeparatingTracialVector (GroupVonNeumann.groupVN (⊤ : Subgroup G))
      (GroupVonNeumann.delta 1) :=
  (isSeparatingTracialVector_iff_isTrace _ _).mpr (GroupVonNeumann.isTrace_groupVN ⊤)

/-- Value. Let the square matrices `m` of size `n` act on `ℂⁿ ⊗ ℂⁿ` by `m ⊗ 1`.  Then the vector
`∑ cᵢ eᵢ ⊗ eᵢ` is a separating tracial vector exactly when every `cᵢ` has the length `1 / √n`. -/
theorem isSeparatingTracialVector_pairing_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (c : n → ℂ) :
    IsSeparatingTracialVector (MatrixCommutant.leftMatrices n) (MatrixCommutant.pairing c) ↔
      ∀ i, ‖c i‖ ^ 2 = 1 / Fintype.card n := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have key : ∀ i, (∀ j, ‖c j‖ = ‖c i‖) →
      ‖MatrixCommutant.pairing c‖ ^ 2 = Fintype.card n * ‖c i‖ ^ 2 := fun i h => by
    simp [MatrixCommutant.norm_pairing_sq, h]
  constructor
  · intro h i
    have := key i fun j => (MatrixCommutant.inner_pairing_comm_iff c).mp h.inner_mul_comm j i
    rw [h.norm_eq_one, one_pow] at this
    rw [eq_div_iff hn, mul_comm, ← this]
  · intro h
    have hc : ∀ i j, ‖c i‖ = ‖c j‖ := fun i j =>
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((h i).trans (h j).symm)
    refine ⟨?_, (MatrixCommutant.inner_pairing_comm_iff c).mpr hc,
      (MatrixCommutant.eq_zero_of_pairing_iff c).mpr fun i hi => ?_⟩
    · obtain ⟨i⟩ := ‹Nonempty n›
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, key i fun j => hc j i, h i,
        mul_one_div_cancel hn]
    · have := h i
      rw [hi, norm_zero, zero_pow two_ne_zero, eq_comm, one_div, inv_eq_zero] at this
      exact hn this

/-- Example and non-example. A unit vector of `ℂⁿ` is a separating tracial vector for the diagonal
matrices exactly when none of its coordinates vanishes. -/
theorem isSeparatingTracialVector_diagonal_iff {n : Type*} [Fintype n] [DecidableEq n]
    (ξ : EuclideanSpace ℂ n) (hξ : ‖ξ‖ = 1) :
    IsSeparatingTracialVector (MatrixCommutant.diagonalMatrices n) ξ ↔ ∀ i, ξ i ≠ 0 :=
  ⟨fun h => (MatrixCommutant.eq_zero_of_diagonal_iff ξ).mp h.eq_zero, fun h =>
    ⟨hξ, fun _ hx _ hy => by rw [MatrixCommutant.mul_comm_of_mem_diagonalMatrices hx hy],
      (MatrixCommutant.eq_zero_of_diagonal_iff ξ).mpr h⟩⟩

/-- Non-example. The algebra of all operators on a space of dimension at least two has no separating
tracial vector. -/
theorem not_isSeparatingTracialVector_of_forall_mem (M : VonNeumannAlgebra H) (hM : ∀ x, x ∈ M)
    (hH : 1 < Module.rank ℂ H) (ξ : H) : ¬ IsSeparatingTracialVector M ξ := by
  intro h
  obtain ⟨η, hη, hη'⟩ : ∃ η : H, η ≠ 0 ∧ ⟪η, ξ⟫_ℂ = 0 := by
    by_contra hne
    push Not at hne
    have h1 : (ℂ ∙ ξ)ᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv => by
      by_contra hv'
      exact hne v hv' (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv)
    have h2 : (ℂ ∙ ξ) = ⊤ := Submodule.orthogonal_eq_bot_iff.mp h1
    refine hH.not_ge ?_
    rw [← rank_top ℂ H, ← h2]
    exact (rank_span_le _).trans (by simp)
  have h1 := h.eq_zero ((innerSL ℂ η).smulRight η) (hM _) (by simp [hη'])
  have h2 := congrArg (fun T : H →L[ℂ] H => T η) h1
  simp [hη] at h2

end Published2.TracialVectorSanity
