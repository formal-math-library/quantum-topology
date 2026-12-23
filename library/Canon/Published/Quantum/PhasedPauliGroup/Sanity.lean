import Canon.Lemmas.Checks.Quantum.StabilizerCode
import Canon.Published.Quantum.PhasedPauliGroup

/-!
# Tests for the Pauli group with arbitrary phases

The members are the operators `γ P₁ ⊗ ⋯ ⊗ Pₙ` with a phase `γ` and factors `I, σˣ, σʸ, σᶻ`.  The
group is the first level of the Clifford hierarchy, and two members commute or anticommute.  It
contains the finite Pauli group and every phase, and so it is larger.  The phase gate `diag(1, i)`
is not a member.
-/

namespace Published.Quantum.PhasedPauliGroupSanity

open _root_.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary operator that is a multiple of another one is so by a number of absolute value `1`. -/
theorem norm_eq_one_of_eq_smul {W P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} {γ : ℂ}
    (h : (W : QubitSpace ι →L[ℂ] QubitSpace ι) = γ • (P : QubitSpace ι →L[ℂ] QubitSpace ι)) :
    ‖γ‖ = 1 := by
  have h1 := congrArg norm h
  rw [norm_smul, CStarRing.norm_coe_unitary, CStarRing.norm_coe_unitary, mul_one] at h1
  exact h1.symm

/-- The members are the operators `γ P₁ ⊗ ⋯ ⊗ Pₙ` with `|γ| = 1` and each factor one of the matrices
`I, σˣ, σʸ, σᶻ`. -/
theorem mem_iff_tensorOp (W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    W ∈ phasedPauliGroup ι ↔ ∃ (γ : ℂ) (u : ι → Matrix (ZMod 2) (ZMod 2) ℂ), ‖γ‖ = 1 ∧
      (∀ j, u j ∈ ({1, sigmaX, sigmaY, sigmaZ} : Set (Matrix (ZMod 2) (ZMod 2) ℂ))) ∧
        (W : QubitSpace ι →L[ℂ] QubitSpace ι) = γ • tensorOp u := by
  constructor
  · rintro ⟨γ, P, hP, hW⟩
    obtain ⟨a, u, hu, hPu⟩ := (Checks.mem_pauliGroup_iff_tensorOp P).mp hP
    refine ⟨γ * Complex.I ^ a, u, ?_, hu, by rw [hW, hPu, smul_smul]⟩
    rw [norm_mul, norm_eq_one_of_eq_smul hW, norm_pow, Complex.norm_I, one_pow, one_mul]
  · rintro ⟨γ, u, -, hu, hW⟩
    simp only [← Checks.exists_eq_pauliFactor_iff] at hu
    choose x z hxz using hu
    obtain ⟨b, hb⟩ := Checks.exists_tensorOp_pauliFactor x z
    refine ⟨γ * Complex.I ^ b,
      ⟨pauliXString x * pauliZString z, pauliXString_mul_pauliZString_mem_unitary x z⟩,
      ⟨0, x, z, by simp⟩, ?_⟩
    rw [hW, funext hxz, hb, smul_smul]
    rfl

/-- The group is the first level of the Clifford hierarchy. -/
theorem coe_eq_cliffordHierarchy_one :
    (phasedPauliGroup ι : Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))) =
      cliffordHierarchy ι 1 :=
  rfl

/-- The finite Pauli group, with the phases `1, i, -1, -i`, is a subgroup. -/
theorem pauliGroup_le : pauliGroup ι ≤ phasedPauliGroup ι := fun P hP =>
  ⟨1, P, hP, (one_smul ℂ _).symm⟩

/-- Every unitary scalar is a member. -/
theorem mem_of_eq_smul_one {W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} {γ : ℂ}
    (h : (W : QubitSpace ι →L[ℂ] QubitSpace ι) = γ • 1) : W ∈ phasedPauliGroup ι :=
  ⟨γ, 1, one_mem _, h⟩

/-- The members are the unitary multiples of the operators `X(x) Z(z)`. -/
theorem mem_iff_pauliString (W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    W ∈ phasedPauliGroup ι ↔ ∃ (γ : ℂ) (x z : ι → ZMod 2),
      (W : QubitSpace ι →L[ℂ] QubitSpace ι) = γ • pauliString x z := by
  constructor
  · rintro ⟨γ, P, ⟨a, x, z, hP⟩, hW⟩
    exact ⟨γ * Complex.I ^ a, x, z, by rw [hW, hP, smul_smul]; rfl⟩
  · rintro ⟨γ, x, z, hW⟩
    exact ⟨γ, ⟨pauliString x z, pauliXString_mul_pauliZString_mem_unitary x z⟩,
      ⟨0, x, z, (one_smul ℂ _).symm⟩, hW⟩

/-- Two members commute or anticommute. -/
theorem mul_eq_or_eq_neg {P Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hP : P ∈ phasedPauliGroup ι) (hQ : Q ∈ phasedPauliGroup ι) :
    P * Q = Q * P ∨ P * Q = -(Q * P) := by
  obtain ⟨γ, x, z, hP⟩ := (mem_iff_pauliString P).mp hP
  obtain ⟨γ', x', z', hQ⟩ := (mem_iff_pauliString Q).mp hQ
  have h : ((P * Q : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι) =
      bitSign (z ⬝ᵥ x' + z' ⬝ᵥ x) • ((Q * P : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι) := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hP, hQ, smul_mul_smul_comm, smul_mul_smul_comm,
      pauliString_mul_comm, smul_smul, smul_smul]
    congr 1
    ring
  rcases bit_eq_zero_or_one (z ⬝ᵥ x' + z' ⬝ᵥ x) with h0 | h0
  · exact Or.inl (Subtype.ext (by rw [h, h0, bitSign_zero, one_smul]))
  · refine Or.inr (Subtype.ext (h.trans ?_))
    rw [h0, bitSign_one]
    exact neg_one_smul ℂ ((Q * P : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι)

/-- The phase `3/5 + 4i/5` is a member, and it is not in the finite Pauli group. -/
theorem exists_phase_notMem_pauliGroup : ∃ W ∈ phasedPauliGroup (Fin 1), W ∉ pauliGroup (Fin 1) ∧
    (W : QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)) = (3 / 5 + 4 / 5 * Complex.I : ℂ) • 1 := by
  have h : star (3 / 5 + 4 / 5 * Complex.I : ℂ) * (3 / 5 + 4 / 5 * Complex.I) = 1 := by
    norm_num [Complex.ext_iff]
  refine ⟨⟨(3 / 5 + 4 / 5 * Complex.I : ℂ) • 1, ?_⟩, mem_of_eq_smul_one rfl, ?_, rfl⟩
  · rw [Unitary.mem_iff, star_smul, star_one, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm _ (star _), h, mul_one, one_smul]
    exact ⟨rfl, rfl⟩
  · rintro ⟨a, x, z, hW⟩
    have h1 := (smul_pauliString_inj (x := 0) (z := 0) (fun h0 => by simp [h0] at h)
      ((congrArg _ pauliString_zero).trans hW)).2.2
    have h2 := congrArg (· ^ 4) h1
    simp only [← pow_mul, mul_comm a 4] at h2
    rw [pow_mul, Complex.I_pow_four, one_pow] at h2
    norm_num [Complex.ext_iff, pow_succ] at h2

/-- The phase gate `diag(1, i)` on one qubit. -/
noncomputable def phaseGate : unitary (QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)) :=
  ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun s => if s 0 = 0 then 1 else Complex.I), by
    have h : ∀ s : Fin 1 → ZMod 2, star (if s 0 = 0 then 1 else Complex.I) *
        (if s 0 = 0 then 1 else Complex.I) = 1 := fun s => by split <;> simp
    rw [Unitary.mem_iff, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [Pi.star_apply, h, mul_comm _ (star _), Matrix.diagonal_one, map_one, and_self]⟩

/-- The phase gate is not a member. -/
theorem phaseGate_notMem : phaseGate ∉ phasedPauliGroup (Fin 1) := by
  rw [mem_iff_pauliString]
  rintro ⟨γ, x, z, h⟩
  have key : ∀ s : Fin 1 → ZMod 2,
      EuclideanSpace.single s (if s 0 = 0 then 1 else Complex.I) =
        EuclideanSpace.single (s + x) (γ * bitSign (z ⬝ᵥ s)) := fun s => by
    rw [← smul_pauliString_single, ← h]
    ext y
    simp only [phaseGate, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, PiLp.single_apply]
    by_cases hy : y = s <;> simp [hy]
  have h0 := congrArg (fun ψ => ψ.ofLp 0) (key 0)
  have h1 := congrArg (fun ψ => ψ.ofLp 1) (key 1)
  simp only [PiLp.single_apply, Pi.zero_apply, Pi.one_apply, if_true, one_ne_zero, if_false,
    zero_add, dotProduct_zero, bitSign_zero, mul_one] at h0 h1
  have hx : (0 : Fin 1 → ZMod 2) = x := by
    by_contra hx
    exact one_ne_zero (h0.trans (if_neg hx))
  rw [if_pos hx] at h0
  rw [← hx, add_zero, if_pos rfl, ← h0, one_mul] at h1
  rcases bit_eq_zero_or_one (z ⬝ᵥ 1) with h2 | h2 <;>
    simp [h2, bitSign_one, Complex.ext_iff] at h1

end Published.Quantum.PhasedPauliGroupSanity
