/-
Tests of the correctable sets of qubits of a stabilizer code.
-/
import Canon.Published.Stabilizer.Correctable
import Canon.Quantum.Stabilizer.Sanity

/-!
# Tests of correctable sets of qubits

* A set is correctable exactly when no nontrivial logical operator is supported on it, and exactly
  when it satisfies the conditions of Knill and Laflamme for the loss of its qubits: the code detects
  every operator on them.
* The empty set and every set of fewer qubits than the distance are correctable, and so is every
  subset of a correctable set; every set is correctable for a code that encodes no qubit.
* In the code of four qubits with the stabilizers `XXXX` and `ZZZZ` each qubit is correctable, and the
  first two qubits together are not.
-/

namespace Published.Stabilizer.CorrectableSanity

open Quantum Quantum.StabilizerTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))} {M : Set ι}

/-- A set of qubits is correctable exactly when no nontrivial logical operator is supported on it. -/
theorem isCorrectable_iff (hS : IsStabilizerGroup S) :
    IsCorrectable S M ↔ ∀ P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι), IsNontrivialLogical S P →
      ¬support (P : QubitSpace ι →L[ℂ] QubitSpace ι) ⊆ M := by
  refine ⟨fun h P hP hM => ?_, fun h P hP hM hl => ?_⟩
  · obtain ⟨c, hc⟩ := h P hP.1 hM fun ψ hψ => (mem_codeSpace_iff _).2 fun s hs => by
      rw [← mul_apply_eq_comp, ← Submonoid.coe_mul, ← (hP.2.1 s hs).eq, Submonoid.coe_mul,
        mul_apply_eq_comp, (mem_codeSpace_iff ψ).1 hψ s hs]
    exact not_detected_of_logical hS hP c (starProjection_mul_mul_eq_smul _ _ _
      fun φ _ ψ hψ => by rw [hc ψ hψ, inner_smul_right])
  · obtain ⟨c, hc⟩ := detected_of_not_logical hS hP fun h' => h P h' hM
    refine ⟨c, fun ψ hψ => ?_⟩
    have := congrArg (fun O : QubitSpace ι →L[ℂ] QubitSpace ι => O ψ) hc
    simpa [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.2 hψ,
      Submodule.starProjection_eq_self_iff.2 (hl ψ hψ)] using this

/-- A subset of a correctable set is correctable. -/
theorem isCorrectable_mono {M' : Set ι} (h : IsCorrectable S M) (hM : M' ⊆ M) :
    IsCorrectable S M' :=
  fun P hP hP' => h P hP (hP'.trans hM)

/-- The empty set is correctable. -/
theorem isCorrectable_empty {κ : Type} [Fintype κ] [DecidableEq κ]
    (S : Subgroup (unitary (QubitSpace κ →L[ℂ] QubitSpace κ))) : IsCorrectable S ∅ := by
  intro P hP hM _
  obtain ⟨a, x, z, rfl⟩ := (mem_pauliGroup_iff P).1 hP
  rw [support_pauliOp, Set.subset_empty_iff, Set.eq_empty_iff_forall_notMem] at hM
  obtain rfl : x = 0 := funext fun j => by simpa using (not_or.1 (hM j)).1
  obtain rfl : z = 0 := funext fun j => by simpa using (not_or.1 (hM j)).2
  exact ⟨Complex.I ^ a, fun ψ _ => by
    simp [coe_pauliOp, pauliXString_zero, pauliZString_zero]⟩

/-- When the code space is a line, so that no qubit is encoded, every set is correctable. -/
theorem isCorrectable_of_finrank_le_one {κ : Type} [Fintype κ] [DecidableEq κ]
    {S : Subgroup (unitary (QubitSpace κ →L[ℂ] QubitSpace κ))}
    (h : Module.finrank ℂ (stabilizerCodeSpace S) ≤ 1) (M : Set κ) : IsCorrectable S M := by
  intro P _ _ hl
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h
  obtain ⟨c, hc⟩ := hv ⟨(P : QubitSpace κ →L[ℂ] QubitSpace κ) v, hl v v.2⟩
  refine ⟨c, fun ψ hψ => ?_⟩
  obtain ⟨d, hd⟩ := hv ⟨ψ, hψ⟩
  have hc' : (P : QubitSpace κ →L[ℂ] QubitSpace κ) v = c • (v : QubitSpace κ) :=
    (congrArg Subtype.val hc).symm
  rw [show ψ = d • (v : QubitSpace κ) from (congrArg Subtype.val hd).symm, map_smul, hc', smul_comm]

/-- Every set of fewer qubits than the distance of the code is correctable. -/
theorem isCorrectable_of_lt_distance (hS : IsStabilizerGroup S)
    (h : (M.ncard : ℕ∞) < stabilizerDistance S) : IsCorrectable S M := by
  refine (isCorrectable_iff hS).2 fun P hP hM => ?_
  have h1 : (weight (P : QubitSpace ι →L[ℂ] QubitSpace ι) : ℕ∞) ≤ M.ncard := by
    exact_mod_cast Set.ncard_le_ncard hM M.toFinite
  exact ((iInf₂_le P hP).trans h1).not_gt h

/-- **The conditions of Knill and Laflamme for the loss of qubits.** A set of qubits is correctable
exactly when the code detects every operator that acts on these qubits only. -/
theorem isCorrectable_iff_detects (hS : IsStabilizerGroup S) (F : Finset ι) :
    IsCorrectable S (F : Set ι) ↔ ∀ O : QubitSpace ι →L[ℂ] QubitSpace ι, SupportedOn F O →
      ∃ c : ℂ, (stabilizerCodeSpace S).starProjection * O * (stabilizerCodeSpace S).starProjection =
        c • (stabilizerCodeSpace S).starProjection := by
  rw [isCorrectable_iff hS]
  refine ⟨fun h O hO => ?_, fun h P hP hF => ?_⟩
  · have h' : ∀ x z : ι → ZMod 2, ∃ c : ℂ, (stabilizerCodeSpace S).starProjection *
        (pauliCoeff O x z • (pauliOp 0 x z : QubitSpace ι →L[ℂ] QubitSpace ι)) *
        (stabilizerCodeSpace S).starProjection = c • (stabilizerCodeSpace S).starProjection := by
      intro x z
      by_cases hsub : ∀ j, x j ≠ 0 ∨ z j ≠ 0 → j ∈ F
      · obtain ⟨c, hc⟩ := detected_of_not_logical hS (pauliOp_mem 0 x z) fun hP => h _ hP (by
          rw [support_pauliOp]
          exact hsub)
        exact ⟨pauliCoeff O x z * c, by rw [mul_smul_comm, smul_mul_assoc, hc, smul_smul]⟩
      · push Not at hsub
        obtain ⟨j, hj, hjF⟩ := hsub
        exact ⟨0, by simp [pauliCoeff_eq_zero hO hjF hj]⟩
    choose c hc using h'
    refine ⟨∑ x, ∑ z, c x z, ?_⟩
    conv_lhs => rw [eq_sum_pauliCoeff O]
    simp only [Finset.mul_sum, Finset.sum_mul, hc, Finset.sum_smul]
  · obtain ⟨a, x, z, rfl⟩ := (mem_pauliGroup_iff _).1 hP.1
    rw [support_pauliOp] at hF
    obtain ⟨c, hc⟩ := h _ ((supportedOn_pauliOp a x z).mono fun j hj => hF (by simpa using hj))
    exact not_detected_of_logical hS hP c hc

/-- Each qubit of the code of four qubits is correctable. -/
theorem isCorrectable_singleton (i : Fin 4) :
    IsCorrectable (Subgroup.closure (Set.range fourGen)) {i} := by
  refine isCorrectable_of_lt_distance isStabilizerGroup_fourGen ?_
  rw [stabilizerDistance_fourGen, Set.ncard_singleton]
  norm_num

/-- The first two qubits of the code of four qubits are not correctable: the operator `XXII` acts on
them only, and changes the encoded state. -/
theorem not_isCorrectable_pair : ¬IsCorrectable (Subgroup.closure (Set.range fourGen)) {0, 1} :=
  fun h => (isCorrectable_iff isStabilizerGroup_fourGen).1 h _ isNontrivialLogical_four (by
    rw [support_pauliOp]
    intro j hj
    fin_cases j <;> simp_all)

end Published.Stabilizer.CorrectableSanity
