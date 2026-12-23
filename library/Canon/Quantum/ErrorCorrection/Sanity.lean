import Canon.Quantum.ErrorCorrection
import Canon.Lemmas.Quantum.ErrorCorrection
import Canon.Lemmas.Quantum.LocalOperator
import Canon.Lemmas.ToricCode.Operators
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tests for error-correcting codes, the Knill–Laflamme conditions and the distance of a code

Detection of the `k`-local operators:

* in terms of matrix elements between code vectors;
* every code detects the `0`-local operators, the scalars; detection passes from `k` to smaller
  numbers; a code of dimension one detects everything, the whole space of a non-empty register
  does not detect the `1`-local operators, and neither does the repetition code (a phase flip);
* for `k` up to the number of qubits it is the condition on the `k`-local operators, and beyond
  it is detection of every operator;
* the toric code on the `L × L` torus detects the errors on `k` qubits exactly for `k < L`;
* five qubits are the fewest that hold a code of dimension two detecting the errors on two
  qubits: the five-qubit code does, and with `2 k` qubits or fewer no such code exists for `k`.

Error-correcting codes in the sense of Rowell and Wang, with an integer `k ≥ 0`:

* every subspace is one, with `k = 0`; the ground space of the toric code is one with `k`
  positive;
* the condition with an integer `k` that is positive and less than the number of qubits holds
  exactly for the codes whose distance is not `1`, on a register of at least two qubits.

The Knill–Laflamme conditions for the errors on at most `t` qubits:

* in terms of matrix elements: `⟪E₁ φ, E₂ ψ⟫ = c ⟪φ, ψ⟫` on the code;
* they always hold for `t = 0`, pass to smaller `t`, and hold for a code of dimension one;
* they hold if and only if the code detects the `k`-local operators for all `k ≤ 2 t`;
* on a register of at least two qubits they hold for some positive `t` exactly when the condition
  of Rowell and Wang holds for some `k ≥ 2` that is at most the number of qubits;
* the whole space and the repetition code fail them for `t = 1`;
* the toric code on the `L × L` torus satisfies them exactly for the `t` with `2 t < L`, that is
  for `t ≤ ⌊(L - 1) / 2⌋`, among the `t` with `2 t` at most the number of qubits.

The distance of a code, an extended natural number:

* the distance exceeds `k` exactly when the code detects the `j`-local operators for all `j ≤ k`;
  among the `k` up to the number of qubits, the code detects the `k`-local operators exactly for
  the `k` smaller than its distance; a finite distance is attained;
* the distance is infinite exactly when the code detects every operator, which happens exactly
  for the codes of dimension at most one, and otherwise lies between `1` and the number of
  qubits;
* the distance does not decrease on passing to a subcode;
* a code satisfies the Knill–Laflamme conditions for the errors on at most `t` qubits if and only
  if its distance exceeds `2 t`;
* the distance is `1` for the whole space (no protection), infinite for a code of dimension one
  and for the zero code (they detect everything), `1` for the repetition code spanned by the
  all-zero and the all-one basis states (a phase flip on one qubit is not detected) and `L` for
  the toric code on the `L × L` torus.
-/

namespace Quantum

namespace ErrorCorrectionTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Detection

/-- The identity `P O P = c P` in terms of matrix elements: `⟪φ, O ψ⟫ = c ⟪φ, ψ⟫` for all vectors
`φ`, `ψ` of the code. -/
theorem starProjection_mul_mul_eq_smul_iff_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (C : Submodule ℂ E) [C.HasOrthogonalProjection] (O : E →L[ℂ] E)
    (c : ℂ) :
    C.starProjection * O * C.starProjection = c • C.starProjection ↔
      ∀ φ ∈ C, ∀ ψ ∈ C, inner ℂ φ (O ψ) = c * inner ℂ φ ψ := by
  constructor
  · intro hc φ hφ ψ hψ
    have h1 := congrArg (fun T : E →L[ℂ] E => inner ℂ φ (T ψ)) hc
    simp only [mul_apply_eq_comp, smul_apply, Submodule.starProjection_eq_self_iff.mpr hψ,
      inner_smul_right] at h1
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hφ] at h1
    exact h1
  · exact starProjection_mul_mul_eq_smul C O c

/-- Detection in terms of matrix elements: for every operator `O` on at most `k` qubits there is a
constant `c` with `⟪φ, O ψ⟫ = c ⟪φ, ψ⟫` for all code vectors `φ` and `ψ`. -/
theorem detects_iff_inner (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] (k : ℕ) :
    Detects C k ↔
      ∀ O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
        (∃ j ≤ k, IsLocal j O) →
          ∃ c : ℂ, ∀ φ ∈ C, ∀ ψ ∈ C, inner ℂ φ (O ψ) = c * inner ℂ φ ψ := by
  simp only [Detects, starProjection_mul_mul_eq_smul_iff_inner]

/-- Every code detects the `0`-local operators, which are the scalar operators. -/
theorem detects_zero (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] : Detects C 0 := by
  rintro O ⟨j, hj, hO⟩
  obtain rfl := Nat.le_zero.mp hj
  obtain ⟨c, rfl⟩ := (isLocal_zero_iff O).mp hO
  exact ⟨c, starProjection_mul_smul_one_mul C c⟩

/-- The source's notion back: for `k` less than the number of qubits, and also for `k` equal to
it, detection on `k` qubits is the condition on the `k`-local operators, as an operator on fewer
qubits acts on `k` qubits as well. -/
theorem detects_iff_forall_isLocal (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Detects C k ↔
      ∀ O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2), IsLocal k O →
        ∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection := by
  refine ⟨fun h O hO => h O ⟨k, le_rfl, hO⟩, ?_⟩
  rintro h O ⟨j, hjk, S, rfl, hO⟩
  obtain ⟨T, hST, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hjk
    (by rwa [Finset.card_univ])
  exact h O ⟨T, hT, hO.mono hST⟩

/-- From the number of qubits on, detection is detection of every operator: it is never empty. -/
theorem detects_iff_forall_of_card_le (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {k : ℕ} (hk : Fintype.card ι ≤ k) :
    Detects C k ↔ ∀ O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
      ∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection :=
  ⟨fun h O => h O ⟨_, hk, isLocal_card O⟩, fun h O _ => h O⟩

/-- A code that detects the errors on `k` qubits detects those on `j` qubits for every `j ≤ k`. -/
theorem detects_of_le (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {j k : ℕ} (hjk : j ≤ k) (h : Detects C k) : Detects C j :=
  fun O ⟨i, hi, hO⟩ => h O ⟨i, hi.trans hjk, hO⟩

/-- A code that detects the errors on `k` qubits detects every operator supported on a set of at
most `k` qubits. -/
theorem exists_smul_of_detects_of_card_le (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {k : ℕ} (h : Detects C k)
    (S : Finset ι) (hS : S.card ≤ k)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2))
    (hO : SupportedOn S O) :
    ∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection :=
  h O ⟨S.card, hS, S, rfl, hO⟩

/-- A code of dimension one (or zero) detects the `k`-local operators for every `k`. -/
theorem detects_span_singleton (ψ : EuclideanSpace ℂ (ι → ZMod 2)) (k : ℕ) :
    Detects (Submodule.span ℂ {ψ}) k :=
  fun O _ => exists_starProjection_span_singleton_mul_mul_eq_smul ψ O

/-- The whole Hilbert space of a non-empty register, a code without redundancy, does not detect
the `1`-local operators. -/
theorem not_detects_top [Nonempty ι] :
    ¬ Detects (⊤ : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) 1 := by
  obtain ⟨e⟩ := ‹Nonempty ι›
  intro h
  have hloc : IsLocal 1 (pauliZString (Pi.single e 1) :
      EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :=
    ⟨{e}, Finset.card_singleton e, supportedOn_pauliZString _ _ fun i hi =>
      Pi.single_eq_of_ne (fun h => hi (Finset.mem_singleton.mpr h)) 1⟩
  refine not_exists_starProjection_mul_mul_eq_smul
    (⊤ : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) (pauliZString (Pi.single e 1))
    (v := EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ))
    (w := EuclideanSpace.single (Pi.single e 1 : ι → ZMod 2) (1 : ℂ)) trivial trivial
    (by simp) (by simp) (pauliZString_apply_single _ _ _) (pauliZString_apply_single _ _ _) ?_
    (h _ ⟨1, le_rfl, hloc⟩)
  norm_num

/-- Detection is not empty above the number of qubits: the whole space of a non-empty register
detects the errors on `k` qubits for `k = 0` only. -/
theorem detects_top_iff [Nonempty ι] (k : ℕ) :
    Detects (⊤ : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) k ↔ k = 0 :=
  ⟨fun h => Nat.eq_zero_of_not_pos fun hk => not_detects_top (detects_of_le _ hk h),
    fun hk => hk ▸ detects_zero _⟩

/-- The repetition code, spanned by the all-zero and the all-one basis states of a non-empty
register, does not detect the `1`-local operators: a phase flip `σᶻ` on one qubit acts on the
code as a logical operator. -/
theorem not_detects_repetition [Nonempty ι] :
    ¬ Detects (Submodule.span ℂ
      {EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ), EuclideanSpace.single (fun _ => 1) 1})
      1 := by
  obtain ⟨e⟩ := ‹Nonempty ι›
  intro h
  have hloc : IsLocal 1 (pauliZString (Pi.single e 1) :
      EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :=
    ⟨{e}, Finset.card_singleton e, supportedOn_pauliZString _ _ fun i hi =>
      Pi.single_eq_of_ne (fun h => hi (Finset.mem_singleton.mpr h)) 1⟩
  refine not_exists_starProjection_mul_mul_eq_smul
    (Submodule.span ℂ
      {EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ), EuclideanSpace.single (fun _ => 1) 1})
    (pauliZString (Pi.single e 1))
    (v := EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ))
    (w := EuclideanSpace.single (fun _ => 1 : ι → ZMod 2) (1 : ℂ))
    (Submodule.subset_span (Set.mem_insert _ _))
    (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    (by simp) (by simp) (pauliZString_apply_single _ _ _) (pauliZString_apply_single _ _ _) ?_
    (h _ ⟨1, le_rfl, hloc⟩)
  norm_num

/-- The ground space of the toric code on the `L × L` torus, with positive couplings, detects the
`k`-local operators for every `k < L`. -/
theorem detects_groundSpace_toricCode (L : ℕ) [NeZero L] (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) {k : ℕ} (hk : k < L) :
    Detects (groundSpace (ToricCode.hamiltonian L Je Jm)) k := by
  rintro O ⟨j, hj, S, rfl, hS⟩
  exact ToricCode.exists_starProjection_mul_mul_eq_smul L _
    (ToricCode.groundSpace_hamiltonian_eq_span L Je Jm hJe hJm) S (hj.trans_lt hk) O hS

/-- The ground space of the toric code on the `L × L` torus does not detect the `L`-local
operators: the product of `σᶻ` over the edges of a row is a logical operator. -/
theorem not_detects_groundSpace_toricCode (L : ℕ) [NeZero L] (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) : ¬ Detects (groundSpace (ToricCode.hamiltonian L Je Jm)) L := by
  obtain ⟨S, O, hS, hO, hc⟩ := ToricCode.exists_card_eq_not_starProjection_mul_mul_eq_smul L _
    (ToricCode.groundSpace_hamiltonian_eq_span L Je Jm hJe hJm)
  exact fun h => hc (h O ⟨L, le_rfl, S, hS, hO⟩)

/-- The toric code on the `L × L` torus detects the errors on `k` qubits exactly for `k < L`. -/
theorem detects_groundSpace_toricCode_iff (L : ℕ) [NeZero L] (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) {k : ℕ} :
    Detects (groundSpace (ToricCode.hamiltonian L Je Jm)) k ↔ k < L := by
  refine ⟨fun h => ?_, detects_groundSpace_toricCode L Je Jm hJe hJm⟩
  by_contra hlt
  exact not_detects_groundSpace_toricCode L Je Jm hJe hJm (detects_of_le _ (not_lt.mp hlt) h)

/-- The toric code on the `2 × 2` torus, on eight qubits, detects the `1`-local operators. -/
theorem detects_groundSpace_toricCode_two :
    Detects (groundSpace (ToricCode.hamiltonian 2 1 1)) 1 :=
  detects_groundSpace_toricCode 2 1 1 one_pos one_pos one_lt_two

end Detection

section Code

/-- Rowell and Wang's condition with an existential integer `k ≥ 0` holds for every subspace, with
`k = 0`: the `0`-local operators are the scalars. It says more only for a given positive `k`. -/
theorem exists_detects (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] : ∃ k : ℕ, Detects C k :=
  ⟨0, detects_zero C⟩

/-- The ground space of the toric code on the `L × L` torus, `L ≥ 2`, with positive couplings,
satisfies the condition of Theorem 3.1 for a positive integer `k`. -/
theorem exists_pos_detects_groundSpace_toricCode (L : ℕ) [NeZero L] (hL : 2 ≤ L) (Je Jm : ℝ)
    (hJe : 0 < Je) (hJm : 0 < Jm) :
    ∃ k > 0, Detects (groundSpace (ToricCode.hamiltonian L Je Jm)) k :=
  ⟨1, one_pos, detects_groundSpace_toricCode L Je Jm hJe hJm (by omega)⟩

end Code

section KnillLaflamme

/-- The Knill–Laflamme conditions in terms of matrix elements: for all errors `E₁`, `E₂` on at
most `t` qubits there is a constant `c` with `⟪E₁ φ, E₂ ψ⟫ = c ⟪φ, ψ⟫` for all code vectors `φ`
and `ψ`. -/
theorem knillLaflamme_iff_inner (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] (t : ℕ) :
    KnillLaflamme C t ↔
      ∀ E₁ E₂ : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
        (∃ j ≤ t, IsLocal j E₁) → (∃ j ≤ t, IsLocal j E₂) →
          ∃ c : ℂ, ∀ φ ∈ C, ∀ ψ ∈ C, inner ℂ (E₁ φ) (E₂ ψ) = c * inner ℂ φ ψ := by
  have key : ∀ (E₁ E₂ : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2))
      (c : ℂ), C.starProjection * star E₁ * E₂ * C.starProjection = c • C.starProjection ↔
        ∀ φ ∈ C, ∀ ψ ∈ C, inner ℂ (E₁ φ) (E₂ ψ) = c * inner ℂ φ ψ := by
    intro E₁ E₂ c
    rw [mul_assoc C.starProjection, starProjection_mul_mul_eq_smul_iff_inner]
    simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  simp only [KnillLaflamme, key]

/-- Every code satisfies the Knill–Laflamme conditions for `t = 0`: the only errors are the
scalar operators. -/
theorem knillLaflamme_zero (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] : KnillLaflamme C 0 := by
  rintro E₁ E₂ ⟨j₁, hj₁, h₁⟩ ⟨j₂, hj₂, h₂⟩
  rw [Nat.le_zero.mp hj₁] at h₁
  rw [Nat.le_zero.mp hj₂] at h₂
  obtain ⟨a, rfl⟩ := (isLocal_zero_iff E₁).mp h₁
  obtain ⟨b, rfl⟩ := (isLocal_zero_iff E₂).mp h₂
  refine ⟨star a * b, ?_⟩
  rw [mul_assoc C.starProjection, star_smul, star_one, smul_mul_smul_comm, one_mul]
  exact starProjection_mul_smul_one_mul C _

/-- The Knill–Laflamme conditions for the errors on at most `t` qubits give those for the errors
on at most `t'` qubits, for `t' ≤ t`. -/
theorem knillLaflamme_mono (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {t t' : ℕ} (htt' : t' ≤ t) (h : KnillLaflamme C t) :
    KnillLaflamme C t' := by
  rintro E₁ E₂ ⟨j₁, hj₁, h₁⟩ ⟨j₂, hj₂, h₂⟩
  exact h E₁ E₂ ⟨j₁, hj₁.trans htt', h₁⟩ ⟨j₂, hj₂.trans htt', h₂⟩

/-- From detection to correction: a code that detects the `k`-local operators for every
`k ≤ 2 t` satisfies the Knill–Laflamme conditions for the errors on at most `t` qubits, because
`E₁† E₂` is supported on the union of the supports of `E₁` and `E₂`. -/
theorem knillLaflamme_of_detects (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] (t : ℕ) (h : ∀ k ≤ 2 * t, Detects C k) : KnillLaflamme C t := by
  rintro E₁ E₂ ⟨j₁, hj₁, S₁, rfl, hE₁⟩ ⟨j₂, hj₂, S₂, rfl, hE₂⟩
  have hcard : (S₁ ∪ S₂).card ≤ 2 * t := by
    have h' := Finset.card_union_le S₁ S₂
    omega
  obtain ⟨c, hc⟩ := h _ hcard (star E₁ * E₂) ⟨_, le_rfl, isLocal_star_mul hE₁ hE₂⟩
  exact ⟨c, by rw [← hc]; simp only [mul_assoc]⟩

/-- A code that satisfies the Knill–Laflamme conditions for the errors on at most `t` qubits
detects the `k`-local operators for every `k ≤ t`: the identity is among the errors. -/
theorem detects_of_knillLaflamme (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {t k : ℕ} (hk : k ≤ t) (h : KnillLaflamme C t) :
    Detects C k := by
  rintro O ⟨j, hj, hO⟩
  obtain ⟨c, hc⟩ := h 1 O ⟨0, Nat.zero_le t, (isLocal_zero_iff 1).mpr ⟨1, (one_smul ℂ _).symm⟩⟩
    ⟨j, hj.trans hk, hO⟩
  exact ⟨c, by rwa [star_one, mul_one] at hc⟩

/-- A code of dimension one (or zero) satisfies the Knill–Laflamme conditions for every `t`. -/
theorem knillLaflamme_span_singleton (ψ : EuclideanSpace ℂ (ι → ZMod 2)) (t : ℕ) :
    KnillLaflamme (Submodule.span ℂ {ψ}) t :=
  knillLaflamme_of_detects _ t fun k _ => detects_span_singleton ψ k

/-- The whole Hilbert space of a non-empty register does not satisfy the Knill–Laflamme
conditions for the errors on one qubit: nothing can be corrected without redundancy. -/
theorem not_knillLaflamme_top [Nonempty ι] :
    ¬ KnillLaflamme (⊤ : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) 1 :=
  fun h => not_detects_top (detects_of_knillLaflamme _ le_rfl h)

/-- The repetition code on a non-empty register does not satisfy the Knill–Laflamme conditions
for the errors on one qubit: it does not detect a phase flip. -/
theorem not_knillLaflamme_repetition [Nonempty ι] :
    ¬ KnillLaflamme (Submodule.span ℂ
      {EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ), EuclideanSpace.single (fun _ => 1) 1})
      1 :=
  fun h => not_detects_repetition (detects_of_knillLaflamme _ le_rfl h)

/-- The ground space of the toric code on the `L × L` torus, with positive couplings, satisfies
the Knill–Laflamme conditions for the errors on at most `⌊(L - 1) / 2⌋` qubits. -/
theorem knillLaflamme_groundSpace_toricCode (L : ℕ) [NeZero L] (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) :
    KnillLaflamme (groundSpace (ToricCode.hamiltonian L Je Jm)) ((L - 1) / 2) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  exact knillLaflamme_of_detects _ _ fun k hk =>
    detects_groundSpace_toricCode L Je Jm hJe hJm (by omega)

end KnillLaflamme

section Factorisation

/-- The matrix unit on the qubits in `T` from the bit pattern `v` to the bit pattern `u`, tensored
with the identity on the other qubits. -/
noncomputable def unitOn (T : Finset ι) (u v : ι → ZMod 2) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun x y : ι → ZMod 2 =>
    if (∀ i, i ∉ T → x i = y i) ∧ (∀ i ∈ T, x i = u i) ∧ ∀ i ∈ T, y i = v i then (1 : ℂ) else 0)

/-- A matrix unit on the qubits in `T` is supported on `T`. -/
theorem supportedOn_unitOn (T : Finset ι) (u v : ι → ZMod 2) : SupportedOn T (unitOn T u v) := by
  rw [supportedOn_iff]
  simp only [unitOn, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  refine ⟨fun x y hxy => if_neg fun h => hxy h.1, fun x y t ht => ?_⟩
  refine if_congr ?_ rfl rfl
  simp only [Pi.add_apply, add_left_inj]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun i hi => by simpa [ht i hi] using h2 i hi,
      fun i hi => by simpa [ht i hi] using h3 i hi⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun i hi => by simpa [ht i hi] using h2 i hi,
      fun i hi => by simpa [ht i hi] using h3 i hi⟩

/-- The matrix unit on a disjoint union is the product of the matrix units on the two parts. -/
theorem unitOn_mul_unitOn {S₁ S₂ : Finset ι} (h : Disjoint S₁ S₂) (u v : ι → ZMod 2) :
    unitOn S₁ u v * unitOn S₂ u v = unitOn (S₁ ∪ S₂) u v := by
  rw [unitOn, unitOn, unitOn, ← map_mul]
  congr 1
  ext x z
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single (fun i => if i ∈ S₁ then v i else x i)]
  · have key : ((∀ i, i ∉ S₁ → x i = (if i ∈ S₁ then v i else x i)) ∧ (∀ i ∈ S₁, x i = u i) ∧
          ∀ i ∈ S₁, (if i ∈ S₁ then v i else x i) = v i) ∧
        ((∀ i, i ∉ S₂ → (if i ∈ S₁ then v i else x i) = z i) ∧
          (∀ i ∈ S₂, (if i ∈ S₁ then v i else x i) = u i) ∧ ∀ i ∈ S₂, z i = v i) ↔
        ((∀ i, i ∉ S₁ ∪ S₂ → x i = z i) ∧ (∀ i ∈ S₁ ∪ S₂, x i = u i) ∧
          ∀ i ∈ S₁ ∪ S₂, z i = v i) := by
      constructor
      · rintro ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
        refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
        · rw [Finset.notMem_union] at hi
          have := b1 i hi.2
          rwa [if_neg hi.1] at this
        · rcases Finset.mem_union.mp hi with hi | hi
          · exact a2 i hi
          · have := b2 i hi
            rwa [if_neg (Finset.disjoint_right.mp h hi)] at this
        · rcases Finset.mem_union.mp hi with hi | hi
          · have := b1 i (Finset.disjoint_left.mp h hi)
            rw [if_pos hi] at this
            exact this.symm
          · exact b3 i hi
      · rintro ⟨c1, c2, c3⟩
        refine ⟨⟨fun i hi => by rw [if_neg hi], fun i hi => c2 i (Finset.mem_union_left _ hi),
          fun i hi => by rw [if_pos hi]⟩, fun i hi => ?_, fun i hi => ?_,
          fun i hi => c3 i (Finset.mem_union_right _ hi)⟩
        · by_cases hi1 : i ∈ S₁
          · rw [if_pos hi1]
            exact (c3 i (Finset.mem_union_left _ hi1)).symm
          · rw [if_neg hi1]
            exact c1 i (Finset.notMem_union.mpr ⟨hi1, hi⟩)
        · rw [if_neg (Finset.disjoint_right.mp h hi)]
          exact c2 i (Finset.mem_union_right _ hi)
    by_cases hA : (∀ i, i ∉ S₁ ∪ S₂ → x i = z i) ∧ (∀ i ∈ S₁ ∪ S₂, x i = u i) ∧
        ∀ i ∈ S₁ ∪ S₂, z i = v i
    · rw [if_pos hA, if_pos (key.mpr hA).1, if_pos (key.mpr hA).2, mul_one]
    · rw [if_neg hA]
      by_cases h1 : (∀ i, i ∉ S₁ → x i = (if i ∈ S₁ then v i else x i)) ∧ (∀ i ∈ S₁, x i = u i) ∧
          ∀ i ∈ S₁, (if i ∈ S₁ then v i else x i) = v i
      · rw [if_pos h1, if_neg fun h2 => hA (key.mp ⟨h1, h2⟩), mul_zero]
      · rw [if_neg h1, zero_mul]
  · intro y _ hy
    rw [if_neg, zero_mul]
    rintro ⟨a1, -, a3⟩
    refine hy (funext fun i => ?_)
    by_cases hi : i ∈ S₁
    · rw [if_pos hi, a3 i hi]
    · rw [if_neg hi, a1 i hi]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- An operator supported on `S` is a linear combination of the matrix units on `S`, indexed by
the pairs of bit patterns that vanish outside `S`. -/
theorem eq_sum_unitOn {S : Finset ι}
    {O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (hO : SupportedOn S O) :
    O = ∑ u : ι → ZMod 2, ∑ v : ι → ZMod 2,
      (if (∀ i, i ∉ S → u i = 0) ∧ (∀ i, i ∉ S → v i = 0) then
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O u v else 0) • unitOn S u v := by
  obtain ⟨h0, ht⟩ := (supportedOn_iff S O).mp hO
  set M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O with hM
  have hOM : O = Matrix.toEuclideanCLM (𝕜 := ℂ) M := by
    rw [hM]
    exact (StarAlgEquiv.apply_symm_apply _ O).symm
  have key : M = ∑ u : ι → ZMod 2, ∑ v : ι → ZMod 2,
      (if (∀ i, i ∉ S → u i = 0) ∧ (∀ i, i ∉ S → v i = 0) then M u v else 0) •
        (Matrix.of fun x y : ι → ZMod 2 =>
          if (∀ i, i ∉ S → x i = y i) ∧ (∀ i ∈ S, x i = u i) ∧ ∀ i ∈ S, y i = v i
            then (1 : ℂ) else 0) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hxy : ∀ i, i ∉ S → x i = y i
    · have hu : ∀ u : ι → ZMod 2, ((∀ i, i ∉ S → u i = 0) ∧ ∀ i ∈ S, x i = u i) →
          u = fun i => if i ∈ S then x i else 0 := by
        rintro u ⟨h1, h2⟩
        funext i
        by_cases hi : i ∈ S
        · rw [if_pos hi, h2 i hi]
        · rw [if_neg hi, h1 i hi]
      have hv : ∀ v : ι → ZMod 2, ((∀ i, i ∉ S → v i = 0) ∧ ∀ i ∈ S, y i = v i) →
          v = fun i => if i ∈ S then y i else 0 := by
        rintro v ⟨h1, h2⟩
        funext i
        by_cases hi : i ∈ S
        · rw [if_pos hi, h2 i hi]
        · rw [if_neg hi, h1 i hi]
      rw [Finset.sum_eq_single (fun i => if i ∈ S then x i else 0),
        Finset.sum_eq_single (fun i => if i ∈ S then y i else 0)]
      · rw [if_pos ⟨fun i hi => if_neg hi, fun i hi => if_neg hi⟩,
          if_pos ⟨hxy, fun i hi => (if_pos hi).symm, fun i hi => (if_pos hi).symm⟩, mul_one]
        have h1 := ht (fun i => if i ∈ S then x i else 0) (fun i => if i ∈ S then y i else 0)
          (fun i => if i ∈ S then 0 else x i) (fun i hi => if_pos hi)
        have hx : ((fun i => if i ∈ S then x i else 0) + fun i => if i ∈ S then 0 else x i) = x := by
          funext i
          by_cases hi : i ∈ S <;> simp [hi]
        have hy : ((fun i => if i ∈ S then y i else 0) + fun i => if i ∈ S then 0 else x i) = y := by
          funext i
          by_cases hi : i ∈ S <;> simp [hi, hxy i]
        rw [hx, hy] at h1
        exact h1
      · intro v _ hv'
        by_cases h1 : ∀ i, i ∉ S → v i = 0
        · exact mul_eq_zero_of_right _ (if_neg fun h => hv' (hv v ⟨h1, h.2.2⟩))
        · exact mul_eq_zero_of_left (if_neg fun h => h1 h.2) _
      · intro h
        exact absurd (Finset.mem_univ _) h
      · intro u _ hu'
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases h1 : ∀ i, i ∉ S → u i = 0
        · exact mul_eq_zero_of_right _ (if_neg fun h => hu' (hu u ⟨h1, h.2.1⟩))
        · exact mul_eq_zero_of_left (if_neg fun h => h1 h.1) _
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [h0 x y hxy]
      refine (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_).symm
      exact mul_eq_zero_of_right _ (if_neg fun h => hxy h.1)
  conv_lhs => rw [hOM, key]
  simp only [map_sum, map_smul, unitOn]

/-- From correction to detection: a code that satisfies the Knill–Laflamme conditions for the
errors on at most `t` qubits detects the `k`-local operators for every `k ≤ 2 t`, because the
operators on a set of at most `2 t` qubits are spanned by the products `E₁† E₂` of operators on
two halves of the set. -/
theorem detects_of_knillLaflamme_two_mul (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {t k : ℕ} (hk : k ≤ 2 * t) (h : KnillLaflamme C t) :
    Detects C k := by
  rintro O ⟨j, hjk, S, rfl, hO⟩
  obtain ⟨S₁, hS₁, hcard₁⟩ := Finset.exists_subset_card_eq (min_le_right t S.card)
  have hdisj : Disjoint S₁ (S \ S₁) := Finset.disjoint_sdiff
  have hunion : S₁ ∪ S \ S₁ = S := Finset.union_sdiff_of_subset hS₁
  have hcard₂ : (S \ S₁).card ≤ t := by
    rw [Finset.card_sdiff_of_subset hS₁, hcard₁]
    omega
  have hc : ∀ u v : ι → ZMod 2, ∃ c : ℂ,
      C.starProjection * unitOn S u v * C.starProjection = c • C.starProjection := by
    intro u v
    rw [← hunion, ← unitOn_mul_unitOn hdisj]
    obtain ⟨c, hc⟩ := h (star (unitOn S₁ u v)) (unitOn (S \ S₁) u v)
      ⟨S₁.card, by rw [hcard₁]; exact min_le_left _ _, S₁, rfl, (supportedOn_unitOn S₁ u v).star⟩
      ⟨(S \ S₁).card, hcard₂, S \ S₁, rfl, supportedOn_unitOn _ u v⟩
    exact ⟨c, by rw [← hc, star_star]; simp only [mul_assoc]⟩
  choose c hc using hc
  refine ⟨∑ u : ι → ZMod 2, ∑ v : ι → ZMod 2,
    (if (∀ i, i ∉ S → u i = 0) ∧ (∀ i, i ∉ S → v i = 0) then
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O u v else 0) * c u v, ?_⟩
  conv_lhs => rw [eq_sum_unitOn hO]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hc, smul_smul,
    ← Finset.sum_smul]

/-- A code satisfies the Knill–Laflamme conditions for the errors on at most `t` qubits if and
only if it detects the `k`-local operators for every `k ≤ 2 t`. -/
theorem knillLaflamme_iff_detects (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] (t : ℕ) :
    KnillLaflamme C t ↔ ∀ k ≤ 2 * t, Detects C k :=
  ⟨fun h _ hk => detects_of_knillLaflamme_two_mul C hk h, knillLaflamme_of_detects C t⟩

/-- The existential form of Rowell and Wang, on a register of at least two qubits: a code satisfies
the Knill–Laflamme conditions for some positive number of errors exactly when there is an integer
`k ≥ 2`, at most the number of qubits, such that `P O P` is a scalar multiple of `P` for every
`k`-local operator `O`. -/
theorem exists_pos_knillLaflamme_iff (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] (hι : 2 ≤ Fintype.card ι) :
    (∃ t > 0, KnillLaflamme C t) ↔ ∃ k ≥ 2, k ≤ Fintype.card ι ∧
      ∀ O, IsLocal k O →
        ∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection := by
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨2, le_rfl, hι, (detects_iff_forall_isLocal C hι).mp
      (detects_of_knillLaflamme_two_mul C (by omega) h)⟩
  · rintro ⟨k, hk, hkι, h⟩
    exact ⟨1, one_pos, knillLaflamme_of_detects C 1 fun j hj =>
      detects_of_le C (by omega) ((detects_iff_forall_isLocal C hkι).mpr h)⟩

end Factorisation

section ToricCode

/-- The toric code on the `L × L` torus satisfies the Knill–Laflamme conditions for the errors on at most `t` qubits exactly when
`t ≤ ⌊(L - 1) / 2⌋`, that is, when `2 t < L`. -/
theorem knillLaflamme_groundSpace_toricCode_iff (L : ℕ) [NeZero L] (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) {t : ℕ} :
    KnillLaflamme (groundSpace (ToricCode.hamiltonian L Je Jm)) t ↔ t ≤ (L - 1) / 2 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  rw [knillLaflamme_iff_detects]
  constructor
  · intro h
    have h2 := (detects_groundSpace_toricCode_iff L Je Jm hJe hJm).mp (h _ le_rfl)
    omega
  · intro h k hk
    exact detects_groundSpace_toricCode L Je Jm hJe hJm (by omega)

/-- The toric code on the `2 × 2` torus, a code of distance `2` on eight qubits, does not satisfy
the Knill–Laflamme conditions for the errors on one qubit. -/
theorem not_knillLaflamme_groundSpace_toricCode_two :
    ¬ KnillLaflamme (groundSpace (ToricCode.hamiltonian 2 1 1)) 1 := by
  rw [knillLaflamme_groundSpace_toricCode_iff 2 1 1 one_pos one_pos]
  norm_num

end ToricCode

section Correction

/-- The conditions in the form of Knill and Laflamme: for any orthonormal family that spans the
code and any two errors, the matrix of `E₁† E₂` on the family is a scalar multiple of the identity
matrix, with a scalar that may depend on the pair of errors. -/
theorem knillLaflamme_iff_orthonormal {κ : Type*} [DecidableEq κ]
    (v : κ → EuclideanSpace ℂ (ι → ZMod 2)) (hv : Orthonormal ℂ v)
    (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) [C.HasOrthogonalProjection]
    (hC : C = Submodule.span ℂ (Set.range v)) (t : ℕ) :
    KnillLaflamme C t ↔
      ∀ E₁ E₂ : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
        (∃ j ≤ t, IsLocal j E₁) → (∃ j ≤ t, IsLocal j E₂) →
          ∃ c : ℂ, ∀ a b, inner ℂ (E₁ (v a)) (E₂ (v b)) = if a = b then c else 0 := by
  classical
  have hmem : ∀ a, v a ∈ C := fun a => hC ▸ Submodule.subset_span (Set.mem_range_self a)
  have hvv := orthonormal_iff_ite.mp hv
  rw [knillLaflamme_iff_inner]
  refine forall₄_congr fun E₁ E₂ _ _ => exists_congr fun c => ?_
  constructor
  · intro h a b
    rw [h (v a) (hmem a) (v b) (hmem b), hvv, mul_ite, mul_one, mul_zero]
  · intro h φ hφ ψ hψ
    have key := (starProjection_mul_mul_eq_smul_iff_inner C (star E₁ * E₂) c).mp
      (starProjection_mul_mul_eq_smul_of_span v C hC (star E₁ * E₂) c fun q q' => by
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, h q' q, hvv, mul_ite, mul_one, mul_zero])
      φ hφ ψ hψ
    rwa [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] at key

/-- The toric code on the `3 × 3` torus, of distance `3`, satisfies the conditions for all the
errors on one qubit and fails them for the errors on two qubits. -/
theorem knillLaflamme_groundSpace_toricCode_three :
    KnillLaflamme (groundSpace (ToricCode.hamiltonian 3 1 1)) 1 ∧
      ¬ KnillLaflamme (groundSpace (ToricCode.hamiltonian 3 1 1)) 2 := by
  constructor
  · exact knillLaflamme_groundSpace_toricCode 3 1 1 one_pos one_pos
  · rw [knillLaflamme_groundSpace_toricCode_iff 3 1 1 one_pos one_pos]
    norm_num

/-- What the conditions are for: under two correctable errors two orthogonal code vectors stay
orthogonal, so that they can still be told apart. -/
theorem inner_error_error_eq_zero_of_knillLaflamme
    (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) [C.HasOrthogonalProjection] {t : ℕ}
    (h : KnillLaflamme C t)
    {E₁ E₂ : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h₁ : ∃ j ≤ t, IsLocal j E₁) (h₂ : ∃ j ≤ t, IsLocal j E₂)
    {φ ψ : EuclideanSpace ℂ (ι → ZMod 2)} (hφ : φ ∈ C) (hψ : ψ ∈ C) (h0 : inner ℂ φ ψ = 0) :
    inner ℂ (E₁ φ) (E₂ ψ) = 0 := by
  obtain ⟨c, hc⟩ := (knillLaflamme_iff_inner C t).mp h E₁ E₂ h₁ h₂
  rw [hc φ hφ ψ hψ, h0, mul_zero]

/-- The scalars of the conditions form a Hermitian matrix: interchanging the two errors conjugates
the scalar. -/
theorem starProjection_mul_star_mul_eq_conj_smul
    (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) [C.HasOrthogonalProjection]
    (E₁ E₂ : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) {c : ℂ}
    (hc : C.starProjection * star E₁ * E₂ * C.starProjection = c • C.starProjection) :
    C.starProjection * star E₂ * E₁ * C.starProjection = star c • C.starProjection := by
  have hP : star C.starProjection = C.starProjection := (isSelfAdjoint_starProjection C).star_eq
  have := congrArg star hc
  simpa only [star_mul, star_star, star_smul, hP, mul_assoc] using this

end Correction

section Distance

/-- If a code detects the `k`-local operators for every `k < d` and does not detect the `d`-local
operators, then its distance is `d`. -/
theorem codeDistance_eq_of_detects (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] (d : ℕ) (h1 : ∀ k < d, Detects C k) (h2 : ¬ Detects C d) :
    codeDistance C = d := by
  refine le_antisymm (iInf₂_le d h2) (le_iInf₂ fun k hk => ?_)
  exact_mod_cast not_lt.mp fun hlt => hk (h1 k hlt)

/-- The distance of a code exceeds `k` exactly when the code detects the `j`-local operators for
every `j ≤ k`. -/
theorem lt_codeDistance_iff (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {k : ℕ} :
    (k : ℕ∞) < codeDistance C ↔ ∀ j ≤ k, Detects C j := by
  constructor
  · intro h j hj
    by_contra hc
    exact absurd (lt_of_lt_of_le h (iInf₂_le j hc)) (not_lt.mpr (by exact_mod_cast hj))
  · intro h
    refine lt_of_lt_of_le (b := ((k + 1 : ℕ) : ℕ∞)) (by exact_mod_cast Nat.lt_succ_self k)
      (le_iInf₂ fun j hj => ?_)
    exact_mod_cast Nat.succ_le_of_lt (not_le.mp fun hjk => hj (h j hjk))

/-- A code detects the `k`-local operators for every `k` smaller than its distance. -/
theorem detects_of_lt_codeDistance (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {k : ℕ} (hk : (k : ℕ∞) < codeDistance C) : Detects C k :=
  (lt_codeDistance_iff C).mp hk k le_rfl

/-- A code detects the errors on `k` qubits exactly when `k` is smaller than its distance. -/
theorem detects_iff_lt_codeDistance (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {k : ℕ} :
    Detects C k ↔ (k : ℕ∞) < codeDistance C :=
  ⟨fun h => (lt_codeDistance_iff C).mpr fun _ hj => detects_of_le C hj h,
    detects_of_lt_codeDistance C⟩

/-- A code detects every operator supported on a set of fewer qubits than its distance: the
operator `P O P` is a scalar multiple of `P`. -/
theorem exists_smul_of_card_lt_codeDistance (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] (S : Finset ι)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2))
    (hS : (S.card : ℕ∞) < codeDistance C) (hO : SupportedOn S O) :
    ∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection :=
  detects_of_lt_codeDistance C hS O ⟨_, le_rfl, S, rfl, hO⟩

/-- The distance of a code is infinite exactly when the code detects every operator. -/
theorem codeDistance_eq_top_iff (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] :
    codeDistance C = ⊤ ↔
      ∀ O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
        ∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection := by
  constructor
  · intro h O
    exact detects_of_lt_codeDistance C (by rw [h]; exact ENat.natCast_lt_top _) O
      ⟨_, le_rfl, isLocal_card O⟩
  · intro h
    refine iInf₂_eq_top.mpr fun k hk => ?_
    exact absurd (fun O _ => h O) hk

/-- The distance of a code is infinite exactly when the code detects the `k`-local operators for
every `k`. -/
theorem codeDistance_eq_top_iff_forall_detects (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] : codeDistance C = ⊤ ↔ ∀ k : ℕ, Detects C k :=
  (codeDistance_eq_top_iff C).trans
    ⟨fun h _ O _ => h O, fun h O => h _ O ⟨_, le_rfl, isLocal_card O⟩⟩

/-- The distance of a code is infinite exactly when the code has dimension at most one: a code of
dimension at least two does not detect the operator `ψ ↦ ⟪v, ψ⟫ v`, for any non-zero code vector
`v`. -/
theorem codeDistance_eq_top_iff_finrank_le_one
    (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) [C.HasOrthogonalProjection] :
    codeDistance C = ⊤ ↔ Module.finrank ℂ C ≤ 1 := by
  rw [codeDistance_eq_top_iff]
  constructor
  · intro h
    by_cases hC : C = ⊥
    · rw [hC, finrank_bot]
      exact zero_le_one
    · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff C).mp hC
      obtain ⟨c, hc⟩ := h ((innerSL ℂ v).smulRight v)
      have key : ∀ w ∈ C, inner ℂ v w • v = c • w := fun w hw => by
        have h1 := congrArg
          (fun T : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) => T w) hc
        simpa [Submodule.starProjection_eq_self_iff.mpr hw,
          Submodule.starProjection_eq_self_iff.mpr hv] using h1
      have hc0 : c ≠ 0 := by
        intro h0
        have h1 := key v hv
        rw [h0, zero_smul] at h1
        exact hv0 ((smul_eq_zero.mp h1).resolve_left (inner_self_ne_zero.mpr hv0))
      refine finrank_le_one (⟨v, hv⟩ : C) fun w => ⟨c⁻¹ * inner ℂ v (w : EuclideanSpace ℂ _), ?_⟩
      refine Subtype.ext ?_
      rw [Submodule.coe_smul, mul_smul, key w w.2, inv_smul_smul₀ hc0]
  · intro h O
    obtain ⟨⟨φ, hφ⟩, hψ⟩ := finrank_le_one_iff.mp h
    have hC : C = Submodule.span ℂ (Set.range fun _ : Unit => φ) := by
      rw [Set.range_const]
      refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hφ)
      obtain ⟨c, hc⟩ := hψ ⟨w, hw⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
    refine ⟨inner ℂ φ (O φ) / inner ℂ φ φ,
      starProjection_mul_mul_eq_smul_of_span _ C hC O _ fun _ _ => ?_⟩
    by_cases h0 : φ = 0
    · simp [h0]
    · rw [div_mul_cancel₀ _ (inner_self_ne_zero.mpr h0)]

/-- A finite distance is attained: a code of distance `d` does not detect the `d`-local
operators. -/
theorem not_detects_of_codeDistance_eq (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {d : ℕ} (hd : codeDistance C = d) : ¬ Detects C d := by
  intro h
  have hlt : (d : ℕ∞) < codeDistance C := by
    refine (lt_codeDistance_iff C).mpr fun j hj => ?_
    rcases hj.lt_or_eq with hj | rfl
    · exact detects_of_lt_codeDistance C (by rw [hd]; exact_mod_cast hj)
    · exact h
  exact absurd hd hlt.ne'

/-- The distance of a code is at least `1`: every code detects the scalar operators. -/
theorem one_le_codeDistance (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] : 1 ≤ codeDistance C := by
  refine Order.one_le_iff_pos.mpr ?_
  have h := (lt_codeDistance_iff C (k := 0)).mpr fun j hj => by
    rw [Nat.le_zero.mp hj]
    exact detects_zero C
  exact_mod_cast h

/-- The distance of a code that does not detect some operator is at most the number of qubits. -/
theorem codeDistance_le_card (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection]
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2))
    (hO : ¬∃ c : ℂ, C.starProjection * O * C.starProjection = c • C.starProjection) :
    codeDistance C ≤ Fintype.card ι :=
  iInf₂_le (Fintype.card ι) fun h => hO (h O ⟨_, le_rfl, isLocal_card O⟩)

/-- A subcode is at least as good: if `C ≤ C'` and `C'` detects the `k`-local operators, then so
does `C`. -/
theorem detects_of_le_of_detects {C C' : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))}
    [C.HasOrthogonalProjection] [C'.HasOrthogonalProjection] (hC : C ≤ C') {k : ℕ}
    (h : Detects C' k) : Detects C k := by
  intro O hO
  obtain ⟨c, hc⟩ := h O hO
  refine ⟨c, (starProjection_mul_mul_eq_smul_iff_inner C O c).mpr fun φ hφ ψ hψ => ?_⟩
  exact (starProjection_mul_mul_eq_smul_iff_inner C' O c).mp hc φ (hC hφ) ψ (hC hψ)

/-- The distance does not decrease on passing to a subcode. In particular a code of dimension
one, which detects everything, lies above every code that contains it. -/
theorem codeDistance_le_codeDistance_of_le {C C' : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))}
    [C.HasOrthogonalProjection] [C'.HasOrthogonalProjection] (hC : C ≤ C') :
    codeDistance C' ≤ codeDistance C :=
  le_iInf₂ fun k hk => iInf₂_le k fun h => hk (detects_of_le_of_detects hC h)

/-- A code satisfies the Knill–Laflamme conditions for the errors on at most `t` qubits if and
only if its distance exceeds `2 t`. -/
theorem knillLaflamme_iff_two_mul_lt_codeDistance
    (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) [C.HasOrthogonalProjection] (t : ℕ) :
    KnillLaflamme C t ↔ 2 * (t : ℕ∞) < codeDistance C := by
  rw [knillLaflamme_iff_detects, ← lt_codeDistance_iff]
  push_cast
  rfl

/-- On a register of at least two qubits, a subspace detects the `k`-local operators for some `k`
that is positive and less than the number of qubits exactly when its distance is not `1`: the
distance is infinite, for the subspaces that detect every operator, or at least `2`. -/
theorem exists_pos_detects_iff_codeDistance_ne_one
    (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) [C.HasOrthogonalProjection]
    (hι : 2 ≤ Fintype.card ι) :
    (∃ k : ℕ, 0 < k ∧ k < Fintype.card ι ∧ Detects C k) ↔ codeDistance C ≠ 1 := by
  have h1 : (∃ k : ℕ, 0 < k ∧ k < Fintype.card ι ∧ Detects C k) ↔ Detects C 1 :=
    ⟨fun ⟨_, hk0, _, h⟩ => detects_of_le C hk0 h, fun h => ⟨1, one_pos, hι, h⟩⟩
  rw [h1, detects_iff_lt_codeDistance C, Nat.cast_one]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (one_le_codeDistance C) (Ne.symm h)⟩

/-- The whole Hilbert space of a non-empty register, a code without any protection, has distance
`1`. -/
theorem codeDistance_top [Nonempty ι] :
    codeDistance (⊤ : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) = 1 :=
  codeDistance_eq_of_detects _ 1 (fun k hk => by rw [Nat.lt_one_iff.mp hk]; exact detects_zero _)
    not_detects_top

/-- A code of dimension one (or zero) detects every operator, so its distance is infinite. -/
theorem codeDistance_span_singleton (ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    codeDistance (Submodule.span ℂ {ψ}) = ⊤ :=
  (codeDistance_eq_top_iff _).mpr (exists_starProjection_span_singleton_mul_mul_eq_smul ψ)

/-- The zero code detects every operator, so its distance is infinite. -/
theorem codeDistance_bot :
    codeDistance (⊥ : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) = ⊤ := by
  refine (codeDistance_eq_top_iff _).mpr fun O => ⟨0, ?_⟩
  rw [Submodule.starProjection_bot, mul_zero, smul_zero]

/-- The repetition code, spanned by the all-zero and the all-one basis states of a non-empty
register, has distance `1`: it does not detect a phase flip `σᶻ` on one qubit. -/
theorem codeDistance_repetition [Nonempty ι] :
    codeDistance (Submodule.span ℂ
      {EuclideanSpace.single (0 : ι → ZMod 2) (1 : ℂ), EuclideanSpace.single (fun _ => 1) 1}) =
      1 :=
  codeDistance_eq_of_detects _ 1 (fun k hk => by rw [Nat.lt_one_iff.mp hk]; exact detects_zero _)
    not_detects_repetition

/-- The ground space of the toric code Hamiltonian on the `L × L` torus, with positive couplings,
is a code of distance `L`. -/
theorem codeDistance_groundSpace_toricCode (L : ℕ) [NeZero L] (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) : codeDistance (groundSpace (ToricCode.hamiltonian L Je Jm)) = L :=
  codeDistance_eq_of_detects _ L (fun _ hk => detects_groundSpace_toricCode L Je Jm hJe hJm hk)
    (not_detects_groundSpace_toricCode L Je Jm hJe hJm)

end Distance

section NoSmallCode

open Matrix
open scoped ComplexOrder

/-- The matrix element of a matrix unit on the qubits in `T` is a sum over the bit patterns on
the other qubits. -/
theorem inner_localOp_single (T : Finset ι) (u v : T → ZMod 2)
    (φ ψ : EuclideanSpace ℂ (ι → ZMod 2)) :
    inner ℂ φ (localOp T (Matrix.single u v 1) ψ) =
      ∑ w : {i // i ∉ T} → ZMod 2,
        starRingEnd ℂ (φ.ofLp ((Equiv.piEquivPiSubtypeProd (· ∈ T) _).symm (u, w))) *
          ψ.ofLp ((Equiv.piEquivPiSubtypeProd (· ∈ T) _).symm (v, w)) := by
  rw [inner_apply_eq_sum, toEuclideanCLM_symm_localOp]
  simp only [Matrix.of_apply]
  let e := (Equiv.piEquivPiSubtypeProd (· ∈ T) fun _ => ZMod 2).symm
  have hf : ∀ p : (T → ZMod 2) × ({i // i ∉ T} → ZMod 2), (fun i : T => e p i) = p.1 := by
    intro p; funext i; simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
  have hg : ∀ p q : (T → ZMod 2) × ({i // i ∉ T} → ZMod 2),
      (∀ i, i ∉ T → e p i = e q i) ↔ p.2 = q.2 := by
    intro p q
    simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, funext_iff, Subtype.forall]
    exact forall₂_congr fun i hi => by simp [hi]
  rw [← Fintype.sum_equiv e (fun p => _) _ fun _ => rfl, Fintype.sum_prod_type]
  simp only [← Fintype.sum_equiv e (fun p => _) _ fun _ => rfl, Fintype.sum_prod_type, hg, hf,
    Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single u, Finset.sum_congr rfl]
  · intro w _
    rw [Finset.sum_eq_single v, Finset.sum_eq_single w]
    · simp [e]
    · intro w' _ hw'; simp [Ne.symm hw']
    · simp
    · intro v' _ hv'; simp [Ne.symm hv']
    · simp
  · intro u' _ hu'; simp [Ne.symm hu']
  · simp

/-- If `2 k` is at least the number of qubits, a code that detects the errors on `k` qubits has
dimension at most one: both halves of the register would have to hide the encoded vector. -/
theorem finrank_le_one_of_detects (C : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)))
    [C.HasOrthogonalProjection] {k : ℕ} (hk : Fintype.card ι ≤ 2 * k) (h : Detects C k) :
    Module.finrank ℂ C ≤ 1 := by
  by_contra! hC
  let b := stdOrthonormalBasis ℂ C
  let p : Fin (Module.finrank ℂ C) := ⟨0, by omega⟩
  let q : Fin (Module.finrank ℂ C) := ⟨1, by omega⟩
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := min k (Fintype.card ι)) (by simp [Finset.card_univ])
  have hb : ∀ a c, inner ℂ (b a : EuclideanSpace ℂ (ι → ZMod 2)) (b c) =
      if a = c then 1 else 0 := fun a c => by
    rw [← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal]
  have hd : ∀ {O}, (∃ j ≤ k, IsLocal j O) → ∃ c : ℂ, ∀ a a',
      inner ℂ (b a : EuclideanSpace ℂ (ι → ZMod 2)) (O (b a')) = if a = a' then c else 0 := by
    intro O hO
    obtain ⟨c, hc⟩ := h O hO
    refine ⟨c, fun a a' => ?_⟩
    have h1 := congrArg (fun X : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] _ =>
      inner ℂ (b a : EuclideanSpace ℂ (ι → ZMod 2)) (X (b a'))) hc
    simp only [mul_apply_eq_comp, _root_.smul_apply, inner_smul_right,
      Submodule.starProjection_eq_self_iff.mpr (b a').2] at h1
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (b a).2, hb] at h1
    simpa using h1
  let e := (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => ZMod 2).symm
  let M : Fin (Module.finrank ℂ C) → Matrix (S → ZMod 2) ({i // i ∉ S} → ZMod 2) ℂ := fun a =>
    Matrix.of fun u w => (b a : EuclideanSpace ℂ (ι → ZMod 2)).ofLp (e (u, w))
  have hSk : S.card ≤ k := hS ▸ min_le_left _ _
  have hTk : Sᶜ.card ≤ k := by rw [Finset.card_compl]; omega
  have h1 : M p * (M p)ᴴ = M q * (M q)ᴴ := by
    ext u v
    obtain ⟨c, hc⟩ := hd ⟨S.card, hSk, S, rfl, Matrix.single v u 1, rfl⟩
    have this : inner ℂ (b p : EuclideanSpace ℂ (ι → ZMod 2)) (localOp S (Matrix.single v u 1) (b p))
        = inner ℂ (b q : EuclideanSpace ℂ (ι → ZMod 2)) (localOp S (Matrix.single v u 1) (b q)) := by
      rw [hc, hc, if_pos rfl, if_pos rfl]
    simpa [Matrix.mul_apply, M, e, inner_localOp_single, mul_comm] using this
  have h2 : (M p)ᴴ * M q = 0 := by
    ext w w'
    let u : (Sᶜ : Finset ι) → ZMod 2 := fun i => w ⟨i, Finset.mem_compl.mp i.2⟩
    let v : (Sᶜ : Finset ι) → ZMod 2 := fun i => w' ⟨i, Finset.mem_compl.mp i.2⟩
    obtain ⟨c, hc⟩ := hd ⟨Sᶜ.card, hTk, Sᶜ, rfl, Matrix.single u v 1, rfl⟩
    have h0 := hc p q
    rw [if_neg (by simp [p, q]), inner_localOp_single] at h0
    let f : ({i // i ∉ Sᶜ} → ZMod 2) ≃ (S → ZMod 2) :=
      { toFun := fun x i => x ⟨i, by simp⟩
        invFun := fun x i => x ⟨i, by simpa using i.2⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
    have hu : ∀ (z : {i // i ∉ S} → ZMod 2) (x : {i // i ∉ Sᶜ} → ZMod 2),
        (Equiv.piEquivPiSubtypeProd (· ∈ Sᶜ) _).symm
          (fun i : (Sᶜ : Finset ι) => z ⟨i, Finset.mem_compl.mp i.2⟩, x) = e (f x, z) := by
      intro z x
      funext i
      by_cases hi : i ∈ S <;> simp [e, f, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
    simp only [u, v, hu] at h0
    rw [Matrix.zero_apply, Matrix.mul_apply, ← h0]
    refine (Fintype.sum_equiv f _ _ fun x => ?_).symm
    simp [M]
  have h3 : (M q * (M q)ᴴ) * (M q * (M q)ᴴ)ᴴ = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    nth_rewrite 1 [← h1]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M p)ᴴ, h2, Matrix.zero_mul, Matrix.mul_zero]
  have h4 : M q = 0 :=
    Matrix.self_mul_conjTranspose_eq_zero.mp (Matrix.self_mul_conjTranspose_eq_zero.mp h3)
  have h5 : (b q : EuclideanSpace ℂ (ι → ZMod 2)) = 0 := by
    ext x
    have := congrFun₂ h4 (e.symm x).1 (e.symm x).2
    simpa [M] using this
  simpa [h5] using hb q q

end NoSmallCode

section FiveQubits

/-- The amplitude of a bit string in the encoded basis vector `q` of the five-qubit code: the
sign of the cyclic quadratic form on the strings of even weight, and the same after flipping. -/
def fiveAmp (q : ZMod 2) (x : Fin 5 → ZMod 2) : ℤ :=
  if ∑ i, x i = q then (if ∑ i, (x i + q) * (x (i + 1) + q) = 0 then 1 else -1) else 0

/-- The encoded basis vectors of the five-qubit code. -/
noncomputable def fiveQubitVec (q : ZMod 2) : EuclideanSpace ℂ (Fin 5 → ZMod 2) :=
  WithLp.toLp 2 fun x => (fiveAmp q x : ℂ)

/-- The two encoded basis vectors are orthogonal, each of norm four. -/
theorem inner_fiveQubitVec (p q : ZMod 2) :
    inner ℂ (fiveQubitVec p) (fiveQubitVec q) = if p = q then 16 else 0 := by
  have h : ∀ p q : ZMod 2, ∑ x : Fin 5 → ZMod 2, fiveAmp p x * fiveAmp q x =
      if p = q then 16 else 0 := by decide +kernel
  have := congrArg (fun z : ℤ => (z : ℂ)) (h p q)
  simpa [PiLp.inner_apply, fiveQubitVec, mul_comm, apply_ite ((↑) : ℤ → ℂ)] using this

/-- The five-qubit code detects the errors on two qubits. -/
theorem detects_fiveQubit :
    Detects (Submodule.span ℂ (Set.range fiveQubitVec)) 2 := by
  let W : Fin 5 → Fin 5 → (p q a b c d : ZMod 2) → ℤ := fun i j p q a b c d =>
    ∑ x : Fin 5 → ZMod 2, if x i = a ∧ x j = b then
      fiveAmp p x * fiveAmp q (Function.update (Function.update x i c) j d) else 0
  have hW : ∀ (i j : Fin 5), i < j → ∀ p q a b c d : ZMod 2,
      W i j p q a b c d = if p = q then W i j 0 0 a b c d else 0 := by decide +kernel
  rintro O ⟨j', hj', hO⟩
  obtain ⟨T, hT, hO'⟩ : ∃ T : Finset (Fin 5), T.card = 2 ∧ SupportedOn T O := by
    obtain ⟨S, rfl, hO⟩ := hO
    obtain ⟨T, hST, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hj'
      (by simp)
    exact ⟨T, hT, hO.mono hST⟩
  obtain ⟨i, j, hij, rfl⟩ : ∃ i j : Fin 5, i < j ∧ T = {i, j} := by
    obtain ⟨i, j, hne, rfl⟩ := Finset.card_eq_two.mp hT
    rcases hne.lt_or_gt with h | h
    exacts [⟨i, j, h, rfl⟩, ⟨j, i, h, Finset.pair_comm i j⟩]
  obtain ⟨A, rfl⟩ := hO'
  let B : (a b c d : ZMod 2) → ℂ := fun a b c d =>
    A (fun s => if s.1 = i then a else b) (fun s => if s.1 = i then c else d)
  have key : ∀ p q : ZMod 2, inner ℂ (fiveQubitVec p) (localOp {i, j} A (fiveQubitVec q)) =
      ∑ a, ∑ b, ∑ c, ∑ d, B a b c d * (W i j p q a b c d : ℂ) := by
    intro p q
    rw [inner_apply_eq_sum, toEuclideanCLM_symm_localOp]
    simp only [W, Int.cast_sum, Finset.mul_sum]
    have swap : ∀ f : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → (Fin 5 → ZMod 2) → ℂ,
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ x, f a b c d x = ∑ x, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d x := by
      intro f
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_comm]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
      exact Finset.sum_comm
    rw [swap]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (x i), Finset.sum_eq_single (x j)]
    · simp only [and_self, if_true, Int.cast_mul]
      rw [← Fintype.sum_prod_type' (f := fun c d => B (x i) (x j) c d *
        ((fiveAmp p x : ℂ) * (fiveAmp q (Function.update (Function.update x i c) j d) : ℂ)))]
      symm
      refine Fintype.sum_of_injective (fun cd : ZMod 2 × ZMod 2 =>
        Function.update (Function.update x i cd.1) j cd.2) ?_ _ _ ?_ ?_
      · intro cd cd' h
        have h1 := congrFun h i
        have h2 := congrFun h j
        simp only [Function.update_self, Function.update_of_ne hij.ne] at h1 h2
        exact Prod.ext h1 h2
      · intro y hy
        rw [Matrix.of_apply, if_neg, mul_zero, zero_mul]
        intro hagree
        refine hy ⟨(y i, y j), funext fun l => ?_⟩
        by_cases hl : l = j
        · simp [hl]
        by_cases hl' : l = i
        · simp [hl', hij.ne]
        simpa [hl, hl'] using hagree l (by simp [hl, hl'])
      · intro cd
        rw [Matrix.of_apply, if_pos]
        · simp only [B, fiveQubitVec, map_intCast]
          rw [mul_left_comm, mul_assoc]
          congr 3
          · funext s
            rcases Finset.mem_insert.mp s.2 with hs | hs
            · simp [hs]
            · simp [Finset.mem_singleton.mp hs, hij.ne']
          · funext s
            rcases Finset.mem_insert.mp s.2 with hs | hs
            · simp [hs, hij.ne]
            · simp [Finset.mem_singleton.mp hs, hij.ne']
        · intro l hl
          have hli : l ≠ i := fun h => hl (by simp [h])
          have hlj : l ≠ j := fun h => hl (by simp [h])
          simp [hli, hlj]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  refine ⟨inner ℂ (fiveQubitVec 0) (localOp {i, j} A (fiveQubitVec 0)) / 16,
    starProjection_mul_mul_eq_smul_of_span fiveQubitVec _ rfl _ _ fun q q' => ?_⟩
  rw [inner_fiveQubitVec, key, key]
  simp only [hW i j hij q' q]
  by_cases hqq : q' = q <;> simp [hqq]

/-- The five-qubit code stores one qubit. -/
theorem finrank_fiveQubit : Module.finrank ℂ (Submodule.span ℂ (Set.range fiveQubitVec)) = 2 := by
  rw [finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun q h => by simpa [h] using inner_fiveQubitVec q q) fun p q hpq => by
      simp [inner_fiveQubitVec, hpq]), ZMod.card]

/-- Five qubits are the fewest that protect one qubit against the errors on two: there is no code
of dimension at least two on four qubits or fewer that detects them, and there is one on five. -/
theorem five_isLeast :
    IsLeast {m | ∃ C : Submodule ℂ (EuclideanSpace ℂ (Fin m → ZMod 2)),
      2 ≤ Module.finrank ℂ C ∧ Detects C 2} 5 := by
  refine ⟨⟨_, finrank_fiveQubit.ge, detects_fiveQubit⟩, ?_⟩
  rintro m ⟨C, hC, hd⟩
  by_contra! hm
  have := finrank_le_one_of_detects C (by rw [Fintype.card_fin]; omega) hd
  omega

end FiveQubits

end ErrorCorrectionTest

end Quantum
