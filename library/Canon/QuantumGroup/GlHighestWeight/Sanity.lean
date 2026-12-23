/-
Tests for the simple highest weight modules of U_q(gl_N).
-/
import Canon.QuantumGroup.GlHighestWeight
import Canon.Lemmas.QuantumGroup.GlVectorRep
import Canon.Lemmas.QuantumSchurWeyl.HighestWeight
import Mathlib.Algebra.Field.Rat
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the simple highest weight modules of `U_q(gl_N)`

* The vector representation is the one of highest weight `(1, 0, …, 0)` and of no other.
* The trivial representation of dimension two is none, although all its vectors are killed by
  every `E_i`.
* The highest weight is dominant and determines the module, whose highest weight vector is one in
  the sense of `QuantumGroup.IsHighestWeightVector`.
-/

namespace QuantumGroup.GlHighestWeightSanity

open GlVectorRep

variable {k : Type*} [Field k] {q : kˣ} {N : ℕ}

/-- The vector representation has exactly the highest weight `(1, 0, …, 0)`. -/
theorem vector_iff (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (hN : 0 < N) (l : Fin N → ℤ) :
    IsGlHighestWeightModule q l ⟨Fin N → k, glVectorRep q N (hq 2 two_pos)⟩ ↔ l = Pi.single ⟨0, hN⟩ 1 := by
  constructor
  · intro h
    obtain ⟨v, hv, hE, hK⟩ := h.exists_highest
    have hpos : ∀ b : Fin N, b.1 ≠ 0 → v b = 0 := fun b hb => by
      have h1 := congrFun (hE ⟨b.1 - 1, by omega⟩) ⟨b.1 - 1, by omega⟩
      rw [vector_E, Pi.single_eq_same] at h1
      change _ = (0 : k) at h1
      simpa [show b.1 - 1 + 1 = b.1 by omega] using h1
    have h0 : v ⟨0, hN⟩ ≠ 0 := fun e => hv <| funext fun b => by
      by_cases hb : b.1 = 0
      · rwa [show b = ⟨0, hN⟩ from Fin.ext hb]
      · exact hpos b hb
    funext j
    have h1 := congrFun (hK j) ⟨0, hN⟩
    rw [vector_K, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : q ^ l j = q ^ ((Pi.single ⟨0, hN⟩ 1 : Fin N → ℤ) j) := Units.ext <| by
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← mul_right_cancel₀ h0 h1]
      rcases eq_or_ne j ⟨0, hN⟩ with rfl | h'
      · simp
      · simp [h']
    by_contra hne
    have h3 : q ^ (l j - (Pi.single ⟨0, hN⟩ 1 : Fin N → ℤ) j) = 1 := by
      rw [zpow_sub, h2, mul_inv_cancel]
    refine hq (l j - (Pi.single ⟨0, hN⟩ 1 : Fin N → ℤ) j).natAbs
      (Int.natAbs_pos.2 (sub_ne_zero.2 hne)) ?_
    rwa [← pow_natAbs_eq_one] at h3
  · rintro rfl
    refine ⟨isIrreducible_vector (hq 2 two_pos) hN, Pi.single ⟨0, hN⟩ 1,
      Function.ne_iff.2 ⟨⟨0, hN⟩, by simp only [Pi.single_eq_same]; exact one_ne_zero⟩, fun i => ?_, fun j => funext fun b => ?_⟩
    · rw [vector_E]
      simp [Pi.single_eq_of_ne, Fin.ext_iff]
    · rw [vector_K, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne b ⟨0, hN⟩ with rfl | hb
      · rcases eq_or_ne j ⟨0, hN⟩ with rfl | hj
        · simp
        · simp [hj]
      · simp [hb]

/-- The trivial representation of dimension two is reducible. -/
theorem not_trivialTwo (q : ℚˣ) :
    ¬ IsGlHighestWeightModule q (0 : Fin 2 → ℤ) ⟨Fin 2 → ℚ, (Algebra.ofId ℚ _).comp
      (Bialgebra.counitAlgHom ℚ (Uq ℚ q (glLattice 2)))⟩ := by
  intro h
  let W : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ Pi.single 0 1
  rcases h.irreducible.2 W (fun a w hw => W.smul_mem _ hw) with e | e
  · rw [Submodule.span_singleton_eq_bot] at e
    exact one_ne_zero (α := ℚ) (by simpa using congrFun e 0)
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (e ▸ Submodule.mem_top :
      (Pi.single 1 1 : Fin 2 → ℚ) ∈ W)
    simpa using congrFun hc 1

/-- The parameter `2` is not a root of unity. -/
theorem two_generic : ∀ m : ℕ, 0 < m → (Units.mk0 (2 : ℚ) two_ne_zero) ^ m ≠ 1 := fun m hm h => by
  have := congrArg Units.val h
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at this
  exact (one_lt_pow₀ (by norm_num) hm.ne').ne' this

/-- For `gl_1` the vector representation does not have the inverse weight. -/
theorem not_negative_weight (hq : (Units.mk0 (2 : ℚ) two_ne_zero) ^ 2 ≠ 1) :
    ¬ IsGlHighestWeightModule (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ : Fin 1 => (-1 : ℤ))
      ⟨Fin 1 → ℚ, glVectorRep _ 1 hq⟩ := fun h => by
  have := congrFun ((vector_iff two_generic one_pos _).1 h) 0
  simp at this

/-- For `gl_2` the lowest weight of the vector representation is not its highest weight. -/
theorem not_lowest_weight (hq : (Units.mk0 (2 : ℚ) two_ne_zero) ^ 2 ≠ 1) :
    ¬ IsGlHighestWeightModule (Units.mk0 (2 : ℚ) two_ne_zero) (Pi.single (1 : Fin 2) (1 : ℤ))
      ⟨Fin 2 → ℚ, glVectorRep _ 2 hq⟩ := fun h => by
  have := congrFun ((vector_iff two_generic two_pos _).1 h) 1
  simp at this

/-- A highest weight vector in the sense of `QuantumGroup.IsHighestWeightVector`, and the weight
is dominant. -/
theorem exists_isHighestWeightVector (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {l : Fin N → ℤ}
    {L : Hopf.FDRep k (Uq k q (glLattice N))} (h : IsGlHighestWeightModule q l L)
    [Module (Uq k q (glLattice N)) L.V] [IsScalarTower k (Uq k q (glLattice N)) L.V]
    (hsmul : ∀ (a : Uq k q (glLattice N)) (x : L.V), a • x = L.ρ a x) :
    (∃ v, IsHighestWeightVector q (glLattice N) L.V (QuantumSchurWeyl.glWeight l) v) ∧
      ∀ i : Fin (N - 1), l ⟨i + 1, by have := i.isLt; omega⟩ ≤ l ⟨i, by have := i.isLt; omega⟩ := by
  obtain ⟨v, hv, hE, hK⟩ := h.exists_highest
  have hw := QuantumSchurWeyl.isHighestWeightVector_glWeight hv
    (fun i => (hsmul _ v).trans (hE i))
    (fun j => (hsmul _ v).trans ((hK j).trans (by rw [Units.val_zpow_eq_zpow_val])))
  exact ⟨⟨v, hw⟩, fun i => QuantumSchurWeyl.antitone_of_isHighestWeightVector hq hw i⟩

/-- A polynomial highest weight determines the module. -/
theorem nonempty_iso (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {l : Fin N → ℕ}
    {L L' : Hopf.FDRep k (Uq k q (glLattice N))}
    (h : IsGlHighestWeightModule q (fun j => (l j : ℤ)) L)
    (h' : IsGlHighestWeightModule q (fun j => (l j : ℤ)) L') : Nonempty (L' ≅ L) := by
  obtain ⟨hi, v, hv, hE, hK⟩ := h
  obtain ⟨hi', v', hv', hE', hK'⟩ := h'
  exact QuantumSchurWeyl.nonempty_iso_of_highestWeight hq
    ⟨hi, v, hv, hE, fun j => by simpa using hK j⟩ ⟨hi', v', hv', hE', fun j => by simpa using hK' j⟩

end QuantumGroup.GlHighestWeightSanity
