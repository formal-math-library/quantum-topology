import Canon.Skein.Cluster.Ensemble.FeedLattice
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for feeds as lattice data

* Examples of `ClusterAlgebra.FeedLattice` on `ℤ²`: type `B₂`, with multipliers `(1, 2)` and
  `(e₀, e₁) = 1`, and a lattice with multipliers `(2, 4)` whose form has the value `1 / 2`; their
  feed matrices `d_j (e_i, e_j)` are computed.
* The lattice is free of rank the number of indices, the form vanishes on the diagonal, its
  values on the basis are integers divided by multipliers, and the integers `d_j (e_i, e_j)`
  satisfy the skewness relation of a feed.
* Non-examples: a form with `(e₀, e₁) = 1 / 2` and multipliers `1`; a form with `(e₀, e₁) = 1`
  and `(e₁, e₀) = 0`.
* On `ℤ²` there is lattice data with multipliers `d` and `(e₀, e₁) = c` exactly when the `d_i`
  are positive and `d₀ c`, `d₁ c` are integers.
-/

namespace ClusterAlgebra.FeedLatticeSanity

open Module

/-- The bilinear form on `ℤ²` with `(e₀, e₁) = c`, `(e₁, e₀) = -c` and zero diagonal. -/
def skewForm (c : ℚ) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun v w => c * ((v 0 : ℚ) * w 1 - v 1 * w 0))
    (fun _ _ _ => by simp only [Pi.add_apply, Int.cast_add]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply, Int.cast_add]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]; ring)

theorem skewForm_basisFun (c : ℚ) (i j : Fin 2) :
    skewForm c (Pi.basisFun ℤ (Fin 2) i) (Pi.basisFun ℤ (Fin 2) j) =
      if i = 0 ∧ j = 1 then c else if i = 1 ∧ j = 0 then -c else 0 := by
  fin_cases i <;> fin_cases j <;> simp [skewForm]

theorem skewForm_skew (c : ℚ) (v w : Fin 2 → ℤ) : skewForm c v w = -skewForm c w v := by
  simp only [skewForm, LinearMap.mk₂_apply]
  ring

/-- Lattice data of type `B₂`: multipliers `(1, 2)` and `(e₀, e₁) = 1`. -/
noncomputable def b2 : FeedLattice (Fin 2) (Fin 2 → ℤ) where
  basis := Pi.basisFun ℤ (Fin 2)
  d := ![1, 2]
  d_pos := by decide
  form := skewForm 1
  form_skew := skewForm_skew 1
  integral i j := by
    rw [skewForm_basisFun]
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩

/-- Lattice data with multipliers `(2, 4)` and the value `(e₀, e₁) = 1 / 2`, which is not an
integer. -/
noncomputable def half : FeedLattice (Fin 2) (Fin 2 → ℤ) where
  basis := Pi.basisFun ℤ (Fin 2)
  d := ![2, 4]
  d_pos := by decide
  form := skewForm (1 / 2)
  form_skew := skewForm_skew (1 / 2)
  integral i j := by
    rw [skewForm_basisFun]
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by simp⟩

theorem b2_matrix :
    (b2.d 1 : ℚ) * b2.form (b2.basis 0) (b2.basis 1) = 2 ∧
      (b2.d 0 : ℚ) * b2.form (b2.basis 1) (b2.basis 0) = -1 := by
  constructor
  · show ((2 : ℤ) : ℚ) * skewForm 1 (Pi.basisFun ℤ (Fin 2) 0) (Pi.basisFun ℤ (Fin 2) 1) = 2
    rw [skewForm_basisFun]; simp
  · show ((1 : ℤ) : ℚ) * skewForm 1 (Pi.basisFun ℤ (Fin 2) 1) (Pi.basisFun ℤ (Fin 2) 0) = -1
    rw [skewForm_basisFun]; simp

theorem half_form_and_matrix :
    half.form (half.basis 0) (half.basis 1) = 1 / 2 ∧
      (half.d 1 : ℚ) * half.form (half.basis 0) (half.basis 1) = 2 ∧
      (half.d 0 : ℚ) * half.form (half.basis 1) (half.basis 0) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · show skewForm (1 / 2) (Pi.basisFun ℤ (Fin 2) 0) (Pi.basisFun ℤ (Fin 2) 1) = 1 / 2
    rw [skewForm_basisFun]; simp
  · show ((4 : ℤ) : ℚ) * skewForm (1 / 2) (Pi.basisFun ℤ (Fin 2) 0) (Pi.basisFun ℤ (Fin 2) 1) = 2
    rw [skewForm_basisFun]; norm_num
  · show ((2 : ℤ) : ℚ) * skewForm (1 / 2) (Pi.basisFun ℤ (Fin 2) 1) (Pi.basisFun ℤ (Fin 2) 0) = -1
    rw [skewForm_basisFun]; norm_num

section General

variable {I Λ : Type*} [Finite I] [AddCommGroup Λ]

theorem free_and_finrank_eq (L : FeedLattice I Λ) :
    Module.Free ℤ Λ ∧ Module.Finite ℤ Λ ∧ Module.finrank ℤ Λ = Nat.card I := by
  have := Fintype.ofFinite I
  exact ⟨Module.Free.of_basis L.basis, Module.Finite.of_basis L.basis,
    by rw [Module.finrank_eq_card_basis L.basis, Nat.card_eq_fintype_card]⟩

theorem form_self (L : FeedLattice I Λ) (x : Λ) : L.form x x = 0 := by
  have h := L.form_skew x x
  linarith

theorem exists_form_basis_eq_div (L : FeedLattice I Λ) (i j : I) :
    ∃ n : ℤ, L.form (L.basis i) (L.basis j) = n / L.d j := by
  obtain ⟨n, hn⟩ := L.integral i j
  have hd : (L.d j : ℚ) ≠ 0 := by exact_mod_cast (L.d_pos j).ne'
  exact ⟨n, by rw [← hn]; field_simp⟩

theorem matrix_mul_d_eq_neg (L : FeedLattice I Λ) (i j : I) (m n : ℤ)
    (hm : (L.d j : ℚ) * L.form (L.basis i) (L.basis j) = m)
    (hn : (L.d i : ℚ) * L.form (L.basis j) (L.basis i) = n) :
    m * L.d i = -(n * L.d j) := by
  have h := L.form_skew (L.basis i) (L.basis j)
  have : ((m * L.d i : ℤ) : ℚ) = ((-(n * L.d j) : ℤ) : ℚ) := by
    push_cast
    rw [← hm, ← hn, h]
    ring
  exact_mod_cast this

end General

theorem not_exists_form_eq_half :
    ¬ ∃ L : FeedLattice (Fin 2) (Fin 2 → ℤ),
      L.d = 1 ∧ L.form (L.basis 0) (L.basis 1) = 1 / 2 := by
  rintro ⟨L, hd, hf⟩
  obtain ⟨n, hn⟩ := L.integral 0 1
  rw [hd, hf] at hn
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [← hn]; norm_num
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

theorem not_exists_form_eq_one_and_zero :
    ¬ ∃ L : FeedLattice (Fin 2) (Fin 2 → ℤ),
      L.form (L.basis 0) (L.basis 1) = 1 ∧ L.form (L.basis 1) (L.basis 0) = 0 := by
  rintro ⟨L, h1, h0⟩
  have h := L.form_skew (L.basis 0) (L.basis 1)
  rw [h1, h0] at h
  norm_num at h

theorem exists_feedLattice_iff (d : Fin 2 → ℤ) (c : ℚ) :
    (∃ L : FeedLattice (Fin 2) (Fin 2 → ℤ), L.d = d ∧ L.form (L.basis 0) (L.basis 1) = c) ↔
      (∀ i, 0 < d i) ∧ (∃ m : ℤ, (d 0 : ℚ) * c = m) ∧ ∃ n : ℤ, (d 1 : ℚ) * c = n := by
  constructor
  · rintro ⟨L, rfl, rfl⟩
    refine ⟨L.d_pos, ?_, L.integral 0 1⟩
    obtain ⟨m, hm⟩ := L.integral 1 0
    exact ⟨-m, by rw [L.form_skew (L.basis 0) (L.basis 1), mul_neg, hm, Int.cast_neg]⟩
  · rintro ⟨hd, ⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨⟨Pi.basisFun ℤ (Fin 2), d, hd, skewForm c, skewForm_skew c, fun i j => ?_⟩, rfl, ?_⟩
    · rw [skewForm_basisFun]
      fin_cases i <;> fin_cases j
      · exact ⟨0, by simp⟩
      · exact ⟨n, by simpa using hn⟩
      · exact ⟨-m, by simpa using hm⟩
      · exact ⟨0, by simp⟩
    · rw [skewForm_basisFun]; simp

end ClusterAlgebra.FeedLatticeSanity
