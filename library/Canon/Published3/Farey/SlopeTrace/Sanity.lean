import Canon.Published3.Farey.SlopeTrace
import Canon.Published3.Farey.Parent
import Mathlib.Algebra.Group.Prod
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Tests for the traces of slopes

The traces of slopes satisfy the edge relation for every basis of `ℤ²`, and they are the only
function on the slopes that does so and has the given values at `∞`, `0` and `1`.  For two matrices
of `SL₂` with the same trace the first slopes give the traces of `A * A⁻¹`, `A * B`, `A * B⁻¹` and
of the commutator.
-/

namespace Published3.SlopeTraceSanity

open Farey

variable {R : Type*} [CommRing R]

theorem traceRecursion_add_left (κ x y z : R) (m n : ℕ) (h : 0 < m + n) :
    traceRecursion κ x y z (m + n) n = traceRecursion κ x (κ - x * y - z) y m n := by
  rcases n with _ | n
  · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [traceRecursion]
  · rw [← add_assoc, traceRecursion, if_pos (by omega), Nat.add_sub_cancel]

theorem traceRecursion_add_right (κ x y z : R) (m n : ℕ) (h : 0 < m + n) :
    traceRecursion κ x y z m (n + m) = traceRecursion κ (κ - x * y - z) y x m n := by
  rcases m with _ | m
  · simp [traceRecursion]
  · rcases n with _ | n
    · simp [traceRecursion]
    · rw [← add_assoc, traceRecursion, if_neg (by omega), Nat.add_sub_cancel]

/-- A matrix of natural numbers of determinant `1` or `-1` in which one row is larger at the first
place and the other at the second is the unit matrix. -/
theorem eq_one_of_lt {p q r s : ℕ} (hp : q < p) (hs : r < s)
    (h : p * s = r * q + 1 ∨ r * q = p * s + 1) : p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 1 := by
  have h4 : r * q + r + q + 1 ≤ p * s := by nlinarith
  obtain ⟨rfl, rfl⟩ : r = 0 ∧ q = 0 := by omega
  have := Nat.eq_one_of_mul_eq_one_right (show p * s = 1 by omega)
  have := Nat.eq_one_of_mul_eq_one_left (show p * s = 1 by omega)
  omega

/-- The edge relation for the vectors `(a, b)` and `(a + a', b + b')`. -/
theorem traceRecursion_edge (κ x y z : R) (a b a' b' : ℕ)
    (h : a * b' = a' * b + 1 ∨ a' * b = a * b' + 1) :
    traceRecursion κ x y z (a + a + a') (b + b + b') + traceRecursion κ x y z a' b' =
      κ - traceRecursion κ x y z a b * traceRecursion κ x y z (a + a') (b + b') := by
  induction N : a + b + a' + b' using Nat.strong_induction_on generalizing a b a' b' x y z with
  | _ N ih =>
    by_cases h1 : b ≤ a ∧ b' ≤ a'
    · obtain ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩ := h1.imp Nat.exists_eq_add_of_le' Nat.exists_eq_add_of_le'
      have h2 : a * b' = a' * b + 1 ∨ a' * b = a * b' + 1 := by
        rcases h with h | h <;> [left; right] <;> linarith
      have h3 : 0 < b + b' := by
        by_contra! h3
        obtain ⟨rfl, rfl⟩ : b = 0 ∧ b' = 0 := by omega
        simp at h2
      have h4 : 0 < a + b ∧ 0 < a' + b' := by
        constructor <;> by_contra! h4
        · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
          simp at h2
        · obtain ⟨rfl, rfl⟩ : a' = 0 ∧ b' = 0 := by omega
          simp at h2
      have := ih (a + b + a' + b') (by omega) x (κ - x * y - z) y a b a' b' h2 rfl
      rw [← traceRecursion_add_left _ _ _ _ _ _ h4.1, ← traceRecursion_add_left _ _ _ _ _ _ h4.2,
        ← traceRecursion_add_left _ _ _ _ _ _ (by omega),
        ← traceRecursion_add_left _ _ _ _ _ _ (by omega)] at this
      rwa [show a + b + (a + b) + (a' + b') = a + a + a' + (b + b + b') by omega,
        show a + b + (a' + b') = a + a' + (b + b') by omega]
    by_cases h2 : a ≤ b ∧ a' ≤ b'
    · obtain ⟨⟨b, rfl⟩, ⟨b', rfl⟩⟩ := h2.imp Nat.exists_eq_add_of_le' Nat.exists_eq_add_of_le'
      have h2 : a * b' = a' * b + 1 ∨ a' * b = a * b' + 1 := by
        rcases h with h | h <;> [left; right] <;> linarith
      have h3 : 0 < a + a' := by
        by_contra! h3
        obtain ⟨rfl, rfl⟩ : a = 0 ∧ a' = 0 := by omega
        simp at h2
      have h4 : 0 < a + b ∧ 0 < a' + b' := by
        constructor <;> by_contra! h4
        · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
          simp at h2
        · obtain ⟨rfl, rfl⟩ : a' = 0 ∧ b' = 0 := by omega
          simp at h2
      have := ih (a + b + a' + b') (by omega) (κ - x * y - z) y x a b a' b' h2 rfl
      rw [← traceRecursion_add_right _ _ _ _ _ _ h4.1, ← traceRecursion_add_right _ _ _ _ _ _ h4.2,
        ← traceRecursion_add_right _ _ _ _ _ _ (by omega),
        ← traceRecursion_add_right _ _ _ _ _ _ (by omega)] at this
      rwa [show b + a + (b + a) + (b' + a') = b + b + b' + (a + a + a') by omega,
        show b + a + (b' + a') = b + b' + (a + a') by omega]
    have h3 : a = 1 ∧ b = 0 ∧ a' = 0 ∧ b' = 1 ∨ a = 0 ∧ b = 1 ∧ a' = 1 ∧ b' = 0 := by
      rcases le_or_gt a b with h4 | h4
      · have := eq_one_of_lt (p := b) (q := a) (r := b') (s := a') (by omega) (by omega)
          (by rw [mul_comm b, mul_comm b']; omega)
        omega
      · exact Or.inl (eq_one_of_lt h4 (by omega) h)
    rcases h3 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · simp [traceRecursion]
    · simp [traceRecursion, mul_comm]

/-- The edge relation: for every basis `u`, `v` of `ℤ²`. -/
theorem slopeTrace_add_add_sub (c y : R) (u v : ℤ × ℤ)
    (h : (u.1 * v.2 - u.2 * v.1).natAbs = 1) :
    slopeTrace c y (u + v) + slopeTrace c y (u - v) =
      2 * c - slopeTrace c y u * slopeTrace c y v := by
  have key : ∀ a b a' b' : ℕ, (a * b' = a' * b + 1 ∨ a' * b = a * b' + 1) →
      traceRecursion (2 * c) y 2 (c - y) (a + a') (b + b') +
        traceRecursion (2 * c) y 2 (c - y) (a - a' : ℤ).natAbs (b - b' : ℤ).natAbs =
      2 * c - traceRecursion (2 * c) y 2 (c - y) a b *
        traceRecursion (2 * c) y 2 (c - y) a' b' := by
    intro a b a' b' h
    by_cases h1 : a' ≤ a ∧ b' ≤ b
    · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := h1.imp Nat.exists_eq_add_of_le Nat.exists_eq_add_of_le
      have := traceRecursion_edge (2 * c) y 2 (c - y) a' b' p q (by
        rcases h with h | h <;> [right; left] <;> linarith)
      rw [mul_comm (traceRecursion _ _ _ _ _ _), ← this, show a' + p + a' = a' + a' + p by omega,
        show b' + q + b' = b' + b' + q by omega]
      congr 3 <;> omega
    by_cases h2 : a ≤ a' ∧ b ≤ b'
    · obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := h2.imp Nat.exists_eq_add_of_le Nat.exists_eq_add_of_le
      have := traceRecursion_edge (2 * c) y 2 (c - y) a b p q (by
        rcases h with h | h <;> [left; right] <;> linarith)
      rw [← this, ← add_assoc, ← add_assoc]
      congr 3 <;> omega
    have h3 : a = 1 ∧ b = 0 ∧ a' = 0 ∧ b' = 1 ∨ a = 0 ∧ b = 1 ∧ a' = 1 ∧ b' = 0 := by
      rcases le_or_gt a a' with h4 | h4
      · have := eq_one_of_lt (p := a') (q := a) (r := b') (s := b) (by omega) (by omega)
          (by rw [mul_comm b']; omega)
        omega
      · have := eq_one_of_lt (p := a) (q := a') (r := b) (s := b') (by omega) (by omega)
          (by rw [mul_comm b]; omega)
        omega
    rcases h3 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    · simp [traceRecursion]
      ring
  have hs : ∀ s t : ℤ, 0 ≤ s * t → (s + t).natAbs = s.natAbs + t.natAbs ∧
      (s - t).natAbs = ((s.natAbs : ℤ) - t.natAbs).natAbs := by
    intro s t h
    rcases mul_nonneg_iff.1 h with h | h <;> omega
  have main : ∀ w : ℤ × ℤ, (u.1 * w.2 - u.2 * w.1).natAbs = 1 → 0 ≤ u.1 * w.1 → 0 ≤ u.2 * w.2 →
      slopeTrace c y (u + w) + slopeTrace c y (u - w) =
        2 * c - slopeTrace c y u * slopeTrace c y w := by
    intro w h h1 h2
    have h3 : 0 ≤ (u.1 * w.2) * (u.2 * w.1) := by nlinarith [mul_nonneg h1 h2]
    have h4 := key u.1.natAbs u.2.natAbs w.1.natAbs w.2.natAbs (by
      rw [← Int.natAbs_mul, ← Int.natAbs_mul, mul_comm w.1]
      rcases mul_nonneg_iff.1 h3 with h3 | h3 <;> omega)
    rw [← (hs _ _ h1).1, ← (hs _ _ h1).2, ← (hs _ _ h2).1, ← (hs _ _ h2).2] at h4
    exact h4
  have h5 : 0 ≤ u.1 * v.1 ∧ 0 ≤ u.2 * v.2 ∨ u.1 * v.1 ≤ 0 ∧ u.2 * v.2 ≤ 0 := by
    by_contra! h5
    have h6 : (u.1 * v.2) * (u.2 * v.1) < 0 := by
      rw [mul_mul_mul_comm, mul_comm v.2, mul_mul_mul_comm]
      rcases lt_trichotomy (u.1 * v.1) 0 with h7 | h7 | h7
      · exact mul_neg_of_neg_of_pos h7 (h5.2 h7.le)
      · exact absurd (h5.1 h7.ge) (h5.2 h7.le).not_gt
      · exact mul_neg_of_pos_of_neg h7 (h5.1 h7.le)
    rcases mul_neg_iff.1 h6 with h7 | h7 <;> omega
  rcases h5 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact main v h h1 h2
  · have h3 := main (-v) (by rw [Prod.fst_neg, Prod.snd_neg, mul_neg, mul_neg]; omega)
      (by rw [Prod.fst_neg]; linarith) (by rw [Prod.snd_neg]; linarith)
    rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm] at h3
    rw [h3]
    simp [slopeTrace]

/-- The values at `∞`, `0`, and `1` and `-1`. -/
theorem slopeTrace_initial (c y : R) : slopeTrace c y (0, 1) = 2 ∧ slopeTrace c y (1, 0) = y ∧
    slopeTrace c y (1, 1) = c - y ∧ slopeTrace c y (1, -1) = c - y := by
  refine ⟨by simp [slopeTrace, traceRecursion], by simp [slopeTrace, traceRecursion], ?_, ?_⟩ <;>
  · simp [slopeTrace, traceRecursion]
    ring

/-- The slope `1 / 2` gives the commutator. -/
theorem slopeTrace_two_one (c y : R) : slopeTrace c y (2, 1) = 2 * c - c * y + y ^ 2 - 2 := by
  simp [slopeTrace, traceRecursion]
  ring

/-- The slope `2 / 3`. -/
theorem slopeTrace_three_two (c y : R) : slopeTrace c y (3, 2) =
    y ^ 3 - 3 * y - 2 * c * y ^ 2 + 2 * c * y + 4 * c + c ^ 2 * y - 2 * c ^ 2 := by
  simp [slopeTrace, traceRecursion]
  ring

/-! ### Uniqueness -/

/-- A function with the edge relations takes the same value at `v` and `-v`. -/
theorem apply_neg_of_edge {κ : R} {τ : ℤ × ℤ → R}
    (h : ∀ u v : ℤ × ℤ, (u.1 * v.2 - u.2 * v.1).natAbs = 1 → τ (u + v) + τ (u - v) = κ - τ u * τ v)
    {u v : ℤ × ℤ} (huv : (u.1 * v.2 - u.2 * v.1).natAbs = 1) : τ (-v) = τ v := by
  have h1 := h u (u + v) (by
    rw [Prod.fst_add, Prod.snd_add, ← huv]
    congr 1
    ring)
  have h2 := h (u + v) u (by
    rw [Prod.fst_add, Prod.snd_add, ← huv, ← Int.natAbs_neg]
    congr 1
    ring)
  rw [show u - (u + v) = -v by abel, add_comm u] at h1
  rw [add_sub_cancel_left] at h2
  linear_combination h1 - h2

/-- The traces of three slopes determine the others. -/
theorem eq_traceRecursion {κ : R} {τ : ℤ × ℤ → R}
    (h : ∀ u v : ℤ × ℤ, (u.1 * v.2 - u.2 * v.1).natAbs = 1 → τ (u + v) + τ (u - v) = κ - τ u * τ v)
    (m n : ℕ) (hmn : m.Coprime n) (u v : ℤ × ℤ) (huv : (u.1 * v.2 - u.2 * v.1).natAbs = 1) :
    τ (m • u + n • v) = traceRecursion κ (τ u) (τ v) (τ (u - v)) m n := by
  induction N : m + n using Nat.strong_induction_on generalizing m n u v with
  | _ N ih =>
    rcases m with _ | m
    · obtain rfl : n = 1 := by simpa using hmn
      simp [traceRecursion]
    rcases n with _ | n
    · obtain rfl : m = 0 := by simpa using hmn
      simp [traceRecursion]
    have hw : τ (u + v) = κ - τ u * τ v - τ (u - v) := by linear_combination h u v huv
    rw [traceRecursion]
    split_ifs with hle
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hle
      rw [add_assoc, Nat.coprime_add_self_left] at hmn
      have h1 := ih (k + (n + 1)) (by omega) k (n + 1) hmn u (u + v) (by
        rw [Prod.fst_add, Prod.snd_add, ← huv]
        congr 1
        ring) rfl
      rw [show u - (u + v) = -v by abel, apply_neg_of_edge h huv, hw] at h1
      rw [Nat.add_sub_cancel, ← h1]
      congr 1
      module
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_le.1 hle)
      have hk : k + m.succ + 1 = k + 1 + (m + 1) := by omega
      rw [hk, Nat.coprime_add_self_right] at hmn
      have h1 := ih (m + 1 + (k + 1)) (by omega) (m + 1) (k + 1) hmn (u + v) v (by
        rw [Prod.fst_add, Prod.snd_add, ← huv]
        congr 1
        ring) rfl
      rw [add_sub_cancel_right, hw] at h1
      rw [show k + m.succ - m = k + 1 by omega, ← h1, hk]
      congr 1
      module

/-- The edge relations and the traces of `∞`, `0` and `1` determine the function on the slopes. -/
theorem eq_slopeTrace {c y : R} {τ : ℤ × ℤ → R}
    (h : ∀ u v : ℤ × ℤ, (u.1 * v.2 - u.2 * v.1).natAbs = 1 →
      τ (u + v) + τ (u - v) = 2 * c - τ u * τ v)
    (h₁ : τ (0, 1) = 2) (h₂ : τ (1, 0) = y) (h₃ : τ (1, 1) = c - y) (v : ℤ × ℤ)
    (hv : IsCoprime v.1 v.2) : τ v = slopeTrace c y v := by
  have h₄ : τ (1, -1) = c - y := by
    have := h (1, 0) (0, 1) (by decide)
    rw [h₁, h₂, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, zero_add, h₃, sub_zero, zero_sub] at this
    linear_combination this
  have hneg : ∀ w : ℤ × ℤ, (∃ u : ℤ × ℤ, (u.1 * w.2 - u.2 * w.1).natAbs = 1) → τ (-w) = τ w :=
    fun w ⟨u, hu⟩ => apply_neg_of_edge h hu
  have hs : ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      τ (s, 0) = y ∧ τ (0, t) = 2 ∧ τ (s, -t) = c - y := by
    rintro s t (rfl | rfl) (rfl | rfl)
    · exact ⟨h₂, h₁, h₄⟩
    · exact ⟨h₂, (hneg (0, 1) ⟨(1, 0), by decide⟩).trans h₁, h₃⟩
    · exact ⟨(hneg (1, 0) ⟨(0, 1), by decide⟩).trans h₂, h₁,
        (hneg (1, 1) ⟨(1, 0), by decide⟩).trans h₃⟩
    · exact ⟨(hneg (1, 0) ⟨(0, 1), by decide⟩).trans h₂, (hneg (0, 1) ⟨(1, 0), by decide⟩).trans h₁,
        (hneg (1, -1) ⟨(1, 0), by decide⟩).trans h₄⟩
  have habs : ∀ a : ℤ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ a = a.natAbs * s := by
    intro a
    rcases Int.natAbs_eq a with h | h
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨s, hs1, hs2⟩ := habs v.1
  obtain ⟨t, ht1, ht2⟩ := habs v.2
  obtain ⟨h5, h6, h7⟩ := hs s t hs1 ht1
  have h8 := eq_traceRecursion h v.1.natAbs v.2.natAbs (Int.isCoprime_iff_gcd_eq_one.1 hv) (s, 0)
    (0, t) (by rcases hs1 with rfl | rfl <;> rcases ht1 with rfl | rfl <;> decide)
  rw [h5, h6, Prod.mk_sub_mk, sub_zero, zero_sub, h7] at h8
  rw [slopeTrace, ← h8]
  congr 1
  exact Prod.ext (by simpa using hs2) (by simpa using ht2)

/-! ### Farey parents and matrices -/

/-- The trace of a slope from those of its parents `p` and `v - p`. -/
theorem slopeTrace_of_isParent (c y : R) {p v : ℤ × ℤ} (h : IsParent p v) :
    slopeTrace c y v =
      2 * c - slopeTrace c y p * slopeTrace c y (v - p) - slopeTrace c y (p - (v - p)) := by
  have h1 := slopeTrace_add_add_sub c y p (v - p) (by
    rw [← h.2, Prod.fst_sub, Prod.snd_sub]
    ring_nf)
  rw [add_sub_cancel] at h1
  linear_combination h1

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup

/-- In `SL₂` the inverse of a matrix is its trace minus the matrix. -/
theorem coe_inv_eq (A : SpecialLinearGroup (Fin 2) R) :
    (↑A⁻¹ : Matrix (Fin 2) (Fin 2) R) = Matrix.trace (A : Matrix (Fin 2) (Fin 2) R) • 1 - A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

/-- The Cayley–Hamilton theorem in `SL₂`. -/
theorem coe_mul_self (A : SpecialLinearGroup (Fin 2) R) :
    (A * A : Matrix (Fin 2) (Fin 2) R) =
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) R) • (A : Matrix (Fin 2) (Fin 2) R) - 1 := by
  have h : (↑(A * A⁻¹) : Matrix (Fin 2) (Fin 2) R) = 1 := by rw [mul_inv_cancel, coe_one]
  rw [coe_mul, coe_inv_eq, mul_sub, mul_smul_comm, mul_one] at h
  rw [← h, sub_sub_cancel]

/-- The traces of the first slopes for two matrices with the same trace: the slopes `∞`, `0`, `1`
and `1 / 2` belong to `A * A⁻¹`, `A * B`, `A * B⁻¹` and the commutator of `A` and `B`. -/
theorem slopeTrace_matrix (A B : SpecialLinearGroup (Fin 2) R) :
    let t : SpecialLinearGroup (Fin 2) R → R := fun C => Matrix.trace (C : Matrix (Fin 2) (Fin 2) R)
    let τ := slopeTrace (t A ^ 2) (t (A * B))
    t A = t B → τ (0, 1) = t (A * A⁻¹) ∧ τ (1, 0) = t (A * B) ∧ τ (1, 1) = t (A * B⁻¹) ∧
      τ (2, 1) = t (A * B * A⁻¹ * B⁻¹) := by
  intro t τ h
  have hs : ∀ C D : SpecialLinearGroup (Fin 2) R, t (C * D * D) = t (C * D) * t D - t C := by
    intro C D
    simp only [t, coe_mul]
    rw [mul_assoc, coe_mul_self, mul_sub, mul_smul_comm, mul_one, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, mul_comm]
  have hi : ∀ C D : SpecialLinearGroup (Fin 2) R, t (C * D⁻¹) = t C * t D - t (C * D) := by
    intro C D
    simp only [t, coe_mul]
    rw [coe_inv_eq, mul_sub, mul_smul_comm, mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, mul_comm]
  have hc : ∀ C D : SpecialLinearGroup (Fin 2) R, t (C * D) = t (D * C) := by
    intro C D
    simp only [t, coe_mul]
    exact Matrix.trace_mul_comm _ _
  have h1 : t 1 = 2 := by simp [t]
  obtain ⟨h2, h3, h4, -⟩ := slopeTrace_initial (t A ^ 2) (t (A * B))
  refine ⟨by rw [mul_inv_cancel, h1, ← h2], h3, ?_, ?_⟩
  · rw [hi, ← h, ← pow_two, ← h4]
  · have h5 : t (A * B * A⁻¹) = t A := by
      rw [hc, ← mul_assoc, inv_mul_cancel, one_mul, h]
    have h6 : t (B * A * B) = t (A * B) * t A - t A := by rw [mul_assoc, hc, hs, h]
    have h7 : t (B * A * B * A) = t (A * B) * t (A * B) - 2 := by
      have h8 := hs 1 (A * B)
      rw [one_mul, h1] at h8
      rw [← h8, mul_assoc, mul_assoc, hc, mul_assoc A B, mul_assoc A, mul_assoc B]
    rw [hi, h5, hc _ B, ← mul_assoc, ← mul_assoc, hi, h6, h7, ← h]
    exact (slopeTrace_two_one _ _).trans (by ring)

end Published3.SlopeTraceSanity
