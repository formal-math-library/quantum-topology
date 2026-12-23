/-
Tests of the reflection of a standard λ-lattice.
-/
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.Links2.LambdaLattice.ClickReflection
import Canon.Published2.LambdaLattice.Click.Sanity
import Canon.Published2.LambdaLattice.Reflection

/-!
# Tests of the reflection of a standard λ-lattice

The reflection at the level `k` is characterised by a relation with the `k`-step Jones projection.
It preserves the trace and sends `e j` to `e (2 k - j)`. It is undone by `k` one-click rotations, so
that in diagrams it is half a turn. In the tensor λ-lattice it transposes the matrices and reverses
the order of the sites.
-/

namespace Published2.LambdaLattice.ReflectionTest

open _root_.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  (hL : L.IsStandard) {k : ℕ}

private theorem coe_reflection (x : L.alg 0 k) :
    ((reflection L hL k x).unop : 𝔄) = L.reflect k x := by
  change (L.modulus : ℂ) ^ (2 * k) •
    L.cond k (2 * k) (x * multiStepJonesProjection (L.modulus : ℂ) L.e 0 k) = _
  rw [multiStepJonesProjection_zero_left, pow_mul]
  rfl

/-- An element and its reflection agree on the `k`-step Jones projection. -/
theorem reflection_mul (x : L.alg 0 k) :
    ((reflection L hL k x).unop : 𝔄) * multiStepJonesProjection (L.modulus : ℂ) L.e 0 k =
      x * multiStepJonesProjection (L.modulus : ℂ) L.e 0 k := by
  rw [coe_reflection, multiStepJonesProjection_zero_left]
  exact L.reflect_mul_multiJones (L.mem_alg_two_mul x.2)

/-- This determines the reflection. -/
theorem eq_reflection (x : L.alg 0 k) (y : L.alg k (2 * k))
    (h : (y : 𝔄) * multiStepJonesProjection (L.modulus : ℂ) L.e 0 k =
      x * multiStepJonesProjection (L.modulus : ℂ) L.e 0 k) : (reflection L hL k x).unop = y := by
  rw [multiStepJonesProjection_zero_left] at h
  exact Subtype.ext ((coe_reflection hL x).trans (L.reflect_eq_of_mul_eq y.2 h))

/-- The reflection preserves the trace. -/
theorem tr_reflection (x : L.alg 0 k) : L.tr (reflection L hL k x).unop = L.tr x := by
  rw [coe_reflection, L.tr_reflect x.2]

/-- The reflection of a Jones projection. -/
theorem reflection_e {j : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k) (x : L.alg 0 k) (hx : (x : 𝔄) = L.e j) :
    ((reflection L hL k x).unop : 𝔄) = L.e (2 * k - j) := by
  rw [coe_reflection, hx, L.reflect_e hj hjk]

/-- One-click rotations lead from `A k (2 k)` to `A 0 k` in `k` steps.  They undo the reflection. -/
theorem reflection_eq_of_click (hk : 1 ≤ k) (y : (i : ℕ) → L.alg i (i + k))
    (h : ∀ i < k, ∀ z : L.alg (i + 1) (i + k + 1), (z : 𝔄) = y (i + 1) → click L i hk z = y i)
    (x : L.alg 0 k) (hx : (x : 𝔄) = y 0) : ((reflection L hL k x).unop : 𝔄) = y k := by
  have hm : ∀ i, (y (i + 1) : 𝔄) ∈ L.alg (i + 1) (i + k + 1) := fun i =>
    L.alg_mono _ _ _ _ le_rfl (by omega) (y (i + 1)).2
  have hw : ∀ i m, ((List.range m).map fun r => L.e (i + r + 1)).prod = L.asc i m := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ, ih, L.asc_succ]
  rw [coe_reflection, hx]
  refine reflect_eq_of_step (y := fun i => (y i : 𝔄)) hL
    (L.alg_mono _ _ _ _ le_rfl (by omega) (y k).2) fun i hi => ?_
  have h1 := ClickTest.click_mul_e hk (⟨(y (i + 1) : 𝔄), hm i⟩ : L.alg (i + 1) (i + k + 1))
  rw [h i hi ⟨y (i + 1), hm i⟩ rfl, hw] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')),
    one_smul]

open TensorTower

/-- In the tensor λ-lattice the 2-shift moves a matrix unit by two sites. -/
theorem shift_siteUnit (n : ℕ) [NeZero n] (a : ℕ) (p q : Fin n) :
    (tensorLattice n).shift (siteUnit a p q) = siteUnit (a + 2) p q := by
  have hm : siteUnit a p q ∈ (tensorLattice n).alg a (a + 1) := by
    change siteUnit a p q ∈ loc n (Finset.Ico a (a + 1))
    rw [Nat.Ico_succ_singleton]
    exact siteUnit_mem_loc a p q
  exact (TwoShiftSanity.twoShift_eq_shift (Nat.le_succ a) ⟨siteUnit a p q, hm⟩).symm.trans
    ((TwoShiftSanity.tensor (Nat.le_succ a) ⟨siteUnit a p q, hm⟩).trans
      ((congrArg _ (relabel_siteUnit succEmb a p q)).trans (relabel_siteUnit succEmb (a + 1) p q)))

/-- In the tensor λ-lattice the reflection transposes the matrices and reverses the order of the
sites. -/
theorem reflection_siteUnit (n : ℕ) [NeZero n] {a : ℕ} (ha : a < k) (p q : Fin n)
    (x : (tensorLattice n).alg 0 k) (hx : (x : TensorTower n) = siteUnit a p q) :
    ((reflection (tensorLattice n) (tensorLattice_isStandard n) k x).unop : TensorTower n) =
      siteUnit (2 * k - 1 - a) q p := by
  rw [coe_reflection, hx]
  clear hx x
  induction k with
  | zero => omega
  | succ k ih =>
    have hm : ∀ b c, b < c → ∀ p q, siteUnit b p q ∈ (tensorLattice n).alg b c := fun b c h p q =>
      loc_mono (Finset.singleton_subset_iff.2 (Finset.mem_Ico.2 ⟨le_rfl, h⟩))
        (siteUnit_mem_loc b p q)
    rcases Nat.lt_or_ge a k with h | h
    · rw [reflect_succ_of_mem
        ((tensorLattice n).alg_mono _ _ _ _ (Nat.zero_le a) le_rfl (hm a k h p q)), ih h,
        shift_siteUnit]
      congr 1
      omega
    · obtain rfl : a = k := by omega
      rw [show 2 * (a + 1) - 1 - a = a + 1 by omega]
      refine reflect_eq_of_mul_eq _ (hm _ _ (by omega) q p) ?_
      have he : (tensorLattice n).e (a + 1) = jonesAt a (a + 1) :=
        jones_of_pos (Nat.le_add_left 1 a)
      have h1 : siteUnit (a + 1) q p * jonesAt a (a + 1) = siteUnit a p q * jonesAt a (a + 1) :=
        siteUnit_mul_jonesAt_transpose (Nat.lt_succ_self a).ne q p
      rw [multiJones_succ, ← e_mul_asc, he]
      simp only [mul_smul_comm, ← mul_assoc, h1]

end Published2.LambdaLattice.ReflectionTest
