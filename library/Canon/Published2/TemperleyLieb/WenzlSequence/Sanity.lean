import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Published2.TemperleyLieb.WenzlSequence
import Canon.TemperleyLieb.Restriction

/-!
# Tests for Wenzl's sequence

Examples: the second idempotent on two strands is `1 - δ⁻¹ e`. Non-example: it is not `1`.
Properties: one more strand on the right does not change the sequence; the last element is the
Jones–Wenzl idempotent on all strands, and the earlier ones are the idempotents on fewer strands
with vertical strands beside them; the elements are idempotent, and `f_j` is annihilated by the
first `j - 1` generators.
-/

namespace Published2.TemperleyLieb.WenzlSequenceSanity

open TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The recursion, as long as there are strands left. -/
private theorem wenzlSequence_add_two {j : ℕ} (h : j + 1 < n) :
    wenzlSequence k δ n (j + 2) = wenzlSequence k δ n (j + 1) -
      ((Polynomial.Chebyshev.S k j).eval δ *
          Ring.inverse ((Polynomial.Chebyshev.S k (j + 1)).eval δ)) •
        (wenzlSequence k δ n (j + 1) * TL.gen k δ j h * wenzlSequence k δ n (j + 1)) :=
  dif_pos h

/-- The second idempotent on two strands. -/
theorem wenzlSequence_two :
    wenzlSequence k δ 2 2 = 1 - Ring.inverse δ • TL.gen k δ 0 (by decide) := by
  rw [wenzlSequence_add_two (by decide)]
  simp [wenzlSequence]

/-- The second idempotent on two strands is not the unit. -/
theorem wenzlSequence_two_ne_one [Nontrivial k] (hδ : IsUnit δ) : wenzlSequence k δ 2 2 ≠ 1 := by
  rw [wenzlSequence_two, Ne, sub_eq_self]
  intro h
  have h0 := congrArg (δ • ·) h
  rw [smul_smul, Ring.mul_inverse_cancel _ hδ, one_smul, smul_zero] at h0
  exact TL.gen_ne_zero 0 _ h0

/-- One more strand beside the others does not change the sequence. -/
theorem wenzlSequence_succ : ∀ {j : ℕ}, j ≤ n →
    wenzlSequence k δ (n + 1) j = TL.inclusion k δ n (wenzlSequence k δ n j)
  | 0, _ => (map_one _).symm
  | 1, _ => (map_one _).symm
  | j + 2, h => by
    have hg : TL.inclusion k δ n (TL.gen k δ j h) = TL.gen k δ j (Nat.lt_succ_of_lt h) :=
      TL.addStrand_gen j h
    rw [wenzlSequence_add_two h, wenzlSequence_add_two (Nat.lt_succ_of_lt h),
      wenzlSequence_succ (j := j + 1) (by omega), map_sub, map_smul, map_mul, map_mul, hg]

/-- The last element is the Jones–Wenzl idempotent on all strands. -/
theorem wenzlSequence_self : ∀ n : ℕ, wenzlSequence k δ n n = jonesWenzl k δ n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [wenzlSequence_add_two (Nat.lt_succ_self _), wenzlSequence_succ le_rfl,
      wenzlSequence_self (n + 1), jonesWenzl_add_two]
    rfl

/-- The elements are annihilated by the generators on their strands. -/
theorem gen_mul_wenzlSequence {i j : ℕ} (hj : j ≤ n) (hi : i + 1 < j)
    (hΔ : ∀ i : ℕ, i < j → IsUnit ((Polynomial.Chebyshev.S k i).eval δ)) :
    TL.gen k δ i (lt_of_lt_of_le hi hj) * wenzlSequence k δ n j = 0 := by
  induction n, hj using Nat.le_induction with
  | base => rw [wenzlSequence_self, gen_mul_jonesWenzl hΔ]
  | succ n hj ih =>
    have hg : TL.inclusion k δ n (TL.gen k δ i (lt_of_lt_of_le hi hj)) =
        TL.gen k δ i (Nat.lt_succ_of_lt (lt_of_lt_of_le hi hj)) := TL.addStrand_gen i _
    rw [wenzlSequence_succ hj, ← hg, ← map_mul, ih, map_zero]

/-- The elements are idempotent. -/
theorem wenzlSequence_mul_self {j : ℕ} (hj : j ≤ n)
    (hΔ : ∀ i : ℕ, i < j → IsUnit ((Polynomial.Chebyshev.S k i).eval δ)) :
    wenzlSequence k δ n j * wenzlSequence k δ n j = wenzlSequence k δ n j := by
  induction n, hj using Nat.le_induction with
  | base => rw [wenzlSequence_self, jonesWenzl_mul_self hΔ]
  | succ n hj ih => rw [wenzlSequence_succ hj, ← map_mul, ih]

end Published2.TemperleyLieb.WenzlSequenceSanity
