/-
Tests for the refined grading of a word of crossings.
-/
import Canon.Published2.BorderedKnot.RefinedGrading

/-!
# Tests for the refined grading

* For one crossing it is the grading of the corner.
* Summed over the strands, upward ones counted negatively, it is the Alexander grading of the
  generator: the sum of the Alexander contributions of its corners.
* The gradings add up along the strands.
* The north corners of a crossing and of its inverse cancel; two north corners of one twist add
  up.
-/

namespace Published2.RefinedGradingSanity

open _root_.BorderedKnot Published2.BorderedKnot

/-- Without crossings the grading is zero. -/
theorem refinedGrading_nil : refinedGrading [] = 0 :=
  rfl

/-- The last crossing exchanges its strands and adds the grading of its corner. -/
theorem refinedGrading_concat (w : List (ℕ × Bool × Corner)) (i : ℕ) (ε : Bool) (q : Corner)
    (p : ℕ) : refinedGrading (w ++ [(i, ε, q)]) p = refinedGrading w (Equiv.swap i (i + 1) p) +
      (if ε then 1 else -1) *
        if p = i then q.grading.1 else if p = i + 1 then q.grading.2 else 0 := by
  simp [refinedGrading]

/-- For one positive crossing it is the grading of the corner at the two strands. -/
theorem refinedGrading_single (i : ℕ) (q : Corner) :
    (refinedGrading [(i, true, q)] i, refinedGrading [(i, true, q)] (i + 1)) = q.grading := by
  simp [refinedGrading]

/-- The Alexander grading that a vector of strand gradings gives for the upward points `S`. -/
def total (m : ℕ) (S : Finset ℕ) (v : ℕ → ℤ) : ℚ :=
  (∑ p ∈ Finset.Icc 1 m, if p ∈ S then -(v p : ℚ) else v p) / 4

/-- A crossing adds the Alexander contribution of its corner to the total grading, with the
opposite sign if it is negative. -/
theorem total_refinedGrading_concat {m i : ℕ} (hi : 1 ≤ i) (hm : i + 1 ≤ m) (S : Finset ℕ)
    (w : List (ℕ × Bool × Corner)) (ε : Bool) (q : Corner) :
    total m (S.image (Equiv.swap i (i + 1))) (refinedGrading (w ++ [(i, ε, q)])) =
      total m S (refinedGrading w) +
        (if ε then 1 else -1) * q.alexander (S.image (Equiv.swap i (i + 1))) i := by
  have hS : ∀ p, p ∈ S.image (Equiv.swap i (i + 1)) ↔ Equiv.swap i (i + 1) p ∈ S := fun p => by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ => by simpa [← h] using ha, fun h => ⟨_, h, by simp⟩⟩
  have key := Equiv.Perm.sum_comp (Equiv.swap i (i + 1)) (Finset.Icc 1 m)
    (fun p => if p ∈ S then -(refinedGrading w p : ℚ) else refinedGrading w p) fun p hp => by
      by_contra h
      refine hp (Equiv.swap_apply_of_ne_of_ne ?_ ?_) <;> rintro rfl <;> simp at h <;> omega
  have h₁ : i ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨hi, by omega⟩
  have h₂ : i + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, hm⟩
  have hsum : ∀ T : Finset ℕ, ∑ p ∈ Finset.Icc 1 m, ((if p = i then
      (if i ∈ T then -(q.grading.1 : ℚ) else q.grading.1) else 0) + if p = i + 1 then
      (if i + 1 ∈ T then -(q.grading.2 : ℚ) else q.grading.2) else 0) = 4 * q.alexander T i := by
    intro T
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos h₁, if_pos h₂,
      Corner.alexander]
    ring
  rw [total, total, ← key, eq_div_of_mul_eq (by norm_num) ((mul_comm _ _).trans (hsum _).symm),
    mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [refinedGrading_concat]
  simp only [hS]
  rcases eq_or_ne p i with rfl | h
  · cases ε <;> simp <;> split_ifs <;> ring
  · rcases eq_or_ne p (i + 1) with rfl | h'
    · cases ε <;> simp <;> split_ifs <;> ring
    · simp [h, h']

/-- The gradings add up along the strands: with a west corner at the first two strands and a
north corner below it at the last two, the strand that ends in the third place has met both
corners. -/
theorem refinedGrading_strands :
    refinedGrading [(1, true, .west), (2, true, .north)] 1 = 1 ∧
      refinedGrading [(1, true, .west), (2, true, .north)] 2 = 1 ∧
      refinedGrading [(1, true, .west), (2, true, .north)] 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [refinedGrading, Corner.grading, Equiv.swap_apply_def]

/-- The two north corners of a crossing and of its inverse cancel, those of two equal crossings
add up. -/
theorem refinedGrading_pair (i : ℕ) :
    refinedGrading [(i, true, .north), (i, false, .north)] = 0 ∧
      refinedGrading [(i, true, .north), (i, true, .north)] i = 2 := by
  constructor
  · funext p
    rcases eq_or_ne p i with rfl | h
    · simp [refinedGrading, Corner.grading]
    · rcases eq_or_ne p (i + 1) with rfl | h'
      · simp [refinedGrading, Corner.grading]
      · simp [refinedGrading, Equiv.swap_apply_of_ne_of_ne h h', h, h']
  · simp [refinedGrading, Corner.grading]

end Published2.RefinedGradingSanity
