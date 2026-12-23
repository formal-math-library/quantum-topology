import Canon.Lemmas.Braid.GarsideDivisors
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Published3.Braid.HalfTwistWord

/-!
# Tests for the word of the half twist

The word is written out for four strands. It represents the Garside element, and its formal inverse
represents the inverse of that element. It has `n (n - 1) / 2` letters, one for each pair of
strands, and no shorter word represents the half twist.
-/

namespace Published3.HalfTwistWordSanity

open _root_.Braid

/-- On four strands the word is `σ 2 σ 1 σ 0 σ 2 σ 1 σ 2`. -/
theorem four : halfTwistWord 4 =
    [(2, true), (1, true), (0, true), (2, true), (1, true), (2, true)] := by
  decide

/-- With at most one strand the word is empty. -/
theorem zero_one : halfTwistWord 0 = [] ∧ halfTwistWord 1 = [] := by
  decide

/-- The word represents the Garside element. -/
theorem mk_halfTwistWord (n : ℕ) : BraidGroup.mk n (FreeGroup.mk (halfTwistWord n)) = garside n := by
  have h : halfTwistWord n = ((List.finRange (n - 1)).flatMap fun k =>
      ((List.finRange (n - 1)).filter (k ≤ ·)).reverse).map fun i => (i, true) := by
    rw [halfTwistWord, List.map_flatMap]
  rw [h, mk_map_true_eq_prod, garside, List.map_flatMap, List.flatMap, List.prod_flatten,
    List.map_map]
  rfl

/-- The inverse letters in the opposite order represent the inverse of the Garside element. -/
theorem mk_invRev_halfTwistWord (n : ℕ) :
    BraidGroup.mk n (FreeGroup.mk (FreeGroup.invRev (halfTwistWord n))) = (garside n)⁻¹ := by
  rw [← FreeGroup.inv_mk, map_inv, mk_halfTwistWord]

/-- Every letter is positive. -/
theorem snd_eq_true (n : ℕ) (a : Fin (n - 1) × Bool) (ha : a ∈ halfTwistWord n) : a.2 = true := by
  simp only [halfTwistWord, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨-, -, i, -, rfl⟩ := ha
  rfl

/-- The word has one letter for each pair of strands. -/
theorem length_halfTwistWord (n : ℕ) : (halfTwistWord n).length = n * (n - 1) / 2 := by
  have h := toAdd_exponentSum_garside n
  rw [← mk_halfTwistWord, BraidGroup.toAdd_exponentSum_mk,
    List.countP_eq_length.2 (by simpa using snd_eq_true n),
    List.countP_eq_zero.2 fun a ha => by simp [snd_eq_true n a ha]] at h
  omega

/-- No word for the half twist is shorter. -/
theorem length_le (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (hw : BraidGroup.mk n (FreeGroup.mk w) = garside n) :
    (halfTwistWord n).length ≤ w.length := by
  have h := BraidGroup.toAdd_exponentSum_mk w
  rw [hw, toAdd_exponentSum_garside, ← length_halfTwistWord] at h
  have h1 : w.countP (fun x => x.2 = true) ≤ w.length := List.countP_le_length
  omega

end Published3.HalfTwistWordSanity
