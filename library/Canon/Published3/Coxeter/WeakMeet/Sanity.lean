/-
Tests for the meet of two elements of a Coxeter group.
-/
import Canon.Published3.Coxeter.WeakMeet

/-!
# Tests for the meet in the weak order

* The meet is the greatest lower bound, and the only one.
* The meet with a simple reflection, and with an element above.
* In a dihedral group of order at least six, and in the infinite one, the elements `s_i s_j` and
  `s_j s_i` have the meet `1`, although for the order six they have a common inversion.
-/

namespace Published3.Coxeter.WeakMeetSanity

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The meet is the greatest lower bound. -/
theorem isGLB_weakMeet (v w : W) : @IsGLB W (weakOrder cs).toLE {v, w} (weakMeet cs v w) := by
  let := weakOrder cs
  obtain ⟨h1, h2, h3⟩ := (exists_meet cs v w).choose_spec
  refine ⟨?_, fun u hu => h3 u (hu (Set.mem_insert v _)) (hu (Set.mem_insert_of_mem v rfl))⟩
  rintro u (rfl | rfl)
  · exact h1
  · exact h2

/-- The greatest lower bound is unique. -/
theorem eq_weakMeet {v w m : W} (h : @IsGLB W (weakOrder cs).toLE {v, w} m) :
    m = weakMeet cs v w := by
  let := weakOrder cs
  exact h.unique (isGLB_weakMeet cs v w)

/-- The meet of an element and one above it. -/
theorem weakMeet_eq_left_iff {v w : W} : weakMeet cs v w = v ↔ (weakOrder cs).le v w := by
  let := weakOrder cs
  refine ⟨fun h => ?_, fun h => (eq_weakMeet cs ⟨?_, fun u hu => hu (Set.mem_insert v _)⟩).symm⟩
  · have h' := (isGLB_weakMeet cs v w).1 (Set.mem_insert_of_mem v rfl)
    rwa [h] at h'
  · rintro u (rfl | rfl)
    · exact le_refl u
    · exact h

/-- The meet of two elements without a common left descent. -/
theorem weakMeet_eq_one {v w : W} (h : ∀ i, cs.IsLeftDescent v i → ¬ cs.IsLeftDescent w i) :
    weakMeet cs v w = 1 := by
  let := weakOrder cs
  by_contra hm
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hm
  exact h i (isLeftDescent_of_le ((isGLB_weakMeet cs v w).1 (Set.mem_insert v _)) hi)
    (isLeftDescent_of_le ((isGLB_weakMeet cs v w).1 (Set.mem_insert_of_mem v rfl)) hi)

/-- The elements `s_i s_j` and `s_j s_i` have only the prefix `1` in common when the order of
`s_i s_j` is at least three. -/
theorem weakMeet_dihedral {i j : B} (h : M i j = 0 ∨ 3 ≤ M i j) :
    weakMeet cs (cs.simple i * cs.simple j) (cs.simple j * cs.simple i) = 1 := by
  have h3 : cs.length (cs.simple i * (cs.simple j * cs.simple i)) = 3 := by
    have h' := (isReduced_alternatingWord cs (i := j) (j := i) (k := 3)
      (by rwa [M.symmetric j i])).eq
    simpa [alternatingWord, wordProd_cons] using h'
  have h1 (k : B) : cs.length (cs.simple k) = 1 := cs.length_simple k
  refine weakMeet_eq_one cs fun k hk hk' => ?_
  have hω : cs.simple i * cs.simple j = cs.wordProd [i, j] := by simp [wordProd_cons]
  rw [hω] at hk
  obtain ⟨l, hl, he⟩ := exists_eraseIdx_of_isLeftDescent cs hk
  have hl' : l = 0 ∨ l = 1 := by
    simp only [List.length_cons, List.length_nil] at hl
    omega
  rcases hl' with rfl | rfl
  · have hki : cs.simple k = cs.simple i := by
      simpa [wordProd_cons, ← mul_assoc, mul_eq_one_iff_eq_inv] using he
    have h2 := cs.length_mul_le (cs.simple j) (cs.simple i)
    have h4 := cs.isLeftDescent_iff.1 hk'
    rw [hki, h3] at h4
    rw [h1, h1] at h2
    omega
  · have hki : cs.simple k = cs.simple i * (cs.simple j * cs.simple i) := by
      have he' : cs.simple k * (cs.simple i * cs.simple j) = cs.simple i := by
        simpa [wordProd_cons] using he
      rw [eq_mul_inv_of_mul_eq he', mul_inv_rev, cs.inv_simple, cs.inv_simple]
    have h2 := h1 k
    rw [hki, h3] at h2
    omega

end Published3.Coxeter.WeakMeetSanity
