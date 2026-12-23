/-
Tests for orientable quadratic words.
-/
import Canon.Published3.GroupTheory.OrientableQuadraticWord
import Canon.Published3.Surface.QuadraticWord
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Count
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Tests for orientable quadratic words

* The commutator word is orientable and quadratic; a square, a word with a single letter and a word
  with a letter that occurs four times are not.
* Each letter occurs once with either sign, or not at all.
* The word of an orientable quadratic word lies in the commutator subgroup of the free group.
* The products of commutators of `Published3.quadraticWord` are given by such words.
-/

namespace Published3.OrientableQuadraticWordSanity

variable {α : Type*}

/-- Example: the commutator word `x y x⁻¹ y⁻¹`. -/
theorem isOrientableQuadratic_commutator :
    IsOrientableQuadratic [((0 : Fin 2), true), (1, true), (0, false), (1, false)] := by
  unfold IsOrientableQuadratic
  decide

/-- Non-example: the square `x x` is quadratic but not orientable. -/
theorem not_isOrientableQuadratic_square :
    ¬ IsOrientableQuadratic [((0 : Fin 2), true), (0, true)] := by
  unfold IsOrientableQuadratic
  decide

/-- Non-example: in `x y x⁻¹` the letter `y` occurs only once. -/
theorem not_isOrientableQuadratic_conjugate :
    ¬ IsOrientableQuadratic [((0 : Fin 2), true), (1, true), (0, false)] := by
  unfold IsOrientableQuadratic
  decide

/-- Non-example: in `x x x⁻¹ x⁻¹` the letter `x` occurs four times. -/
theorem not_isOrientableQuadratic_four :
    ¬ IsOrientableQuadratic [((0 : Fin 1), true), (0, true), (0, false), (0, false)] := by
  unfold IsOrientableQuadratic
  decide

/-- Property: a word is orientable and quadratic exactly when each letter occurs once with either
sign, or not at all. -/
theorem isOrientableQuadratic_iff_count [DecidableEq α] (w : List (α × Bool)) :
    IsOrientableQuadratic w ↔ ∀ a, (w.count (a, true) = 1 ∧ w.count (a, false) = 1) ∨
      (w.count (a, true) = 0 ∧ w.count (a, false) = 0) := by
  constructor
  · rintro ⟨hn, hi⟩ a
    by_cases h : (a, true) ∈ w
    · exact .inl ⟨List.count_eq_one_of_mem hn h, List.count_eq_one_of_mem hn (hi _ h)⟩
    · have h' : (a, false) ∉ w := fun h0 => h (hi _ h0)
      exact .inr ⟨List.count_eq_zero.2 h, List.count_eq_zero.2 h'⟩
  · intro h
    refine ⟨List.nodup_iff_count_le_one.2 fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨a, _ | _⟩ := x <;> have := h a <;> omega
    · obtain ⟨a, b⟩ := x
      have h0 : w.count (a, b) ≠ 0 := fun h0 => List.count_eq_zero.1 h0 hx
      refine List.count_pos_iff.1 ?_
      cases b <;> have := h a <;> simp only [Bool.not_false, Bool.not_true] <;> omega

/-- Property: the element of the free group given by an orientable quadratic word lies in the
commutator subgroup. -/
theorem mk_mem_commutator {w : List (α × Bool)} (h : IsOrientableQuadratic w) :
    FreeGroup.mk w ∈ commutator (FreeGroup α) := by
  classical
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  have h1 : (Abelianization.of : FreeGroup α →* _) =
      FreeGroup.lift fun a => Abelianization.of (FreeGroup.of a) := by
    ext a
    simp
  rw [h1, FreeGroup.lift_mk, ← List.prod_toFinset _ h.1]
  refine Finset.prod_involution (fun x _ => (x.1, !x.2)) (fun x _ => ?_) (fun x _ _ h0 => ?_)
    (fun x hx => ?_) fun x _ => ?_
  · obtain ⟨a, _ | _⟩ := x <;> simp
  · have := congrArg Prod.snd h0
    simp at this
  · exact List.mem_toFinset.2 (h.2 x (List.mem_toFinset.1 hx))
  · simp

/-- Property: a product of commutators of distinct generators is given by an orientable quadratic
word. -/
theorem exists_isOrientableQuadratic (l : List (α × α))
    (hl : (l.flatMap fun p => [p.1, p.2]).Nodup) :
    ∃ w, IsOrientableQuadratic w ∧ FreeGroup.mk w = quadraticWord (l.map Sum.inl) := by
  classical
  refine ⟨l.flatMap fun p => [(p.1, true), (p.2, true), (p.1, false), (p.2, false)],
    (isOrientableQuadratic_iff_count _).2 fun a => ?_, ?_⟩
  · have hcount : ∀ b : Bool, (l.flatMap fun p => [(p.1, true), (p.2, true), (p.1, false),
        (p.2, false)]).count (a, b) = (l.flatMap fun p => [p.1, p.2]).count a := fun b => by
      clear hl
      induction l with
      | nil => rfl
      | cons p l ih => cases b <;> simp [List.count_cons, ih]
    have := List.nodup_iff_count_le_one.1 hl a
    rw [hcount, hcount]
    omega
  · clear hl
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih]
      rfl

end Published3.OrientableQuadraticWordSanity
