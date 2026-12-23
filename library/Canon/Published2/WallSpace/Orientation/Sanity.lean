/-
Tests for consistent orientations of walls.
-/
import Canon.Published.GroupTheory.WallSpace.Sanity
import Canon.Published2.WallSpace.Orientation

/-!
# Tests for consistent orientations of walls

* Each point orients the walls consistently.
* The consistent orientations are those that contain with a half-space every larger one, which is
  Sageev's condition.
* On the line of the integers an orientation is consistent when it points to the right up to some
  place and to the left from there on, or always to one side: there are two more than points.
* On the vertices of a cube all walls cross, and every orientation is consistent.
-/

namespace Published2.WallSpace.OrientationSanity

universe u v

open Set Published.GroupTheory Published.GroupTheory.WallSpaceSanity

variable {X : Type u} (W : WallSpace.{u, v} X)

/-- Example. The half-spaces around a point orient the walls consistently. -/
theorem isConsistent_mk (x : X) : IsConsistent W fun _ => Quotient.mk _ x :=
  fun _ _ => ⟨x, rfl, rfl⟩

/-- Property. An orientation is consistent exactly when it satisfies Sageev's condition: a
half-space that contains a chosen one is chosen as well. -/
theorem isConsistent_iff_upward_closed {σ : ∀ w, Quotient (W.sides w)} :
    IsConsistent W σ ↔ ∀ v w s, W.halfSpace v (σ v) ⊆ W.halfSpace w s → s = σ w := by
  constructor
  · intro h v w s hs
    obtain ⟨x, hx, hx'⟩ := h v w
    exact (hs hx).symm.trans hx'
  · intro h v w
    by_contra hne
    obtain ⟨a, b, hab, -⟩ := Nat.card_eq_two_iff.1 (W.card_sides w)
    have : Nontrivial (Quotient (W.sides w)) := ⟨a, b, hab⟩
    obtain ⟨t, ht⟩ := exists_ne (σ w)
    refine ht (h v w t fun x hx => ?_)
    rw [← compl_halfSpace W ht.symm]
    exact fun hx' => hne ⟨x, hx, hx'⟩

/-- The half-spaces of a wall of the line are the numbers up to the wall and the others. -/
private theorem mem_halfSpace_line {n : ℤ} (s : Quotient (line.sides n)) :
    (∀ x, x ∈ line.halfSpace n s ↔ n < x) ∨ ∀ x, x ∈ line.halfSpace n s ↔ x ≤ n := by
  obtain ⟨y, rfl⟩ := s.exists_rep
  have h (x : ℤ) : x ∈ line.halfSpace n (Quotient.mk _ y) ↔ (x ≤ n ↔ y ≤ n) :=
    Quotient.eq.trans eq_iff_iff
  by_cases hy : y ≤ n
  · exact .inr fun x => (h x).trans (iff_true_right hy)
  · exact .inl fun x => (h x).trans ((iff_false_right hy).trans not_le)

/-- Example. On the line of the integers an orientation is consistent when no wall that points to
the left lies before one that points to the right. -/
theorem line_isConsistent_iff {σ : ∀ w, Quotient (line.sides w)} :
    IsConsistent line σ ↔ ∀ m n : ℤ, m ≤ n → n + 1 ∈ line.halfSpace n (σ n) →
      m + 1 ∈ line.halfSpace m (σ m) := by
  constructor
  · intro h m n hmn hn
    rcases mem_halfSpace_line (σ m) with hm | hm
    · exact (hm _).2 (lt_add_one m)
    · obtain ⟨x, h1, h2⟩ := h m n
      rcases mem_halfSpace_line (σ n) with hn' | hn'
      · exact absurd (((hm x).1 h1).trans hmn) (not_le.2 ((hn' x).1 h2))
      · exact absurd ((hn' _).1 hn) (not_le.2 (lt_add_one n))
  · intro h (v : ℤ) (w : ℤ)
    rcases mem_halfSpace_line (σ v) with hv | hv <;> rcases mem_halfSpace_line (σ w) with hw | hw
    · exact ⟨max v w + 1, (hv _).2 (Int.lt_add_one_iff.2 (le_max_left v w)),
        (hw _).2 (Int.lt_add_one_iff.2 (le_max_right v w))⟩
    · refine ⟨w, (hv _).2 (lt_of_not_ge fun hwv => ?_), (hw _).2 le_rfl⟩
      exact not_le.2 (lt_add_one w) ((hw _).1 (h w v hwv ((hv _).2 (lt_add_one v))))
    · refine ⟨v, (hv _).2 le_rfl, (hw _).2 (lt_of_not_ge fun hvw => ?_)⟩
      exact not_le.2 (lt_add_one v) ((hv _).1 (h v w hvw ((hw _).2 (lt_add_one w))))
    · exact ⟨min v w, (hv _).2 (min_le_left v w), (hw _).2 (min_le_right v w)⟩

/-- Non-example. On the line, the orientation with the wall after `0` pointing to the left and all
others to the right is not consistent: no number lies before the wall after `0` and behind the
next one. -/
theorem line_not_isConsistent :
    ¬ IsConsistent line fun w : ℤ => Quotient.mk _ (if w = 0 then w else w + 1) := by
  intro h
  obtain ⟨x, hx, hx'⟩ := h (0 : ℤ) (1 : ℤ)
  have h0 : x ≤ 0 ↔ (if (0 : ℤ) = 0 then (0 : ℤ) else 0 + 1) ≤ 0 := eq_iff_iff.1 (Quotient.exact hx)
  have h1 : x ≤ 1 ↔ (if (1 : ℤ) = 0 then (1 : ℤ) else 1 + 1) ≤ 1 :=
    eq_iff_iff.1 (Quotient.exact hx')
  norm_num at h0 h1
  omega

/-- Example. On the line, the orientation with all walls pointing to the right is consistent.  No
number lies in all of its half-spaces: it is an end of the line. -/
theorem line_isConsistent_right :
    (IsConsistent line fun w : ℤ => Quotient.mk _ (w + 1)) ∧
      ⋂ w : ℤ, line.halfSpace w (Quotient.mk _ (w + 1)) = ∅ := by
  refine ⟨line_isConsistent_iff.2 fun m _ _ _ => rfl, eq_empty_of_forall_notMem fun x hx => ?_⟩
  have h : x ≤ x ↔ x + 1 ≤ x := eq_iff_iff.1 (Quotient.exact (mem_iInter.1 hx x))
  exact not_le.2 (lt_add_one x) (h.1 le_rfl)

/-- The vertices of the cube of dimension `n`, with a wall for each direction. -/
def cube (n : ℕ) : WallSpace (Fin n → Bool) where
  Wall := Fin n
  sides i := Setoid.ker (· i = true)
  card_sides i := card_quotient_ker (p := fun x : Fin n → Bool => x i = true) (a := fun _ => true)
    (b := fun _ => false) rfl Bool.false_ne_true
  finite_separating _ _ := toFinite _

/-- Example. All orientations of the walls of a cube are consistent, and each consists of the
half-spaces around one vertex. -/
theorem cube_isConsistent (n : ℕ) (σ : ∀ w, Quotient ((cube n).sides w)) :
    IsConsistent (cube n) σ ∧ ∃! x, ∀ w, σ w = Quotient.mk _ x := by
  have hσ : ∃ x, ∀ w, σ w = Quotient.mk _ x := by
    choose y hy using fun w => (σ w).exists_rep
    refine ⟨fun w => y w w, fun w => (hy w).symm.trans (Quotient.sound ?_)⟩
    exact (rfl : (y w w = true) = (y w w = true))
  obtain ⟨x, hx⟩ := hσ
  refine ⟨?_, x, hx, fun y hy => funext fun i => ?_⟩
  · rw [funext hx]
    exact isConsistent_mk _ x
  · have h : (y i = true) = (x i = true) := Quotient.exact ((hy i).symm.trans (hx i))
    exact Bool.eq_iff_iff.2 (eq_iff_iff.1 h)

end Published2.WallSpace.OrientationSanity
