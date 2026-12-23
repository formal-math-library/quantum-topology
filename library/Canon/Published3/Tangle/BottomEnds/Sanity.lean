/-
Tests for the row of ends of a bottom tangle.
-/
import Canon.Published3.Tangle.BottomEnds
import Canon.Published3.Tangle.DualEnds
import Canon.Published3.Tangle.EndsObject

/-!
# Tests for the row of ends of a bottom tangle

* Two components: down, up, down, up.
* The component number `i` has its ends at the places `2 i` and `2 i + 1`; the first one runs
  downwards, the second one upwards.
* Bottom tangles side by side; the row of ends of one component is its own dual, and its object is
  `V^* ⊗ V`.
-/

namespace Published3.BottomEndsSanity

universe u v w

open CategoryTheory MonoidalCategory

variable {I : Type w}

/-- The row `b ⊗ b` of a bottom tangle with two components of the colours `i` and `j`. -/
theorem bottomEnds_pair (i j : I) :
    bottomEnds [i, j] = [(i, false), (i, true), (j, false), (j, true)] :=
  rfl

/-- There are two ends for every component. -/
theorem length_bottomEnds (c : List I) : (bottomEnds c).length = 2 * c.length := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    rw [show bottomEnds (i :: c) = (i, false) :: (i, true) :: bottomEnds c from rfl]
    simp only [List.length_cons, ih]
    omega

/-- The two ends of the component number `k`: the strand runs downwards at the first one and upwards
at the second one. -/
theorem bottomEnds_place (c : List I) (k : ℕ) :
    (bottomEnds c)[2 * k]? = c[k]?.map (·, false) ∧
      (bottomEnds c)[2 * k + 1]? = c[k]?.map (·, true) := by
  induction c generalizing k with
  | nil => simp [bottomEnds]
  | cons i c ih =>
    cases k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k => exact ih k

/-- Bottom tangles side by side: `b ^ ⊗ (m + n)` is `b ^ ⊗ m ⊗ b ^ ⊗ n`. -/
theorem bottomEnds_append (c d : List I) : bottomEnds (c ++ d) = bottomEnds c ++ bottomEnds d := by
  simp [bottomEnds]

/-- The row `b` is its own dual, and so is `b ^ ⊗ n`, up to the order of the colours. -/
theorem dualEnds_bottomEnds (c : List I) : dualEnds (bottomEnds c) = bottomEnds c.reverse := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    rw [List.reverse_cons, bottomEnds_append, ← ih]
    simp [dualEnds, bottomEnds, TangleEnd.flip]

/-- The object of the ends of one component with the colour `V` is `V^* ⊗ V`. -/
theorem endsObject_bottomEnds {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (F : I → C) (i : I) :
    endsObject F (bottomEnds [i]) = (F i)ᘁ ⊗ F i ⊗ 𝟙_ C :=
  rfl

end Published3.BottomEndsSanity
