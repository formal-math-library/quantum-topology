/-
Tests for the rectangles counted by a blocked grid differential.
-/
import Canon.Published.GridHomology.CountedRectangle
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.EmptyRect
import Mathlib.Tactic

/-!
# Tests for the counted rectangles

The differential of the library's blocked grid complexes is the signed sum, over the counted
rectangles that leave a state, of the generators reached through them.  Passing a counted rectangle
lowers the Maslov grading by one and keeps the Alexander gradings.  On the grids of size two and
three the counted rectangles are counted for two diagrams of the unknot, and passing two rectangles
that form an annulus is shown to return to the same state.
-/

namespace Published.GridHomology
namespace CountedRectangleSanity

open Grid

variable {n : ℕ}

/-! ### The differential -/

/-- The blocked differential of a generator is the signed sum of the generators reached through
the counted rectangles that leave its state. -/
theorem blockedBoundary_single_eq_sum (G : Diagram n) (k : Type*) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (g : State n × (Fin n → ℕ)) :
    G.blockedBoundary k S Z (Finsupp.single g 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = g.1 ∧ IsCounted G Z r),
        Finsupp.single (across G r.rect g) (((S r : ℤ) : k)) := by
  rw [G.blockedBoundary_single]
  refine Finset.sum_congr (Finset.filter_congr fun r _ => Iff.rfl) fun r hr => ?_
  have h := (Finset.mem_filter.1 hr).2.1
  rw [one_mul, across, ← h, r.tgt_eq]

/-- Passing a counted rectangle lowers the Maslov grading of a generator by one and keeps its
Alexander multi-grading. -/
theorem generatorDegree_across (G : Diagram n) (Z : Finset (Fin n)) (r : EmptyRectB n)
    (h : IsCounted G Z r) (m : Fin n → ℕ) :
    G.generatorDegree (across G r.rect (r.src, m)) = G.generatorDegree (r.src, m) + (-1, 0) := by
  have := G.generatorDegree_tgt r h.1 m
  rwa [r.tgt_eq] at this

/-! ### Counted rectangles -/

/-- Blocking more markings leaves fewer rectangles. -/
theorem isCounted_anti (G : Diagram n) {Z Z' : Finset (Fin n)} (hZ : Z ⊆ Z') (r : EmptyRectB n)
    (h : IsCounted G Z' r) : IsCounted G Z r :=
  ⟨h.1, fun i hi => h.2 i (hZ hi)⟩

/-- Through a rectangle that is counted when every marking is blocked, the exponents do not
change. -/
theorem across_of_isCounted_univ (G : Diagram n) (r : EmptyRectB n)
    (h : IsCounted G Finset.univ r) (m : Fin n → ℕ) :
    across G r.rect (r.src, m) = (r.tgt, m) := by
  have h0 : G.rectExponent r.rect = 0 :=
    funext fun i => G.rectExponent_eq_zero (h.2 i (Finset.mem_univ i))
  rw [across, h0, add_zero, r.tgt_eq]

/-- The diagram of the unknot of grid number two with its `O`s on the diagonal. -/
def unknotTwo : Diagram 2 := ⟨1, Equiv.swap 0 1, by decide⟩

/-- On this diagram the two rectangles that leave the identity state are the cells of the two
`O`s: both are counted when no `O` is blocked, one when the `O` of one column is blocked, and none
when both are. -/
theorem card_counted_unknotTwo :
    (Finset.univ.filter fun r : EmptyRectB 2 => r.src = 1 ∧ IsCounted unknotTwo ∅ r).card = 2 ∧
    (Finset.univ.filter fun r : EmptyRectB 2 => r.src = 1 ∧ IsCounted unknotTwo {0} r).card = 1 ∧
    (Finset.univ.filter fun r : EmptyRectB 2 =>
      r.src = 1 ∧ IsCounted unknotTwo Finset.univ r).card = 0 := by
  decide

/-- The two rectangles that leave the other state are the cells of the two `X`s, which are always
blocked. -/
theorem not_isCounted_unknotTwo : ∀ (Z : Finset (Fin 2)) (r : EmptyRectB 2),
    r.src = Equiv.swap 0 1 → ¬ IsCounted unknotTwo Z r := by
  decide

/-- The diagram of the unknot of grid number three with its `O`s in the cells `(i, i)` and its
`X`s in the cells `(i, i + 1)`. -/
def unknotThree : Diagram 3 := ⟨1, finRotate 3, by decide⟩

set_option maxRecDepth 100000 in
/-- With every marking blocked, three rectangles that leave the state with points `(0, 2)`,
`(1, 0)`, `(2, 1)` are counted: the three cells without a marking.  None that leaves the identity
state is counted. -/
theorem card_counted_unknotThree :
    (Finset.univ.filter fun r : EmptyRectB 3 =>
      r.src = (finRotate 3)⁻¹ ∧ IsCounted unknotThree Finset.univ r).card = 3 ∧
    (Finset.univ.filter fun r : EmptyRectB 3 =>
      r.src = 1 ∧ IsCounted unknotThree Finset.univ r).card = 0 := by
  decide

/-! ### Passing a rectangle -/

/-- On the diagram `unknotThree`, the cell of an `O` leads from the identity state to the state with
points `(0, 1)`, `(1, 0)`, `(2, 2)`, and multiplies by the variable of this `O`. -/
theorem across_unknotThree_one :
    across unknotThree ⟨0, 1, 0, 1, by decide, by decide⟩ (1, ![0, 5, 0]) =
      (Equiv.swap 0 1, ![1, 5, 0]) := by
  decide

/-- The cell `(0, 2)` without a marking leads from the state with points `(0, 2)`, `(1, 0)`,
`(2, 1)` to the state with points `(0, 0)`, `(1, 2)`, `(2, 1)`. -/
theorem across_unknotThree_rotate :
    across unknotThree ⟨0, 1, 2, 0, by decide, by decide⟩ ((finRotate 3)⁻¹, 0) =
      (Equiv.swap 1 2, 0) := by
  decide

/-- If a rectangle `r` connects the state `x` to the state `y`, then `y` is the state reached from
`x` through `r`. -/
theorem across_fst (G : Diagram n) (r : RectB n) (x y : State n) (m : Fin n → ℕ)
    (hx : x r.left = r.bottom ∧ x r.right = r.top) (hy : y r.left = r.top ∧ y r.right = r.bottom)
    (hxy : ∀ i, i ≠ r.left → i ≠ r.right → y i = x i) : (across G r (x, m)).1 = y := by
  ext i
  simp only [across, Equiv.Perm.mul_apply]
  by_cases h₁ : i = r.left
  · rw [h₁, Equiv.swap_apply_left, hx.2, hy.1]
  · by_cases h₂ : i = r.right
    · rw [h₂, Equiv.swap_apply_right, hx.1, hy.2]
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, hxy i h₁ h₂]

/-- The exponent at a column is raised by one if the `O` of the column lies in the rectangle, and
kept otherwise. -/
theorem across_snd (G : Diagram n) (r : RectB n) (g : State n × (Fin n → ℕ)) (i : Fin n) :
    (across G r g).2 i =
      g.2 i + if InArc r.left r.right i ∧ InArc r.bottom r.top (G.O i) then 1 else 0 := by
  simp only [across, Diagram.rectExponent, RectB.chain, Pi.add_apply]
  split_ifs <;> rfl

/-- After a rectangle one can pass the rectangle above it, between the same vertical circles.  This
leads back to the first state, and the exponents of the columns between the two circles are raised
by one: the two rectangles form a vertical annulus. -/
theorem across_across_vertical (G : Diagram n) (r : RectB n) (g : State n × (Fin n → ℕ)) :
    across G ⟨r.left, r.right, r.top, r.bottom, r.left_ne_right, r.bottom_ne_top.symm⟩
        (across G r g) =
      (g.1, g.2 + fun i => if InArc r.left r.right i then 1 else 0) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [across, mul_assoc, Equiv.swap_mul_self, mul_one]
  · have h : InArc r.top r.bottom (G.O i) ↔ ¬ InArc r.bottom r.top (G.O i) := by
      have := r.bottom_ne_top; unfold InArc; omega
    simp only [across_snd, Pi.add_apply, h]
    by_cases h₁ : InArc r.left r.right i <;> by_cases h₂ : InArc r.bottom r.top (G.O i) <;>
      simp [h₁, h₂]

end CountedRectangleSanity
end Published.GridHomology
