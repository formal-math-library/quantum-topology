/-
The components of the tangle drawn by a sliced diagram, and its end points on them.
-/
import Canon.Published3.Tangle.SlicedTangle
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The components of a sliced tangle diagram

The horizontal lines that cut a sliced diagram into simple tangles meet the tangle in finitely many
points, among them its end points on the lowest and on the highest line.  Every component of the
tangle, an arc or a circle, runs through such points, and two of them lie on one component exactly
when they are joined by a chain of strands of the simple tangles.

## Main definitions

* `SlicedTangle.Component T`: the components of the tangle drawn by `T`.
* `SlicedTangle.endComponent T`: the component on which an end point lies.
* `SlicedTangle.numComponents T`: the number of components.
-/

universe u v

namespace Published3

open Diagram.Layered

variable {I : Type u} {K : Type v}

namespace SlicedTangle

/-- The ends on the line number `k` of a word of simple tangles that starts with the ends `s`: the
line number `0` lies below the first simple tangle and carries the ends `s`, the line number `k + 1`
lies above the simple tangle number `k`, counted from `0`. -/
def line (top : K → List (TangleEnd I)) (s : List (TangleEnd I)) (w : List (SimpleTangle I K)) :
    ℕ → List (TangleEnd I)
  | 0 => s
  | k + 1 => (w[k]?.map (SimpleTangle.top top)).getD []

/-- A strand of a simple tangle of the word `w` joins the points `x` and `y`; the point `(k, i)` is
the one number `i`, from the left, on the line number `k`, both counted from `0`.  The simple tangle
`(p, g, q)` number `k` joins points on the lines `k` and `k + 1`: each vertical strand of `p` and of
`q` joins its two ends; if `g` is a cap it joins the two points below it, if it is a cup the two
points above it, and if it is a crossing each point below it to the opposite one above it.  A coupon
joins no points. -/
def Joined (bot top : K → List (TangleEnd I)) (w : List (SimpleTangle I K)) (x y : ℕ × ℕ) : Prop :=
  ∃ (k : ℕ) (p q : List (TangleEnd I)) (g : ElementaryTangle I K), w[k]? = some (p, g, q) ∧
    ((∃ i < p.length, x = (k, i) ∧ y = (k + 1, i)) ∨
      (∃ i < q.length, x = (k, p.length + (ElementaryTangle.bottom bot g).length + i) ∧
        y = (k + 1, p.length + (ElementaryTangle.top top g).length + i)) ∨
      (∃ a, g = .cap a ∧ x = (k, p.length) ∧ y = (k, p.length + 1)) ∨
      (∃ a, g = .cup a ∧ x = (k + 1, p.length) ∧ y = (k + 1, p.length + 1)) ∨
      ∃ a b over, g = .cross a b over ∧
        (x = (k, p.length) ∧ y = (k + 1, p.length + 1) ∨
          x = (k, p.length + 1) ∧ y = (k + 1, p.length)))

variable {bot top : K → List (TangleEnd I)} {s t : List (TangleEnd I)}

/-- The points in which the lines of a sliced diagram meet the tangle. -/
abbrev Point (T : SlicedTangle bot top s t) : Type :=
  Σ k : Fin (T.1.length + 1), Fin (line top s T.1 k).length

/-- The **components** of the tangle drawn by a sliced diagram `T`, its arcs and its circles: the
classes of the points in which the lines of the diagram meet the tangle, where two points belong to
one class when a chain of strands of the simple tangles leads from one to the other.

See more: khovanov-functor-valued-tangles p.27
Convention: coupons are allowed in a diagram, and a strand may end at one; without coupons the components are arcs with two end points and circles. -/
def Component (T : SlicedTangle bot top s t) : Type :=
  Quot fun x y : Point T => Joined bot top T.1 (x.1, x.2) (y.1, y.2)

/-- The last line of a diagram carries the ends above it. -/
theorem line_length {w : List (SimpleTangle I K)} (h : IsPath TangleEnd.flip bot top s w t) :
    line top s w w.length = t := by
  induction w generalizing s with
  | nil => exact h
  | cons l w ih =>
    rcases w with _ | ⟨l', w⟩
    · exact h.2
    · exact ih h.2

/-- The component of the tangle drawn by `T` on which an end point lies: `Sum.inl i` is the end
point number `i` below, `Sum.inr j` the end point number `j` above, counted from the left and from
`0`.  Together with the set of components this is the skeleton of the tangle: a one-dimensional
manifold with its boundary points divided into two ordered subsets.

See more: cdm-vassiliev-book p.28 -/
def endComponent (T : SlicedTangle bot top s t) : Fin s.length ⊕ Fin t.length → T.Component
  | .inl i => Quot.mk _ ⟨0, i⟩
  | .inr j => Quot.mk _ ⟨Fin.last _, j.cast (congrArg List.length (line_length T.2).symm)⟩

/-- The number of components, arcs and circles together, of the tangle drawn by `T`.

See more: khovanov-functor-valued-tangles p.27 -/
noncomputable def numComponents (T : SlicedTangle bot top s t) : ℕ :=
  Nat.card T.Component

end SlicedTangle

end Published3
