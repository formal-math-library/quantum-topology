/-
The insertion of a braid into a knot.
-/
import Canon.Knot.GoussarovMove

/-!
# The insertion of a braid into a knot

Stanford compares the finite type invariants of two knots when parallel strands of one of them are
replaced by a pure braid.  The moves of Goussarov and Habiro are the case of the Brunnian braids.

## Main definitions

* `Published2.Braid.IsInsertion w K K'`: the knot `K` is the knot `K'` with the braid of the word
  `w` inserted, up to isotopy.
-/

open scoped Manifold

namespace Published2.Braid

/-- The knot `K` is, up to isotopy, the knot `K'` **with the braid of the word `w` inserted**: there
are knots isotopic to `K` and to `K'` such that

* the first one meets the standard box of braids exactly in the geometric braid of `w`;
* the second one meets the box exactly in `n` parallel strands, the vertical segments over
  `0, …, n - 1`;
* the two knots are at the same point at every parameter at which one of them is outside the box.

The knots may run through the strands in either direction, and in any order.

See more: standard notion (Stanford, Braid commutators and Vassiliev invariants, Pacific J. Math. 174, 1996)
Convention: the ball in which the strands are parallel has been carried to the standard box by the isotopy; the braid is given by a word, which can only be inserted if the braid is pure. -/
def IsInsertion {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∃ k k' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
    k.IsotopicB K ∧ k'.IsotopicB K' ∧
      Knot.IsGoussarovMove.IsReplacement (_root_.Braid.braidBox n) (_root_.Braid.geometricBraid w)
        (_root_.Braid.geometricBraid ([] : List (Fin (n - 1) × Bool))) k k'

end Published2.Braid
