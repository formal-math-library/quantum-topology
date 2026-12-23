/-
The closure of a string link, without any isotopy.
-/
import Canon.Tangle.StringLinkClosure

/-!
# The closure of a string link as it stands

A string link lies in a box and its `i`-th strand runs from the point of the top face over `p i` to
the point of the bottom face below it.  Its closure is the link whose `i`-th component consists of
the `i`-th strand and of an arc outside the box that joins the two ends of this strand.

## Main definitions

* `Published2.StringLinkClosure.IsClosure p T K`: the link `K` of `ℝ³` is a closure of the string
  link `T` over the points `p`.

Up to isotopy of the string link and of the link this is `TangleB.ClosesTo`.
-/

open Set
open scoped Manifold

namespace Published2.StringLinkClosure

/-- `IsClosure p T K` says that the link `K` of `ℝ³` is a **closure of the string link** `T` over
the points `p`: the `i`-th component of `K` runs once along the `i`-th strand of `T`, in its
direction, and returns from the lower end of the strand to the upper one through points of the plane
`y = 0` that lie outside the box of `T`.  As `K` is a link, the returning arcs are disjoint.

See more: nosaka-milnor-orr-invariants p.3
Convention: the returning arcs are any disjoint arcs in the plane `y = 0` outside the box, where the source draws semicircles; the strands run downwards, as in `TangleB.IsStringLink`. -/
def IsClosure {n : ℕ} (p : Fin n → ℝ) (T : TangleB n 0)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  T.IsStringLink p ∧ ∀ i, ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, K i (f s) = TangleB.toSpace (T.arc i s)) ∧
    ∀ t ∈ Ioo (f 1) (f 0 + 2 * Real.pi),
      K i t 1 = 0 ∧ ¬(K i t 0 ∈ Icc 0 T.width ∧ K i t 2 ∈ Icc 0 T.height)

end Published2.StringLinkClosure
