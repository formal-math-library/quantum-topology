import Canon.Braid.Basic
import Canon.Braid.Plat
import Canon.Diagram.Presents

/-!
# The links that are plat closures of a braid

## Main definitions

* `Published3.Braid.IsPlatClosure β L`: the link `L` is the plat closure of the braid `β`.
-/

open scoped Manifold

namespace Published3.Braid

open _root_.Braid

/-- The link `L` in `ℝ³` is the **plat closure** of the braid `β` on `2n` strands: neighbouring
strands are joined in pairs, beginning with the leftmost one, both at the top and at the bottom of
the braid. That is, for some word `w` in the Artin generators and their inverses that represents
`β`, the diagram formed from `w` in this way is a diagram of `L`.

See more: aharonov-jones-landau p.8
Convention: the link is oriented, in any of the directions that its components can have; an Artin generator is the crossing whose strand from upper right to lower left is over. -/
def IsPlatClosure {n k : ℕ} (β : BraidGroup (2 * n))
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) : Prop :=
  ∃ w : List (Fin (2 * n - 1) × Bool), BraidGroup.mk (2 * n) (FreeGroup.mk w) = β ∧
    ∃ o : (platClosure n w).Orientation, (platClosure n w).IsDiagramOf o L

end Published3.Braid
