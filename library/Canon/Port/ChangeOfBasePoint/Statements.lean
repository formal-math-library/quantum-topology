import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Independence of triviality of homotopy sets from the base point

Whether the `n`-th homotopy set of a space is a single point does not depend on the base point
chosen within a path component. Here `HomotopyGroup (Fin n) X x` is Mathlib's set of homotopy
classes, relative to the boundary, of maps of the `n`-cube that send the boundary to `x`; for
`n = 0` it is in bijection with the path components of `X`.
-/

namespace Canon.Port

universe u

/-- If `x` and `y` are joined by a path and there is at most one class of `n`-cubes based at `x`,
then there is at most one class of `n`-cubes based at `y`.

Catalogue: qt-thm-w-ref-close-changeofbasepoint -/
theorem subsingleton_homotopyGroup_of_path {X : Type u} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (n : ℕ) (h : Subsingleton (HomotopyGroup (Fin n) X x)) :
    Subsingleton (HomotopyGroup (Fin n) X y) := sorry

end Canon.Port
