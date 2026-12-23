import Canon.Port.ChangeOfBasePoint.Statements
import Canon.Topology.Category.DeltaGenerated.Quillen.Basepoint

/-!
# Triviality of homotopy sets does not depend on the base point: proof

The library moves cube loops along a path by collaring the cube
(`DeltaGeneratedQuillen.transport`) and shows that this is a bijection of homotopy sets, so
having at most one element passes from one end of the path to the other.
-/

namespace Canon.Port

universe u

/-- If `x` and `y` are joined by a path and there is at most one class of `n`-cubes based at `x`,
then there is at most one class of `n`-cubes based at `y`.

Route: the classical change-of-base-point bijection along a path is
`DeltaGeneratedQuillen.transportEquiv`, whose inverse is the transport along the reversed path;
it holds for every `n`, so the case `n = 0` needs no separate argument. -/
theorem subsingleton_homotopyGroup_of_path_proved {X : Type u} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (n : ℕ) (h : Subsingleton (HomotopyGroup (Fin n) X x)) :
    Subsingleton (HomotopyGroup (Fin n) X y) :=
  (DeltaGeneratedQuillen.transportEquiv γ n).subsingleton

end Canon.Port
