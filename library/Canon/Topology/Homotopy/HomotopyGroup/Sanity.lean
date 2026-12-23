import Canon.Topology.Homotopy.HomotopyGroup
import Mathlib.Algebra.Category.Grp.Zero

universe u

open CategoryTheory Limits

namespace PointedTopCat.HomotopyGroupFunctor

/-- A homotopy-group functor vanishes on a one-point space.
Catalogue: ht-con-cohomology-groups-h-p-q-x-of-a-cosimplicial-pointed-space. -/
theorem isZero_obj_of_subsingleton {n : ℕ} (π : HomotopyGroupFunctor.{u} n) (X : PointedTopCat.{u})
    [Subsingleton X.right] : IsZero (π.functor.obj X) := by
  have : Subsingleton (Additive (HomotopyGroup (Fin (n + 2)) X.right X.pt)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun γ δ =>
      congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩
  have := (π.equiv X).toEquiv.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

end PointedTopCat.HomotopyGroupFunctor
