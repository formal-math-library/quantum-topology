import Canon.TangleGeneral.Values.Proofs.Mirror.Shapes
import Canon.TangleGeneral.Values.Proofs.Plane

/-!
# Planes read backwards

A plane read backwards in its first direction is a plane: the Segal conditions and globularity do
not see the reflection, and completeness is asked in the other direction alone.

## Main results

* `TangleGeneral.Values.isNFoldSegal_reverse`: reversing keeps `n`-fold Segal spaces.
* `TangleGeneral.Values.IsPlane.reverse`: a plane read backwards is a plane.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismGeneral.Values (revDirections)

noncomputable section

namespace TangleGeneral.Values

/-- Reading a direction backwards keeps `n`-fold Segal spaces. -/
theorem isNFoldSegal_reverse {N : ℕ} (i : Fin N) {Y : NUpleSimplicialSpace.{0} N}
    (hY : IsNFoldSegal Y) : IsNFoldSegal (reverse i Y) := by
  refine ⟨CobordismGeneral.Values.isNUpleSegal_revDirections i hY.1, fun j k k' ↦ ?_⟩
  change IsWeakEquivalence (Y.map ((freezeFunctor j k ⋙ revDirections i).map (toZero k')).op)
  rw [show (freezeFunctor j k ⋙ revDirections i).map (toZero k') =
      (freezeFunctor j k).map (toZero k') from
    eq_of_heq ((Functor.hcongr_hom
        (CobordismGeneral.Values.freezeFunctor_comp_revDirections i j k) (toZero k')).trans
      (heq_of_eq (congrArg (freezeFunctor j k).map
        (CobordismGeneral.Values.revDirections_map_toZero i k'))))]
  exact hY.2 j k k'

/-- **A plane read backwards in its first direction is a plane.** -/
theorem IsPlane.reverse {Y : Local.Diagram 2} (hY : IsPlane Y) :
    IsPlane (Values.reverse 0 Y) where
  fibrant := isInjectivelyFibrant_reverse 0 hY.fibrant
  segal := isNFoldSegal_reverse 0 hY.segal
  complete k :=
    (CobordismGeneral.Values.slice_revDirections_of_ne (X := Y) 0
      (by decide : (1 : Fin 2) ≠ 0) (zeroAfter 1 k)) ▸ hY.complete k

end TangleGeneral.Values
