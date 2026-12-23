/-
Values in a target with discrete levels.
-/
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Values in a space with discrete levels

A space with constant discrete levels sees equality only, also after a levelwise weak homotopy
equivalence.

## Main results

* `HigherCat.NUpleSimplicialSpace.eq_of_isEquivalentObj_of_levelwise`: values with discrete
  levels are not identified in a levelwise weakly equivalent space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- Objects of a space with constant discrete levels with equivalent images under a levelwise
weak homotopy equivalence to a space with Kan levels are equal. -/
theorem eq_of_isEquivalentObj_of_levelwise {S : Type u} {Y : NUpleSimplicialSpace.{u} n}
    (f : NUpleSimplicialSpace.const n (discrete.obj S) ⟶ Y)
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hf : ∀ K, IsWeakEquivalence (f.app K))
    {a b : (NUpleSimplicialSpace.const n (discrete.obj S)).Obj}
    (h : IsEquivalentObj Y (objMap f a) (objMap f b)) : a = b := by
  have : SSet.KanComplex (discrete.obj S) := discrete_kanComplex S
  have hY := (isCompleteNFoldSegal_iff_of_levelwise f (fun _ => discrete_kanComplex S) kY hf).1
    (isCompleteNFoldSegal_const_of_kanComplex n (discrete.obj S))
  let φ := f.app (op (zeroIndex n))
  refine congrArg (π₀DiscreteEquiv S) (a₁ := SSet.π₀.mk (X := discrete.obj S) a)
    (a₂ := SSet.π₀.mk (X := discrete.obj S) b) ((hf (op (zeroIndex n))).bijective_mapπ₀.1 ?_)
  exact (SSet.mapπ₀_mk φ a).trans
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 h).trans (SSet.mapπ₀_mk φ b).symm)

end HigherCat.NUpleSimplicialSpace
