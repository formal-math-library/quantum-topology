import Canon.CobordismSingularities.Proofs.OneSingularity
import Canon.StandardForms.AnySize.OneSingularity.Statements
import Canon.StandardForms.AnySize.Proofs.PairsReduction

/-!
# The cobordism hypothesis with one kind of singularity, for targets of any size: proof

Both claims are decided on small pieces of the target, which are lifts of small targets, where the
theorem is proved.

## Main results

* `StandardForms.AnySize.one_singularity_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie CobordismSingularities
open CobordismLurie.AnyUniverse

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis with one kind of singularity, for targets of any size.**

Route: for small targets this is
`CobordismSingularities.cobordism_hypothesis_one_singularity_proved`, where the departures from the
proof of Theorem 4.3.11 are recorded.  Departure: the source says nothing of the size of the
target; a target of any universe is reduced to small pieces, for the `∞`-groupoid by
`CobordismLurie.AnyUniverse.isEssentiallyConstant_of_subDiagrams`, and for the pairs by
`isWeakEquivalence_pair_of_small`. -/
theorem one_singularity_proved {n : ℕ} {i : Fin n} (Y : Link n i)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} Y.datum.bord) C) ∧
      IsWeakEquivalence (liftedEvalLinkPairs Y C) := by
  refine ⟨isEssentiallyConstant_of_subDiagrams (isSmallDiagram_liftGamma _)
    (hasKanLevels_of_complete hC) fun T hT => ?_,
    isWeakEquivalence_pair_of_small Y.frInclusion i (liftedEvalLinkPairs_condition Y)
      Y.evalPairs_condition hC fun Z hZ hd =>
        (cobordism_hypothesis_one_singularity_proved Y Z hZ (hd hD)).2⟩
  obtain ⟨P, Z, e, hle, hP, hZ, hd⟩ := exists_small_piece hC T hT
  exact ⟨P, hle, hP, isEssentiallyConstant_of_iso e.hom (isEssentiallyConstant_liftGamma
    (cobordism_hypothesis_one_singularity_proved Y Z hZ (hd hD)).1)⟩

end StandardForms.AnySize
