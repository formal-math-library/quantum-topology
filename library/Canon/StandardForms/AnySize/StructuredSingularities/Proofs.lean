import Canon.CobordismSingularities.Structured.Proofs.CobordismHypothesis
import Canon.StandardForms.AnySize.StructuredSingularities.Proofs.Forget
import Canon.StandardForms.AnySize.StructuredSingularities.Statements

/-!
# The cobordism hypothesis with singularities, for targets of any size: proof

The clauses with theories are decided on small pieces of the target, which are lifts of small
targets, where the cobordism hypothesis with singularities is proved; restriction along forgetting
the smoothings of frames is a weak equivalence in any universe.

## Main results

* `StandardForms.AnySize.structured_singularities_proved`: the theorem.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse CobordismSingularities

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis with singularities, for targets of any size.**

Route: the source deduces Theorem 4.3.11 from Theorem 2.4.18, from Theorem 4.3.19 and from the
observation that the bordisms of the datum are the cone of a functor; for small targets this is
`CobordismSingularities.cobordism_hypothesis_singularities_proved`, with the departures named there.
Departure: the source says nothing of the size of the target; targets of any universe are reduced
to small pieces by `isWeakEquivalence_precomp_liftCell` for the two evaluations, by
`CobordismLurie.AnyUniverse.isEssentiallyConstant_of_subDiagrams` for the `∞`-groupoid and by
`isWeakEquivalence_liftedEvalStructuredPairs_of_small` for the pairs, whose arrows are a
contractible choice once their theories are given, by `HigherCat.isWeakEquivalence_forgetGraph`; the
backward maps of the zigzag are weak equivalences in any universe by
`isWeakEquivalence_precomp_liftedForgetVertex`. -/
theorem structured_singularities_proved {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))
    [∀ j, T2Space (X.bundle j).Base]
    (hX : ∀ j, Nonempty (Topology.CWComplex (Set.univ : Set (X.bundle j).Base)))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    (IsWeakEquivalence (liftedEvalLoopPoint k (n - (k + 1)) X.length_eq C) ∧
      IsWeakEquivalence (liftedEvalLoopHalfInterval k (n - (k + 1)) X.length_eq C)) ∧
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} X.bord) C) ∧
    IsWeakEquivalence X.forgetSmoothing ∧
    IsWeakEquivalence (liftedForgetFramed X C) ∧
    IsWeakEquivalence (liftedForgetBoundary X C) ∧
    IsWeakEquivalence (liftedForgetPairs X C) ∧
    IsWeakEquivalence (liftedEvalStructuredPairs X C) := by
  have h := fun Z hZ hd => cobordism_hypothesis_singularities_proved X hX Z hZ hd
  have := StrataSmoothing.kanComplex_smoothFrames X
  have hw := (Bridge.isWeakEquivalence_iff _).1
    (StrataSmoothing.isWeakEquivalence_forgetSmoothing X)
  refine ⟨⟨?_, ?_⟩, ?_, hw, isWeakEquivalence_liftedForgetFramed X C hw,
    isWeakEquivalence_liftedForgetBoundary X C hw,
    isWeakEquivalence_liftedForgetPairs X hw (hasKanLevels_of_complete hC), ?_⟩
  · exact isWeakEquivalence_precomp_liftCell _ hC fun Z hZ hd => (h Z hZ (hd hD)).1.1
  · exact isWeakEquivalence_precomp_liftCell _ hC fun Z hZ hd => (h Z hZ (hd hD)).1.2
  · refine isEssentiallyConstant_of_subDiagrams (isSmallDiagram_liftGamma _)
      (hasKanLevels_of_complete hC) fun T hT => ?_
    obtain ⟨Y, Z, e, hle, hKY, hZ, hd⟩ := exists_small_piece hC T hT
    exact ⟨Y, hle, hKY, isEssentiallyConstant_of_iso e.hom
      (isEssentiallyConstant_liftGamma (h Z hZ (hd hD)).2.1)⟩
  · exact isWeakEquivalence_liftedEvalStructuredPairs_of_small X
      (Structured.smulApp_smoothFrames_injective X) hC
      fun Z hZ hd => (h Z hZ (hd hD)).2.2.2.2.2.2

end StandardForms.AnySize
