import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.PointedMaps
import Canon.Lemmas.FurtherNotions.Proofs.FreeTangles.CompleteTargets
import Canon.StandardForms.AnySize.TanglePairs.Proofs.FunctorsToGroupoid
import Canon.StandardForms.AnySize.TanglePairs.Statements

/-!
# The tangle hypothesis for all functors, for targets of any size: proof

The functors out of the lifted tangles to an `∞`-groupoid form an `∞`-groupoid, because they do so
for small targets.  For no other target do they, since the constant functors make the target a
retract.  The functors with a given value at the distinguished object are classified by their value
at the point: this is the pointed tangle hypothesis, known in every universe.

## Main results

* `StandardForms.AnySize.all_tangle_functors_proved`: the theorem.
* `StandardForms.AnySize.isEssentiallyConstant_of_all_tangle_functors`: the condition in its first
  part is needed.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherBord HigherCat HigherTangle
open FurtherTheorems.TangleHypothesis
open CobordismGeneral.Localisation (isWeakEquivalence_uliftFunctor_map)

namespace StandardForms.AnySize

/-- The levels of the lifted families of intervals are weakly contractible. -/
theorem isWeakEquivalence_toUnit_liftedIntervals (n : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((IntN n ⋙ SSet.uliftFunctor.{w, 0}).obj K)) := by
  have : IsIso (toUnit (SSet.uliftFunctor.{w, 0}.obj (𝟙_ SSet.{0}))) :=
    ⟨{ app := fun _ => TypeCat.ofHom fun _ => ULift.up PUnit.unit }, rfl, rfl⟩
  exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_uliftFunctor_map
    (IntN.isWeakEquivalence_toUnit n K))).2 (isWeakEquivalence_of_isIso _)

/-- **The tangle hypothesis for all functors out of the delooped tangles, for targets of any
size.**

Route: Lurie deduces Theorem 4.4.7 from the cobordism hypothesis with singularities (Theorem 4.3.11)
in higher categories of correspondences.  Departures: neither is used, and the size of the target,
of which the source says nothing, is arbitrary.  The first part uses nothing of tangles: the
functors from any diagram to an `∞`-groupoid form one, as is decided on small targets
(`isEssentiallyConstant_coherentHom_uliftFunctor`).  The second part is read on the functors with a
given value at the distinguished object
(`FurtherTheorems.TangleHypothesis.isWeakEquivalence_lift_of_pointedMapSpace`).  For these it is
`FurtherNotions.FreeTangles.isWeakEquivalence_map_point`, which small pieces of the target reduce to
`TangleGeneral.Higher.evOriginEquivalence`; the route of
`HigherTangle.isWeakEquivalence_evOrigin_proved` says what becomes there of the results that Lurie's
proof cites. -/
theorem all_tangle_functors_proved (m k : ℕ)
    (C : NUpleSimplicialSpace.{w} (m + k)) (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C) :
    (IsEssentiallyConstant C →
        IsEssentiallyConstant (functorCategory (Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0}) C)) ∧
      IsWeakEquivalence (liftedEvPair m k C) := by
  refine ⟨isEssentiallyConstant_coherentHom_uliftFunctor hC _, ?_⟩
  exact (isWeakEquivalence_functorCategory_toMap _ C).comp
    (isWeakEquivalence_lift_of_pointedMapSpace (boundaryι_comp_desc_point m k)
      (fun K => hC.2.1 K.unop) (isWeakEquivalence_toUnit_liftedIntervals (m + k))
      (FurtherNotions.FreeTangles.isWeakEquivalence_map_point k m C hC hA) _)

/-- The condition in the first part of `all_tangle_functors` is needed: if the functors out of the
delooped tangles form an `∞`-groupoid, so does the target, because the constant functors make it a
retract. -/
theorem isEssentiallyConstant_of_all_tangle_functors {m k : ℕ}
    {C : NUpleSimplicialSpace.{w} (m + k)} (hC : IsCompleteNFoldSegal C)
    (h : IsEssentiallyConstant (functorCategory (Tang 0 m k ⋙ SSet.uliftFunctor.{w, 0}) C)) :
    IsEssentiallyConstant C :=
  isEssentiallyConstant_of_coherentHom hC (ULift.up
    (((Tang 0 m k).map (Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0)).app _
      (Tang.point 0 m k))) h

end StandardForms.AnySize
