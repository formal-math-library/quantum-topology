import Canon.StandardForms.AnySize.TangleTower.Proofs.Reduction
import Canon.StandardForms.AnySize.TangleTower.Proofs.SmallTargets
import Canon.StandardForms.AnySize.TangleTower.Statements
import Canon.Tangle.Higher.Tower.Proofs

/-!
# The tangle hypothesis implies the cobordism hypothesis, for targets of any size: proof

The theorem for small targets is carried to all targets: a target is the union of its small pieces,
and the constructions of the theorem see only small pieces.

## Main results

* `StandardForms.AnySize.towerLimit_and_tangle_implies_cobordism_proved`: the theorem.
-/

universe w

open CategoryTheory HigherBord HigherCat HigherTangle CobordismLurie CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The tangle hypothesis implies the cobordism hypothesis, for targets of any size.**

Route: follows Lurie's observation after Example 4.4.5 through the theorem for small targets,
`HigherTangle.symmMonoidalFun_equiv_towerLimit_and_tangle_implies_cobordism_proved`, whose route
names the lemmas for Remark 4.4.3, for the compatible family of `E_m`-monoidal structures and for
the deduction.  Departures: Lurie does not speak of sizes, and two steps carry the theorem to
targets in the universe `w`.  Field theories and the limit of the tower depend on small pieces of
the target (`StandardForms.AnySize.hasSmallSupport_theoriesAt`,
`StandardForms.AnySize.hasSmallSupport_limitAt`), so that the map between them is an equivalence by
`StandardForms.AnySize.HasSmallSupport.isWeakEquivalence_app` and
`StandardForms.AnySize.isWeakEquivalence_liftedToTowerLimit_liftGamma`.  The tangle hypothesis for
targets in the universe `w` gives that for small targets by
`StandardForms.AnySize.isEssentiallyConstant_of_lifted` and
`StandardForms.AnySize.isWeakEquivalence_evalPoint_of_lifted`, hence the cobordism hypothesis for
small targets, hence for all by `CobordismLurie.AnyUniverse.exists_small_piece`,
`CobordismLurie.AnyUniverse.isEssentiallyConstant_of_subDiagrams` and
`CobordismLurie.AnyUniverse.isWeakEquivalence_evalObj_of_subDiagrams`. -/
theorem towerLimit_and_tangle_implies_cobordism_proved (k : ℕ) :
    (∀ K, IsWeakEquivalence ((Tang.colimitToBord k).app K)) ∧
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} k, IsSymmetricMonoidalComplete C →
      ∀ K, IsWeakEquivalence ((liftedToTowerLimit k C).app K)) ∧
    ((∀ (m : ℕ) (X : NUpleSimplicialSpace.{w} (m + k)), 0 < m → IsKMonoidal m 0 X →
        AdmitsAdjoints m X → HasAdjoints X → ∀ x : X.Obj,
          IsEssentiallyConstant (liftedMonoidalFun m k (pointedDiagram X x)) ∧
            IsWeakEquivalence (liftedMonoidalFun.evalPoint m k (pointedDiagram X x))) →
      ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} k, IsSymmetricMonoidalComplete C → HasDuals C →
        IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma k k)) C) ∧
          IsWeakEquivalence (liftedEvalPoint k C)) := by
  obtain ⟨h₁, h₂, h₃⟩ := symmMonoidalFun_equiv_towerLimit_and_tangle_implies_cobordism_proved k
  refine ⟨h₁, fun C hC K => ?_, fun H C hC hd => ?_⟩
  · refine (hasSmallSupport_theoriesAt K).isWeakEquivalence_app (hasSmallSupport_limitAt K)
      (toLimitAt K) hC fun Z hZ _ => ?_
    have hK := hasKanLevels_liftGamma.{w} (hasKanLevels_of_complete hZ)
    exact ⟨KeepsKan.coherentFrom _ _ hK, keepsKan_limitAt K _ hK,
      isWeakEquivalence_liftedToTowerLimit_liftGamma (h₂ Z hZ K)⟩
  · have h := h₃ fun m X hm hX hA hA' x =>
      have hx := H m (X ⋙ SSet.uliftFunctor.{w, 0}) hm (isKMonoidal_uliftFunctor hX)
        (admitsAdjoints_uliftFunctor hA)
        (fun j hj hjn => admitsAdjoints_uliftFunctor (hA' j hj hjn)) (ULift.up x)
      ⟨isEssentiallyConstant_of_lifted hx.1, isWeakEquivalence_evalPoint_of_lifted hx.2⟩
    refine ⟨isEssentiallyConstant_of_subDiagrams (isSmallDiagram_liftGamma _)
      (hasKanLevels_of_complete hC) fun T hT => ?_, isWeakEquivalence_evalObj_of_subDiagrams
      (isSmallDiagram_liftGamma _) (hasKanLevels_of_complete hC) _ fun T hT => ?_⟩
    · obtain ⟨Y, Z, e, hle, hKY, hZ, hdZ⟩ := exists_small_piece hC T hT
      exact ⟨Y, hle, hKY, isEssentiallyConstant_of_iso e.hom
        (isEssentiallyConstant_liftGamma (h Z hZ (hdZ hd)).1)⟩
    · obtain ⟨Y, Z, e, hle, hKY, hZ, hdZ⟩ := exists_small_piece hC T hT
      exact ⟨Y, hle, hKY, isWeakEquivalence_evalObj_of_iso e.hom _
        (isWeakEquivalence_liftedEvalPoint_liftGamma (h Z hZ (hdZ hd)).2)⟩

end StandardForms.AnySize
