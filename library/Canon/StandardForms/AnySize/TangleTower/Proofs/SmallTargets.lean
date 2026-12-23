import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Adjoints
import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.StandardForms.AnySize.TangleTowerLift

/-!
# Small targets and their lifts

The lift of a small delooping to a larger universe is a delooping, so the tangle hypothesis for
targets in the larger universe gives the tangle hypothesis for small targets.  Conversely the map
from field theories to the limit of the tower is a weak equivalence at a lifted target when the
small one is.

## Main results

* `StandardForms.AnySize.isKMonoidal_uliftFunctor`: lifts of deloopings are deloopings.
* `StandardForms.AnySize.isEssentiallyConstant_of_lifted`,
  `StandardForms.AnySize.isWeakEquivalence_evalPoint_of_lifted`: the tangle hypothesis at a small
  target from the one at its lift.
* `StandardForms.AnySize.isWeakEquivalence_liftedToTowerLimit_liftGamma`: the limit of the tower at
  a lifted target.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord HigherTangle
open CartesianMonoidalCategory (toUnit toUnit_unique)
open CobordismLurie CobordismLurie.AnyUniverse CobordismGeneral.Localisation

noncomputable section

namespace StandardForms.AnySize

section Lift

variable {N : ℕ} {Z : NUpleSimplicialSpace.{0} N}

/-- The lift to a larger universe keeps discreteness in a direction. -/
theorem satisfiesSC_uliftFunctor {i : Fin N} (h : SatisfiesSC Z i) :
    SatisfiesSC (Z ⋙ SSet.uliftFunctor.{w, 0}) i := fun l => by
  obtain ⟨S, α, hα⟩ := h l
  exact ⟨ULift.{w} S, Functor.whiskerRight α SSet.uliftFunctor.{w, 0},
    fun x => isWeakEquivalence_uliftFunctor_map (hα x)⟩

/-- The lift to a larger universe keeps weakly contractible spaces. -/
theorem isWeakEquivalence_toUnit_uliftFunctor {A : SSet.{0}} (h : IsWeakEquivalence (toUnit A)) :
    IsWeakEquivalence (toUnit (SSet.uliftFunctor.{w, 0}.obj A)) := by
  have : IsIso (toUnit (SSet.uliftFunctor.{w, 0}.obj (𝟙_ SSet.{0}))) :=
    ⟨{ app := fun _ => TypeCat.ofHom fun _ => ULift.up PUnit.unit }, rfl, rfl⟩
  rw [← toUnit_unique (SSet.uliftFunctor.{w, 0}.map (toUnit A) ≫ toUnit _) (toUnit _)]
  exact (isWeakEquivalence_uliftFunctor_map h).comp (isWeakEquivalence_of_isIso _)

/-- The lift to a larger universe keeps deloopings of `E_m`-monoidal categories. -/
theorem isKMonoidal_uliftFunctor {m l : ℕ} (h : IsKMonoidal m l Z) :
    IsKMonoidal m l (Z ⋙ SSet.uliftFunctor.{w, 0}) :=
  ⟨⟨isNFoldSegal_uliftFunctor h.1.1, fun S => have := h.1.2.1 S; kanComplex_ulift.{w} _,
    fun i hi => satisfiesCSS_uliftFunctor (h.1.2.2.1 i hi),
    fun i hi => satisfiesSC_uliftFunctor (h.1.2.2.2 i hi)⟩,
    fun j hj i hi S => isWeakEquivalence_toUnit_uliftFunctor (h.2 j hj i hi S)⟩

end Lift

section Tangles

variable {m k : ℕ}

/-- Isomorphic targets have isomorphic categories of monoidal functors out of lifted tangles. -/
def liftedMonoidalFunCongr {G G' : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}
    (β : G ≅ G') : liftedMonoidalFun m k G ≅ liftedMonoidalFun m k G' :=
  NatIso.ofComponents
    (fun _ =>
      { hom := coherentNat.postcomp _ β.hom
        inv := coherentNat.postcomp _ β.inv
        hom_inv_id := (coherentNat.postcomp_comp _ β.hom β.inv).symm.trans
          ((congrArg (coherentNat.postcomp _) β.hom_inv_id).trans (coherentNat.postcomp_id _ G))
        inv_hom_id := (coherentNat.postcomp_comp _ β.inv β.hom).symm.trans
          ((congrArg (coherentNat.postcomp _) β.inv_hom_id).trans (coherentNat.postcomp_id _ G')) })
    fun _ => coherentNat.precomp_postcomp _ β.hom

variable {X : NUpleSimplicialSpace.{0} (m + k)} {x : X.Obj}

/-- Monoidal functors out of the tangles to a small delooping form an `∞`-groupoid when those out
of the lifted tangles to its lift do. -/
theorem isEssentiallyConstant_of_lifted (h : IsEssentiallyConstant (liftedMonoidalFun m k
    (pointedDiagram (X ⋙ SSet.uliftFunctor.{w, 0}) (ULift.up x)))) :
    IsEssentiallyConstant (Tang.monoidalFun m k (HigherTangle.pointedDiagram X x)) := fun l =>
  isWeakEquivalence_of_uliftFunctor_map.{w} (IsEssentiallyConstant.of_iso
    ((monoidalFunLift m _ ≪≫ liftedMonoidalFunCongr (pointedDiagramLift m X x)).symm) h l)

/-- Evaluation of monoidal functors at the point is natural in the target. -/
theorem liftedMonoidalFunCongr_evalPoint
    {G G' : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{w}} (β : G ≅ G') :
    (liftedMonoidalFunCongr β).hom.app (op (zeroIndex k)) ≫ liftedMonoidalFun.evalPoint m k G' =
      liftedMonoidalFun.evalPoint m k G ≫ β.hom.app ((1 : Fin 2), op (cellIndex (m + k) m)) :=
  coherentNat.postcomp_evalAt β.hom _ _

/-- Evaluation at the point is a weak equivalence for a small delooping when it is one for its
lift. -/
theorem isWeakEquivalence_evalPoint_of_lifted (h : IsWeakEquivalence (liftedMonoidalFun.evalPoint
    m k (pointedDiagram (X ⋙ SSet.uliftFunctor.{w, 0}) (ULift.up x)))) :
    IsWeakEquivalence (Tang.monoidalFun.evalPoint m k (HigherTangle.pointedDiagram X x)) := by
  refine isWeakEquivalence_of_uliftFunctor_map.{w} ?_
  rw [← monoidalFunLift_evalPoint]
  exact (isWeakEquivalence_of_isIso ((monoidalFunLift m _).hom.app _)).comp
    (IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_of_isIso ((pointedDiagramLift.{w} m X x).hom.app _))
      ((congrArg IsWeakEquivalence (liftedMonoidalFunCongr_evalPoint _)).mp
        ((isWeakEquivalence_of_isIso ((liftedMonoidalFunCongr _).hom.app _)).comp h)))

/-- The map from field theories to the limit of the tower is a weak equivalence at a lifted target
when the small one is. -/
theorem isWeakEquivalence_liftedToTowerLimit_liftGamma {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k}
    {K : (Fin k → SimplexCategory)ᵒᵖ} (h : IsWeakEquivalence ((Tang.toTowerLimit k C).app K)) :
    IsWeakEquivalence ((liftedToTowerLimit k (liftGamma.{w} C)).app K) := by
  have := isIso_holimLift (towerLift.{w} C) K
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso ((functorsLift.{w} C (PBordFrGamma k k)).hom.app K)) ?_
  exact (congrArg IsWeakEquivalence (congr_app (functorsLift_toTowerLimit.{w} C) K)).mp
    ((isWeakEquivalence_uliftFunctor_map h).comp
      (isWeakEquivalence_of_isIso ((holimLift (towerLift.{w} C)).app K)))

end Tangles

end StandardForms.AnySize
