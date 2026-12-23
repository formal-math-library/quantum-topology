import Canon.StandardForms.AnySize.Algebras.Proofs.ChainAdjunction
import Canon.StandardForms.AnySize.Algebras.Proofs.Zigzag

/-!
# Adjoint pairs from glued pairings

A zigzag in a chain of four bimodules is an adjunction in elements. So two copies of a chain of
two bimodules with a pairing, glued at the identified vertex, present the second bimodule as a
left adjoint of the first in the levelwise classification diagram of chains.

## Main results

* `StandardForms.AnySize.Algebras.Chain.Zigzag.adjunction`: the adjunction of a zigzag.
* `StandardForms.AnySize.Algebras.Chain.PairingData.isAdjointPair`: the adjoint pair of a glued
  pairing.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k]

namespace Chain

variable {ω : Chain k 4}

/-- A zigzag is an adjunction in elements, with the sum of the pairs as the unit. -/
def Zigzag.adjunction (Z : Zigzag ω) : Adjunction ω where
  T := Z.shift
  unit := Z.element
  unit_comm := Z.element_comm
  counit := Z.counit
  counit_left := Z.counit_left
  counit_right := Z.counit_right
  right_triangle f hf x := by
    rw [Zigzag.element, map_sum, map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (Z.sum_right x)
    rw [← ω.assoc]
    exact hf _ _
  left_triangle f hf x := by
    rw [Zigzag.element, map_sum]
    refine (congrArg f (LinearMap.sum_apply _ _ _)).trans ((map_sum f _ _).trans ?_)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (Z.sum_left x)
    refine (congrArg f ((ω.assoc _ _ _ _ _ _).trans (congrArg (ω.comp _ _ (Z.x i)) ?_))).trans
      (hf _ _)
    refine Eq.trans ?_
      (Z.shift.hom.map_comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
        _ _).symm
    exact congrArg (fun w => ω.comp _ _ w _) (shiftFirst_unshiftFirst Z.shift (Z.y i)).symm

variable {t : Chain k 2} {φ : t.car 2 2 le_rfl ≃ₗ[k] t.car 0 0 le_rfl}

/-- In two glued copies of a pairing, the second bimodule is left adjoint to the first. -/
theorem PairingData.isAdjointPair (P : PairingData t φ) (e₁ : firstSteps ω ≅ t)
    (e₂ : lastSteps ω ≅ t)
    (hj : ∀ a : ω.car 2 2 le_rfl,
      glueMap e₂ (le_refl (0 : Fin 3)) a = φ (glueMap e₁ (le_refl (2 : Fin 3)) a))
    {l r : (chainFunctor k).obj (op ⦋1⦌)}
    (el : l ≅ (chainPull (chainFunctor k) (SimplexCategory.δ (0 : Fin 3))).obj t)
    (er : r ≅ (chainPull (chainFunctor k) (SimplexCategory.δ (2 : Fin 3))).obj t) :
    AdmitsAdjoints.IsAdjointPair (levelNerves (chainFunctor k)) (isoNervePoint l)
      (isoNervePoint r) :=
  (P.zigzag e₁ e₂ hj).adjunction.isAdjointPair
    (el ≪≫ (chainPull (chainFunctor k) (SimplexCategory.δ (0 : Fin 3))).mapIso e₁.symm ≪≫
      eqToIso (face_eq_edge (chainFunctor k) ω 0 0 1 2 1 2 (by decide)))
    (er ≪≫ (chainPull (chainFunctor k) (SimplexCategory.δ (2 : Fin 3))).mapIso e₂.symm ≪≫
      eqToIso (face_eq_edge (chainFunctor k) ω 2 2 3 4 2 3 (by decide)))

end Chain

end StandardForms.AnySize.Algebras
