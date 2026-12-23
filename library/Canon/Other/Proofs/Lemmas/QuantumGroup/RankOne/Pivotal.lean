import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Ribbon

/-!
# The structures determined by the R-matrix of quantum `sl₂`

A braiding by commutors of the R-matrix has the formula of `rankOneBraided`, and a twist by the
inverse ribbon element then has the pivotal structure of `K`.

## Main results

* `Canon.LusztigSpecialisation.isRankOneBraiding_of_commutor`
* `Canon.LusztigSpecialisation.pivotalCategory_eq_tiltingPivotal`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  [(tiltingModules (typeA 1) ζ).IsMonoidal]
  [B : BraidedCategory (tiltingModules (typeA 1) ζ).FullSubcategory]

/-- Commutors of the R-matrix braid by its formula. -/
theorem isRankOneBraiding_of_commutor (hs : s ^ 2 = ζ)
    (hR : ∀ X Y : (tiltingModules (typeA 1) ζ).FullSubcategory,
      IsRMatrixCommutor (typeA 1) ζ s [0] X.obj Y.obj (β_ X Y).hom.hom.hom.hom.hom) :
    IsRankOneBraiding ζ s := fun X Y μ ν x hx y hy n hn => by
  obtain ⟨R, hR1, e⟩ := hR X Y
  obtain ⟨R', hR2, e'⟩ := isRMatrixCommutor_rankOneBraiding hs X Y
  rw [hR1.unique hR2, ← e'] at e
  exact (LinearMap.congr_fun e _).trans
    (isRankOneBraiding_rankOneBraided hs X Y μ ν x hx y hy n hn)

variable [IsClosedUnderRightDuals (tiltingModules (typeA 1) ζ)]

/-- The pivotal structure of a ribbon structure by the inverse ribbon element is that of `K`. -/
theorem pivotalCategory_eq_tiltingPivotal (hs : s ^ 2 = ζ) (hβ : IsRankOneBraiding ζ s)
    (T : letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
      RibbonCategory (tiltingModules (typeA 1) ζ).FullSubcategory)
    (hθ : letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
      ∀ X, IsInverseRibbonAction (typeA 1) ζ s [0] X.obj (T.twist X).hom.hom.hom.hom.hom) :
    letI := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
    letI := T
    (RibbonCategory.pivotalCategory : PivotalCategory _) = tiltingPivotal ζ := by
  let := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  let := T
  have e : ∀ X, RibbonCategory.pivotalIso X = (tiltingPivotal ζ).pivotalIso X := fun X => by
    have e : (T.twist X).hom = (rankOneTwist ζ X).hom :=
      ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
        ((hθ X).unique (isInverseRibbonAction_rMatrixRibbonOf hs hβ X))))
    refine Iso.ext ?_
    rw [RibbonCategory.pivotalIso, Iso.trans_hom, asIso_hom, e]
    exact @pivotalBalancing_comp_drinfeldMorphism _ _ _ _ _ (tiltingPivotal ζ) X
  generalize tiltingPivotal ζ = P at e
  cases P
  simp only [RibbonCategory.pivotalCategory]
  congr 1
  exact funext e

end Canon.LusztigSpecialisation

end
