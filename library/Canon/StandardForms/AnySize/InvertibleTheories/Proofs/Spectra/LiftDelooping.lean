import Canon.CobordismProgram.DeloopingSpectrum
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Spectra.LiftSpectrum

/-!
# The spectrum of a lifted Γ-space

The spectrum of simplicial sets of a Γ-space commutes with the lift to a larger universe.

## Main definitions

* `StandardForms.AnySize.liftGammaSpace`: the lift of Γ-spaces, as a functor.
* `StandardForms.AnySize.deloopingLiftIso`: it commutes with the spectrum of simplicial sets.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLurie.AnyUniverse CobordismProgram

noncomputable section

namespace StandardForms.AnySize

/-- The lift of Γ-spaces to a larger universe. -/
abbrev liftGammaSpace : (SegalGamma ⥤ SSet.{0}) ⥤ SegalGamma ⥤ SSet.{w} :=
  (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}

variable (A : SegalGamma ⥤ SSet.{0})

/-- The simplices of the reduction of a lifted Γ-space are the lifted ones. -/
def reducedLiftEquiv (p : SegalGamma × SimplexCategoryᵒᵖ) :
    ULift.{w} ((reducedSimplices A).obj p) ≃
      (reducedSimplices (liftGammaSpace.{w}.obj A)).obj p where
  toFun x := Quot.map (Option.map ULift.up)
    (fun _ _ ⟨h, y, h'⟩ => ⟨congrArg _ h, ULift.up y, congrArg _ h'⟩) x.down
  invFun x := ULift.up (Quot.map (Option.map ULift.down)
    (fun _ _ ⟨h, y, h'⟩ => ⟨congrArg _ h, y.down, congrArg _ h'⟩) x)
  left_inv := by rintro ⟨⟨_ | a⟩⟩ <;> rfl
  right_inv := by rintro ⟨_ | a⟩ <;> rfl

/-- The spectrum of simplicial sets of a lifted Γ-space is the lift of the spectrum. -/
def deloopingLift : liftSSetSpectrum.{w}.obj (deloopingSpectrumSSet A) ≅
    deloopingSpectrumSSet (liftGammaSpace.{w}.obj A) where
  hom := SSet.Spectrum.Hom.mk (fun n =>
    { app := fun k => ↾reducedLiftEquiv A ((sphereIndex n).obj k, k)
      naturality := fun _ _ _ => by ext ⟨⟨_ | a⟩⟩ <;> rfl })
    (fun _ => rfl) fun _ => by ext k ⟨⟨⟨_ | a⟩⟩, e⟩ <;> rfl
  inv := SSet.Spectrum.Hom.mk (fun n =>
    { app := fun k => ↾(reducedLiftEquiv A ((sphereIndex n).obj k, k)).symm
      naturality := fun _ _ _ => by ext ⟨_ | a⟩ <;> rfl })
    (fun _ => rfl) fun _ => by ext k ⟨⟨_ | a⟩, e⟩ <;> rfl
  hom_inv_id := SSet.Spectrum.Hom.ext (funext fun n => by
    ext k x
    exact (reducedLiftEquiv A ((sphereIndex n).obj k, k)).symm_apply_apply x)
  inv_hom_id := SSet.Spectrum.Hom.ext (funext fun n => by
    ext k x
    exact (reducedLiftEquiv A ((sphereIndex n).obj k, k)).apply_symm_apply x)

/-- **The spectrum of simplicial sets of a Γ-space commutes with the lift.** -/
def deloopingLiftIso : deloopingSpectrumSSetFunctor ⋙ liftSSetSpectrum.{w} ≅
    liftGammaSpace.{w} ⋙ deloopingSpectrumSSetFunctor :=
  NatIso.ofComponents deloopingLift fun _ => SSet.Spectrum.Hom.ext (funext fun _ => by
    ext k ⟨⟨_ | a⟩⟩ <;> rfl)

end StandardForms.AnySize
