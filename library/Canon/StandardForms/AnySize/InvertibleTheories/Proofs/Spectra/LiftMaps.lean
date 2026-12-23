import Canon.CobordismProgram.InfiniteLoop
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Spectra.LiftDelooping
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Spectra.LiftRealisation
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Spectra.LiftStabilisation
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.TheoriesLift

/-!
# Maps of spectra into the Picard part of a lifted target

The maximal Picard subgroupoid of a lifted target is the lifted one, and every step from a Γ-space
to the space of maps of spectra into it commutes with the lift.  So maps from a lifted spectrum to
the Picard part of a lifted target are the lifted maps of spectra.

## Main definitions

* `StandardForms.AnySize.picardLiftIso`: the Γ-space `pic C` commutes with the lift.
* `StandardForms.AnySize.spectrumMapsLiftIso`: so do the spaces of maps of spectra to it.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram CobordismLurie

noncomputable section

namespace StandardForms.AnySize

/-- **The Γ-space of a lifted target is the lifted Γ-space of the target.** -/
def picardLiftIso (n : ℕ) : picardGammaSpace n ⋙ liftGammaSpace.{w} ≅
    liftTarget.{w} n ⋙ picardGammaSpace n :=
  NatIso.ofComponents (fun C => NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ =>
    Equiv.toIso
      { toFun := fun s => ⟨ULift.up s.down.1,
          (mem_picardLevel_liftGamma_iff (C.property.2 _)).2 s.down.2⟩
        invFun := fun s => ULift.up
          ⟨s.1.down, (mem_picardLevel_liftGamma_iff (C.property.2 _)).1 s.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
      fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
      fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    fun _ => NatTrans.ext (funext fun _ =>
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- Isomorphic sources have isomorphic spaces of coherent maps. -/
def coherentMapsSourceIso {E E' : SSet.Spectrum.{w}} (e : E ≅ E') :
    coherentMapsFunctor E' ≅ coherentMapsFunctor E where
  hom := coherentMapsSpace.restrictionNat e.hom
  inv := coherentMapsSpace.restrictionNat e.inv
  hom_inv_id := NatTrans.ext (funext fun F => (coherentMapsSpace.restriction_comp _ _ F).symm.trans
    ((congrArg (coherentMapsSpace.restriction · F) e.inv_hom_id).trans
      (coherentMapsSpace.restriction_id _ F)))
  inv_hom_id := NatTrans.ext (funext fun F => (coherentMapsSpace.restriction_comp _ _ F).symm.trans
    ((congrArg (coherentMapsSpace.restriction · F) e.hom_inv_id).trans
      (coherentMapsSpace.restriction_id _ F)))

/-- The stabilised singular complex of the spectrum of a lifted Γ-space is the lift of that of the
Γ-space. -/
def stableDeloopingLiftIso : (deloopingSpectrum ⋙ simplicialStabilisation) ⋙ liftSSetSpectrum.{w} ≅
    liftGammaSpace.{w} ⋙ deloopingSpectrum ⋙ simplicialStabilisation :=
  Functor.isoWhiskerLeft (deloopingSpectrum ⋙ singularSpectrum) stabilisationLiftIso ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft deloopingSpectrumSSetFunctor
      realisationLiftIso.symm) SimplicialStabilisation.functor ≪≫
    Functor.isoWhiskerRight deloopingLiftIso
      (spectrumRealisation ⋙ singularSpectrum ⋙ SimplicialStabilisation.functor)

/-- **Maps of spectra into the Picard part of a lifted target**, from a lifted spectrum, are the
lifted maps of spectra. -/
def spectrumMapsLiftIso (n : ℕ) (T : SequentialSpectrum.{0}) :
    (picardGammaSpace n ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (op T)) ⋙
        SSet.uliftFunctor.{w, 0} ≅
      liftTarget.{w} n ⋙ picardGammaSpace n ⋙ deloopingSpectrum ⋙
        spectrumMapsFunctor.obj (op (liftSequential.obj T)) :=
  Functor.isoWhiskerLeft (picardGammaSpace n ⋙ deloopingSpectrum ⋙ simplicialStabilisation)
      (coherentMapsLiftIso (singularSpectrum.obj T)).symm ≪≫
    Functor.isoWhiskerLeft (picardGammaSpace n)
      (Functor.isoWhiskerRight stableDeloopingLiftIso _) ≪≫
    Functor.isoWhiskerRight (picardLiftIso n) (deloopingSpectrum ⋙ simplicialStabilisation ⋙
      coherentMapsFunctor (liftSSetSpectrum.obj (singularSpectrum.obj T))) ≪≫
    Functor.isoWhiskerLeft
      (liftTarget n ⋙ picardGammaSpace n ⋙ deloopingSpectrum ⋙ simplicialStabilisation)
      (coherentMapsSourceIso (asIso (singularLift.app T)).symm)

end StandardForms.AnySize
