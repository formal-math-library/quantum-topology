import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.RealizationLift
import Canon.Lemmas.CobordismProgram.SpectrumRealisation.Adjunction
import Canon.Lemmas.FurtherTheory.StolzTeichner.SuspensionLevels
import Canon.Lemmas.Links2.FreeSpectrum.Suspension
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Spectra.LiftSpectrum
import Canon.StandardForms.AnySize.Spectra
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Realisation and singular complex of lifted spectra

The lift of spectra to a larger universe commutes with the singular complex and with the
realisation of spectra.

## Main definitions

* `StandardForms.AnySize.liftSequential`: the lift of sequential spectra of spaces.
* `StandardForms.AnySize.singularLift`: it commutes with singular complexes.
* `StandardForms.AnySize.realisationLiftIso`: so does the singular complex of the realisation.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLurie.AnyUniverse CobordismLurie.SpaceModel CobordismProgram

noncomputable section

namespace StandardForms.AnySize

/-- The lift of sequential spectra of spaces to a larger universe, level by level. -/
def liftSequential : SequentialSpectrum.{0} ⥤ SequentialSpectrum.{w} where
  obj := liftSpectrum
  map f :=
    { app := fun n => ⟨fun x => ULift.up (f.app n x.down),
        continuous_uliftUp.comp ((f.app n).continuous.comp continuous_uliftDown)⟩
      app_base := fun n => congrArg ULift.up (f.app_base n)
      app_structMap := fun n t x => congrArg ULift.up (f.app_structMap n t x.down) }

/-- The singular complex of a spectrum, lifted, maps to the singular complex of the lift. -/
def singularLift :
    singularSpectrum.{0} ⋙ liftSSetSpectrum.{w} ⟶ liftSequential.{w} ⋙ singularSpectrum where
  app E := SSet.Spectrum.Hom.mk (fun n => singULift (TopCat.of (E.space n)))
    (fun _ => rfl) (fun _ => rfl)
  naturality _ _ _ := rfl

/-- The singular complex of a lifted spectrum is the lifted singular complex. -/
instance : IsIso singularLift.{w} :=
  have : ∀ E, IsIso (singularLift.{w}.app E) := fun E =>
    Published2.FreeSpectrum.isIso_of_isIso_app _ fun n => isIso_singULift (TopCat.of (E.space n))
  NatIso.isIso_of_isIso_app _

/-- The realisation of a lifted spectrum maps to the lift of its realisation. -/
def realisationLift :
    liftSSetSpectrum.{w} ⋙ spectrumRealisation ⟶ spectrumRealisation ⋙ liftSequential.{w} :=
  ((mateEquiv realisationAdjunction realisationAdjunction).symm
    (TwoSquare.mk _ _ _ _ singularLift)).natTrans

/-- The levels of the comparison of realisations are the comparisons of the realisations of the
levels. -/
theorem realisationLift_app (E : SSet.Spectrum.{0}) (n : ℕ)
    (q : |(liftSSetSpectrum.{w}.obj E).X n|) :
    (realisationLift.{w}.app E).app n q = toULiftRealization (E.X n) q := by
  obtain ⟨k, x, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq q
  refine Eq.trans ?_ (toULiftRealization_toTopSimplexMap x z).symm
  have h := unit_mateEquiv_symm realisationAdjunction.{0} realisationAdjunction.{w}
    (TwoSquare.mk _ _ _ _ singularLift) E
  exact (congrArg (fun φ : liftSSetSpectrum.{w}.obj E ⟶ _ =>
    TopCat.toSSetObjEquiv _ _ ((φ.app n).app (op k) x) z) h).symm

/-- The comparison of realisations is an isomorphism. -/
instance : IsIso realisationLift.{w} :=
  have : ∀ E, IsIso (realisationLift.{w}.app E) := fun E =>
    FurtherTheory.isIso_of_isHomeomorph _ fun n => by
      rw [show ⇑((realisationLift.{w}.app E).app n) = toULiftRealization (E.X n) from
        funext (realisationLift_app E n)]
      exact (TopCat.isIso_iff_isHomeomorph _).1 (isIso_toULiftRealization (E.X n))
  NatIso.isIso_of_isIso_app _

/-- The singular complex of the realisation commutes with the lift of spectra. -/
def realisationLiftIso : liftSSetSpectrum.{w} ⋙ spectrumRealisation ⋙ singularSpectrum ≅
    (spectrumRealisation ⋙ singularSpectrum) ⋙ liftSSetSpectrum.{w} :=
  Functor.isoWhiskerRight (asIso realisationLift) singularSpectrum ≪≫
    Functor.isoWhiskerLeft spectrumRealisation (asIso singularLift).symm

end StandardForms.AnySize
