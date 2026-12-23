import Canon.Lemmas.CobordismProgram.SpectrumMaps.OmegaTarget
import Canon.Published2.SpectrumClasses.Cohomology

/-!
# Tests of the cohomology represented by a spectrum

* The class of a map of spectra goes to the class of the composite.
* Level equivalences induce bijections.  The strict maps of spectra fail this.
* The functor is represented by `F` in the homotopy category of spectra.
* It does not see the low levels of a spectrum.
-/

namespace Published2.SpectrumClasses.CohomologyTests

universe u

open CategoryTheory CobordismProgram Opposite

/-- The class of a map of spectra goes to the class of the composite. -/
theorem cohomology_map_mk {E E' : SSet.Spectrum.{0}} (F : SSet.Spectrum.OmegaSpectrum.{0})
    (g : E ⟶ E') (f : E' ⟶ F.obj) :
    (cohomology F).map g.op (SSet.π₀.mk (coherentMapsSpace.ofHom f)) =
      SSet.π₀.mk (coherentMapsSpace.ofHom (g ≫ f)) :=
  congrArg SSet.π₀.mk (coherentMapsSpace.source_ofHom g f)

/-- **Level equivalences induce isomorphisms of cohomology.** -/
theorem bijective_cohomology_map {E E' : SSet.Spectrum.{0}} (F : SSet.Spectrum.OmegaSpectrum.{0})
    (g : E ⟶ E') (hg : ∀ n, HigherCat.IsWeakEquivalence (g.app n)) :
    Function.Bijective ((cohomology F).map g.op) :=
  coherentMapsSpace.bijective_mapπ₀_restriction g hg fun n => (F.property n).1

/-- A map that is an isomorphism from some level on induces an isomorphism of cohomology. -/
theorem bijective_cohomology_map_of_isIso {E E' : SSet.Spectrum.{0}}
    (F : SSet.Spectrum.OmegaSpectrum.{0}) (g : E ⟶ E') (N : ℕ) (hg : ∀ n, N ≤ n → IsIso (g.app n)) :
    Function.Bijective ((cohomology F).map g.op) :=
  (coherentMapsSpace.isWeakEquivalence_restriction_of_isIso_above F.property g N hg).bijective_mapπ₀

/-- **The functor is represented by `F`** in the homotopy category of spectra. -/
theorem exists_equiv_homotopyClasses (F : SSet.Spectrum.OmegaSpectrum.{0}) :
    ∃ e : ∀ E : SSet.Spectrum.{0}, (cohomology F).obj (op E) ≃
        SequentialSpectrum.HomotopyClasses (spectrumRealisation.obj E)
          (spectrumRealisation.obj F.obj),
      ∀ {E E' : SSet.Spectrum.{0}} (g : E ⟶ E') (c : (cohomology F).obj (op E')),
        e E ((cohomology F).map g.op c) =
          SequentialSpectrum.toHomotopyCategory.map (spectrumRealisation.map g) ≫ e E' c :=
  ⟨fun E => coherentMapsSpace.omegaClassesEquiv E F.property,
    fun g c => coherentMapsSpace.omegaHomotopyMap_restriction g c⟩

end Published2.SpectrumClasses.CohomologyTests
