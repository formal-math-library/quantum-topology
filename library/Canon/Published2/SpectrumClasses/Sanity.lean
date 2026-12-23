import Canon.CobordismProgram.SpectrumMappingSpace.Sanity
import Canon.Published2.SpectrumClasses

/-!
# Tests of the homotopy classes of maps of spectra

* The classes from `E` to `F` are the maps `|E| → |F|` of the homotopy category of spectra; a map
  of spectra goes to its image there, and composition on either side to composition.
* Out of the sphere they are the stable homotopy group `π₀`, out of its desuspensions the negative
  stable groups.  So there are several classes from the sphere to itself.
* Only the high levels of the source matter: a spectrum that is a point from some level on has one
  class of maps to every Ω-spectrum.
* Homotopic maps of spectra have one class.
-/

namespace Published2.SpectrumClasses.Tests

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial CobordismProgram
open CobordismProgram.SpectrumMappingSpaceSanity (stabilised)

/-- **The homotopy classes are the maps of the homotopy category of spectra.**  The class of a map
of spectra is its image, and the bijection is natural in the source and in the target. -/
theorem exists_natural_equiv_homotopyClasses :
    ∃ e : ∀ (E : SSet.Spectrum.{0}) (F : SSet.Spectrum.OmegaSpectrum.{0}),
        Classes E F ≃ SequentialSpectrum.HomotopyClasses (spectrumRealisation.obj E)
          (spectrumRealisation.obj F.obj),
      (∀ {E : SSet.Spectrum.{0}} (F : SSet.Spectrum.OmegaSpectrum.{0}) (f : E ⟶ F.obj),
          e E F (SSet.π₀.mk (coherentMapsSpace.ofHom f)) =
            SequentialSpectrum.toHomotopyCategory.map (spectrumRealisation.map f)) ∧
        (∀ {E E' : SSet.Spectrum.{0}} (F : SSet.Spectrum.OmegaSpectrum.{0}) (h : E ⟶ E')
          (c : Classes E' F),
          e E F (SSet.mapπ₀ (coherentMapsSpace.restriction h F.obj) c) =
            SequentialSpectrum.toHomotopyCategory.map (spectrumRealisation.map h) ≫ e E' F c) ∧
        ∀ {E : SSet.Spectrum.{0}} (F F' : SSet.Spectrum.OmegaSpectrum.{0}) (g : F.obj ⟶ F'.obj)
          (c : Classes E F),
          e E F' (SSet.mapπ₀ (coherentMapsSpace.map E g) c) =
            e E F c ≫ SequentialSpectrum.toHomotopyCategory.map (spectrumRealisation.map g) :=
  ⟨fun E F => coherentMapsSpace.omegaClassesEquiv E F.property,
    fun _ f => coherentMapsSpace.omegaHomotopyMap_ofHom f,
    fun _ h c => coherentMapsSpace.omegaHomotopyMap_restriction h c,
    fun _ _ g c => coherentMapsSpace.omegaHomotopyMap_map g c⟩

/-- The classes from the sphere spectrum that starts in level `n` to the Ω-spectrum of `Y` are the
stable homotopy group `π_(-n) Y`. -/
theorem nonempty_equiv_homotopyGroup (Y : SequentialSpectrum.{0}) (n : ℕ) :
    Nonempty (Classes (FreeSpectrum.obj n) (stabilised Y) ≃ Y.homotopyGroup (-(n : ℤ))) :=
  SpectrumMappingSpaceSanity.nonempty_π₀_spectrumMappingSpace_free Y n

/-- There are several classes from the sphere to itself, and one from a desuspended sphere. -/
theorem classes_sphereSpectrum :
    Nontrivial (Classes (FreeSpectrum.obj 0) (stabilised SequentialSpectrum.sphereSpectrum.{0})) ∧
      ∀ n : ℕ, 0 < n → Subsingleton
        (Classes (FreeSpectrum.obj n) (stabilised SequentialSpectrum.sphereSpectrum.{0})) :=
  SpectrumMappingSpaceSanity.π₀_spectrumMappingSpace_sphereSpectrum

/-- **Only the high levels of the source matter**: from a spectrum that is a point from the level
`N` on there is one class of maps to every Ω-spectrum. -/
theorem nonempty_unique_of_isIso_base (E : SSet.Spectrum.{0}) (F : SSet.Spectrum.OmegaSpectrum.{0})
    (N : ℕ) (h : ∀ n, N ≤ n → IsIso (E.base n)) : Nonempty (Unique (Classes E F)) := by
  have e : Classes E F ≃ Classes coherentMapsSpace.pointSpectrum F :=
    Equiv.ofBijective _ (coherentMapsSpace.isWeakEquivalence_restriction_of_isIso_above F.property
      (coherentMapsSpace.fromPoint E) N h).bijective_mapπ₀
  let c₀ : Classes coherentMapsSpace.pointSpectrum F :=
    SSet.π₀.mk (coherentMapsSpace.pointFamily _ _)
  have hu (c : Classes coherentMapsSpace.pointSpectrum F) : c = c₀ := by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact congrArg _ (coherentMapsSpace.pointFamily_unique _ _)
  exact ⟨@Equiv.unique _ _ ⟨⟨c₀⟩, hu⟩ e⟩

/-- Homotopic maps of spectra have one class. -/
theorem mk_ofHom_eq {E : SSet.Spectrum.{u}} {F : SSet.Spectrum.OmegaSpectrum.{u}}
    (f g : E ⟶ F.obj) (H : ∀ n, E.X n ⊗ Δ[1] ⟶ F.obj.X n)
    (h₀ : ∀ n, SSet.ι₀ ≫ H n = f.app n) (h₁ : ∀ n, SSet.ι₁ ≫ H n = g.app n)
    (hbase : ∀ n, (E.base n ▷ Δ[1]) ≫ H n = toUnit _ ≫ F.obj.base n)
    (hσ : ∀ n, lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ E.σ n) (fst _ _ ≫ snd _ _) ≫ H (n + 1) =
      (H n ▷ Δ[1]) ≫ F.obj.σ n) :
    (SSet.π₀.mk (coherentMapsSpace.ofHom f) : Classes E F) =
      SSet.π₀.mk (coherentMapsSpace.ofHom g) :=
  SpectrumMappingSpaceSanity.π₀_mk_ofHom_eq f g H h₀ h₁ hbase hσ

end Published2.SpectrumClasses.Tests
