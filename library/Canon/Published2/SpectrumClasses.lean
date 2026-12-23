import Canon.CobordismProgram.SpectrumMappingSpace
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Homotopy classes of maps of spectra

The maps from a spectrum to an Ω-spectrum form a space, and its components are the homotopy classes
of maps.

## Main definitions

* `Published2.SpectrumClasses.Classes E F`: the set `[E, F]` of homotopy classes of maps.
-/

universe u

open CobordismProgram

namespace Published2.SpectrumClasses

/-- The set `[E, F]` of **homotopy classes of maps** from a spectrum `E` of pointed simplicial sets
to an Ω-spectrum `F` of Kan complexes: the set of components of the space of maps from `E` to `F`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.41
Convention: the target is an Ω-spectrum of Kan complexes, to which every spectrum is equivalent; the space of maps is the homotopy limit (6.9). -/
def Classes (E : SSet.Spectrum.{u}) (F : SSet.Spectrum.OmegaSpectrum.{u}) : Type u :=
  SSet.π₀ (spectrumMappingSpace E F)

end Published2.SpectrumClasses
