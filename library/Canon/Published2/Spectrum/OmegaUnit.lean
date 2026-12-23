import Canon.CobordismProgram.SpectrumStabilisation
import Canon.Published2.Spectrum.RealisationAdjunction

/-!
# The map of a spectrum to its Ω-spectrum

A spectrum `E` of pointed simplicial sets has a natural map to the Ω-spectrum of its realisation.
Its levels are weak equivalences when `E` is itself an Ω-spectrum whose levels are Kan complexes.

## Main definitions

* `Published2.OmegaSpectrum.unit`: the natural map `E → L|E|`.
-/

universe u

open CategoryTheory CobordismProgram

namespace Published2.OmegaSpectrum

/-- The **natural map to the Ω-spectrum** `E → L|E|` of a spectrum `E` of pointed simplicial sets.
Its level `n` is the unit `E_n → S|E_n|` of realisation and singular complex, followed by the
inclusion of `S|E_n|` in the colimit over `k` of the loop spaces `Ω^k S|E_(n+k)|`.

See more: standard textbooks -/
noncomputable def unit : 𝟭 SSet.Spectrum.{u} ⟶ spectrumRealisation ⋙ simplicialStabilisation :=
  RealisationAdjunction.unit ≫ Functor.whiskerLeft spectrumRealisation simplicialStabilisationUnit

end Published2.OmegaSpectrum
