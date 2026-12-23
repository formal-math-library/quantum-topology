import Canon.Lemmas.CobordismProgram.SpectrumMaps.Restriction
import Canon.Published2.SpectrumClasses

/-!
# The cohomology represented by a spectrum

For a fixed Ω-spectrum `F` the homotopy classes of maps `[E, F]` depend contravariantly on the
spectrum `E`.

## Main definition

* `Published2.SpectrumClasses.cohomology F`: the functor `[-, F]`.
-/

universe u

open CategoryTheory CobordismProgram

namespace Published2.SpectrumClasses

/-- The **cohomology of spectra represented by the Ω-spectrum `F`**, in degree zero: the
contravariant functor that sends a spectrum `E` to the set `[E, F]` of homotopy classes of maps and
a map `E ⟶ E'` to the composition with it.

See more: hss-symmetric-spectra p.20
See more: freed-hopkins-reflection-positivity-invertible-phases p.41
Convention: sequential spectra, where the first source has symmetric ones; the values are sets, without their group structure. -/
noncomputable def cohomology (F : SSet.Spectrum.OmegaSpectrum.{u}) :
    SSet.Spectrum.{u}ᵒᵖ ⥤ Type u where
  obj E := Classes E.unop F
  map g := SSet.π₀Functor.map (coherentMapsSpace.restriction g.unop F.obj)
  map_id _ := (congrArg SSet.π₀Functor.map (coherentMapsSpace.restriction_id _ _)).trans
    (SSet.π₀Functor.map_id _)
  map_comp _ _ := (congrArg SSet.π₀Functor.map (coherentMapsSpace.restriction_comp _ _ _)).trans
    (SSet.π₀Functor.map_comp _ _)

end Published2.SpectrumClasses
