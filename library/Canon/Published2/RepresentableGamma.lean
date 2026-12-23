/-
The representable Γ-spaces and their spectra.
-/
import Canon.CobordismProgram.DeloopingSpectrum
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Restriction

/-!
# Representable Γ-spaces

For a finite pointed set `⟨r⟩` the pointed maps out of `⟨r⟩` form a Γ-space `Γ^r`, whose value at
`⟨m⟩` is the `r`-fold power of `⟨m⟩`.  The spectrum that it gives is the `r`-fold power of the
sphere spectrum.

## Main definitions

All names are in the namespace `Published2.RepresentableGamma`.

* `gammaSpace`: the Γ-space `Γ^r`, contravariantly in `⟨r⟩`.
* `spectrum`: the spectrum of `Γ^r`, contravariantly in `⟨r⟩`.
* `mapping`: the Γ-space of the maps from the spectra of the `Γ^r` to an Ω-spectrum.
-/

universe u

open CategoryTheory HigherCat Opposite

namespace Published2.RepresentableGamma

/-- The **representable Γ-space** `Γ^r`, as a functor of the finite pointed set `⟨r⟩`.  Its value at
`⟨m⟩` is the discrete simplicial set of the pointed maps from `⟨r⟩` to `⟨m⟩`, which are the
`r`-tuples of elements of `⟨m⟩`.  A pointed map `⟨r⟩ → ⟨s⟩` gives a map `Γ^s → Γ^r` by composition.

See more: schwede-symmetric-spectra p.153 -/
def gammaSpace : SegalGammaᵒᵖ ⥤ SegalGamma ⥤ SSet.{u} :=
  coyoneda ⋙ (Functor.whiskeringRight _ _ _).obj
    (uliftFunctor.{u} ⋙ SimplicialObject.const (Type u))

/-- The **spectrum of the representable Γ-space** `Γ^r`, as a functor of the finite pointed set
`⟨r⟩`: Segal's spectrum of a Γ-space, applied to `Γ^r`.

See more: schwede-symmetric-spectra p.153
Convention: the sequential spectrum of simplicial sets is taken, without the actions of the symmetric groups. -/
def spectrum : SegalGammaᵒᵖ ⥤ SSet.Spectrum.{u} :=
  gammaSpace ⋙ CobordismProgram.deloopingSpectrumSSetFunctor

/-- The **Γ-space of an Ω-spectrum** `K`, as a functor of `K`.  Its value at `⟨r⟩` is the space of
maps of spectra from the spectrum of `Γ^r` to `K`; a pointed map `⟨r⟩ → ⟨s⟩` acts by composition
with the map from the spectrum of `Γ^s` to that of `Γ^r`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.41 ; Bergsaker, Homotopy theory of
presheaves of Γ-spaces, arXiv:0805.1529, Section 4, before Lemma 4.4 (after Bousfield and
Friedlander, 1978)
Convention: the space of maps of spectra is `CobordismProgram.spectrumMappingSpace`, that of the first source, whose points are the homotopy coherent maps; Bousfield and Friedlander take the maps that commute strictly with the structure maps. -/
noncomputable def mapping : SSet.Spectrum.OmegaSpectrum.{u} ⥤ SegalGamma ⥤ SSet.{u} :=
  Functor.flip
    { obj := fun r => CobordismProgram.spectrumMappingSpaceFunctor (spectrum.obj (op r))
      map := fun f => Functor.whiskerLeft _
        (CobordismProgram.coherentMapsSpace.restrictionNat (spectrum.map f.op))
      map_id := fun r => by
        ext K : 2
        change CobordismProgram.coherentMapsSpace.restriction (spectrum.map (𝟙 (op r))) _ = 𝟙 _
        rw [spectrum.map_id]
        exact CobordismProgram.coherentMapsSpace.restriction_id _ _
      map_comp := fun f g => by
        ext K : 2
        change CobordismProgram.coherentMapsSpace.restriction (spectrum.map (g.op ≫ f.op)) _ =
          CobordismProgram.coherentMapsSpace.restriction (spectrum.map f.op) _ ≫
            CobordismProgram.coherentMapsSpace.restriction (spectrum.map g.op) _
        rw [spectrum.map_comp]
        exact CobordismProgram.coherentMapsSpace.restriction_comp _ _ _ }

end Published2.RepresentableGamma
