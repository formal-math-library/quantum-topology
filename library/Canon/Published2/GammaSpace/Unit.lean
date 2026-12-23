/-
The unit of the adjunction between Γ-spaces and spectra.
-/
import Canon.Lemmas.Links2.GammaAdjunction.Classify
import Canon.Published2.GammaSpace.OfSpectrum

/-!
# The unit of the adjunction between Γ-spaces and spectra

The spectrum of a Γ-space is left adjoint to the Γ-space of a spectrum.

## Main definitions

* `Published2.GammaSpace.unit`: the map from a Γ-space to the Γ-space of its spectrum.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.GammaSpace

/-- The **unit** of the adjunction between Γ-spaces and spectra: the natural map from a Γ-space `A` to
the Γ-space of its spectrum. A simplex `a` of `A` at `⟨r⟩` goes to the map from the spectrum of `Γ^r`
to the spectrum of `A` that sends a pointed map from `⟨r⟩` to a degree of the sphere `Sⁿ` to the image
of `a` under this map. The map of spectra `ψ` from the spectrum of `A` to `K` and the map of Γ-spaces
`unit.app A ≫ ofSpectrum.map ψ` from `A` to the Γ-space of `K` correspond under the adjunction.

See more: standard notion (Bergsaker, Homotopy theory of presheaves of Γ-spaces, arXiv:0805.1529, Proposition
4.5 (after Bousfield and Friedlander, 1978)) -/
noncomputable def unit :
    𝟭 (SegalGamma ⥤ SSet.{u}) ⟶ CobordismProgram.deloopingSpectrumSSetFunctor ⋙ ofSpectrum where
  app A :=
    { app := fun r =>
        { app := fun k => ↾fun a => GammaAdjunction.classifyMap a
          naturality := fun k k' θ => by
            ext a
            exact GammaAdjunction.classifyMap_face θ a }
      naturality := fun r r' f => by
        ext k a
        exact GammaAdjunction.classifyMap_gamma f a }
  naturality A B g := by
    ext r k a
    exact GammaAdjunction.classifyMap_map g a

end Published2.GammaSpace
