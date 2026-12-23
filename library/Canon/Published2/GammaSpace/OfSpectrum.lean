/-
The Γ-space of a spectrum.
-/
import Canon.Lemmas.Links2.FunctionSpectrum.Functor
import Canon.Published2.RepresentableGamma

/-!
# The Γ-space of a spectrum

The maps from the spectra of the representable Γ-spaces `Γ^r` to a spectrum `K` form a Γ-space.

## Main definitions

* `Published2.GammaSpace.ofSpectrum`: the Γ-space of a spectrum, as a functor.
-/

universe u

open CategoryTheory HigherCat Opposite

namespace Published2.GammaSpace

/-- The **Γ-space of a spectrum** `K`, as a functor of `K`.  Its value at `⟨r⟩` is the simplicial set
of the maps from the spectrum of the representable Γ-space `Γ^r` to `K`, whose `k`-simplices are the
maps of spectra to the function spectrum `K^(Δ[k])`; a pointed map `⟨r⟩ → ⟨s⟩` acts by composition
with the map from the spectrum of `Γ^s` to that of `Γ^r`.

See more: standard notion (Bergsaker, Homotopy theory of presheaves of Γ-spaces, arXiv:0805.1529, Section 4,
after Lemma 4.3 (with Lemma 4.3(2)) (after Bousfield and Friedlander, 1978)) -/
noncomputable def ofSpectrum : SSet.Spectrum.{u} ⥤ SegalGamma ⥤ SSet.{u} where
  obj K :=
    { obj := fun r => SSet.stdSimplex.op ⋙ functionSpectrumFunctor.obj K ⋙
        coyoneda.obj (op (RepresentableGamma.spectrum.obj (op r)))
      map := fun f => Functor.whiskerLeft SSet.stdSimplex.op (Functor.whiskerLeft
        (functionSpectrumFunctor.obj K) (coyoneda.map (RepresentableGamma.spectrum.map f.op).op))
      map_id := fun r => by
        ext k h
        exact (congrArg (· ≫ h) (RepresentableGamma.spectrum.map_id (op r))).trans
          (Category.id_comp h)
      map_comp := fun f g => by
        ext k h
        exact (congrArg (· ≫ h) (RepresentableGamma.spectrum.map_comp g.op f.op)).trans
          (Category.assoc _ _ h) }
  map g :=
    { app := fun r => Functor.whiskerLeft SSet.stdSimplex.op (Functor.whiskerRight
        (functionSpectrumFunctor.map g) _)
      naturality := fun r s f => by
        ext k h
        exact Category.assoc _ _ _ }
  map_id K := by
    ext r k h
    exact (congrArg (fun t => h ≫ NatTrans.app t _) (functionSpectrumFunctor.map_id K)).trans
      (Category.comp_id h)
  map_comp f g := by
    ext r k h
    exact (congrArg (fun t => h ≫ NatTrans.app t _) (functionSpectrumFunctor.map_comp f g)).trans
      (Category.assoc h _ _).symm

end Published2.GammaSpace
