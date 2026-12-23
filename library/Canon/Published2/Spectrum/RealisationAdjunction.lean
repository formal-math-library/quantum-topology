import Canon.Lemmas.Links2.Spectrum.RealisationAdjunction

/-!
# Realisation and singular complex of spectra

Geometric realisation, from spectra of simplicial sets to spectra of spaces, is left adjoint to the
singular complex. Unit and counit are those of simplicial sets and spaces in every level.

## Main definitions

* `Published2.RealisationAdjunction.unit`: the maps `E → S|E|`.
* `Published2.RealisationAdjunction.counit`: the maps `|S(X)| → X`.
-/

universe u

open CategoryTheory MonoidalCategory CobordismProgram

namespace Published2.RealisationAdjunction

/-- The unit `E → S|E|` of the adjunction between realisation and singular complex of spectra, in
every level the unit `X → S|X|` for simplicial sets.

See more: mmss-diagram-spectra p.54
See more: mmss-diagram-spectra p.55 -/
noncomputable def unit : 𝟭 SSet.Spectrum.{u} ⟶ spectrumRealisation ⋙ singularSpectrum where
  app E :=
    { app n := sSetTopAdj.unit.app (E.X n)
      base n := by
        ext k p
        refine (TopCat.toSSetObjEquiv _ k).injective (ContinuousMap.ext fun z => ?_)
        exact (SSet.toTop_map_toTopSimplexMap (E.base n) p z).symm.trans
          (toTop_map_toUnit_base E n (SSet.toTopSimplexMap (X := 𝟙_ _) p z))
      σ n := by
        ext k p
        refine (TopCat.toSSetObjEquiv _ k).injective (ContinuousMap.ext fun z => ?_)
        exact (structMap_spectrumRealisation E n p.1 p.2 z).symm }
  naturality _ _ f := SSet.Spectrum.Hom.ext (funext fun n => sSetTopAdj.unit.naturality (f.app n))

/-- The counit `|S(X)| → X` of the adjunction between realisation and singular complex of spectra,
in every level the counit `|S(T)| → T` for spaces, the evaluation of singular simplices.

See more: mmss-diagram-spectra p.54
See more: mmss-diagram-spectra p.55 -/
noncomputable def counit : singularSpectrum ⋙ spectrumRealisation ⟶ 𝟭 SequentialSpectrum.{u} where
  app X :=
    { app n := (sSetTopAdj.counit.app (TopCat.of (X.space n))).hom
      app_base n := counit_toTopSimplexMap _ _
      app_structMap n t q := by
        obtain ⟨k, x, e, z, rfl, rfl⟩ := exists_eq_toTopSimplexMap q t
        refine (congrArg _ (structMap_spectrumRealisation _ n x e z)).trans ?_
        refine (counit_toTopSimplexMap _ z).trans ?_
        exact congrArg (fun y => X.structMap n (intervalWeight e z, y))
          (counit_toTopSimplexMap x z).symm }
  naturality X Y f := SequentialSpectrum.hom_ext fun n q =>
    ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality (TopCat.ofHom (f.app n))) q

end Published2.RealisationAdjunction
