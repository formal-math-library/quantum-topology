import Canon.Lemmas.CobordismProgram.SpectrumMaps.SmashParameters
import Canon.Lemmas.Links2.FunctionSpectrum.Families
import Canon.Lemmas.Links2.FunctionSpectrum.Omega
import Canon.Published2.SpectrumClasses

/-!
# The exponential law for homotopy classes of maps of spectra

A map from a spectrum `E` to the function spectrum `F^L` of an Ω-spectrum `F` and a simplicial set
`L` is a family of maps from `E` to `F` parametrised by `L`.  So the homotopy classes of maps from
`E` to `F^L` are the homotopy classes of maps from `L` to the space of maps from `E` to `F`.

## Main definitions

* `Published2.SpectrumClasses.exponentialEquiv E F L`: the bijection.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial CobordismProgram
open HigherCat (HomotopyClass)

namespace Published2.SpectrumClasses

open functionSpectrum (evalFamily bijective_evalFamily)

section

variable {E F : SSet.Spectrum.{u}} {L : SSet.{u}}

/-- The map from `L` to the space of maps from `E` to `F` whose value at a simplex `l` is the given
map from `E` to `F^L` followed by the evaluation at `l`. -/
noncomputable def toParameters (g : (coherentMapsSpace E (functionSpectrum F L)) _⦋0⦌) :
    L ⟶ coherentMapsSpace E F :=
  ((evalFamily g).precomp (lift (SSet.stdSimplex.isTerminalObj₀.from L) (𝟙 L))).toMap

/-- The space of maps from `E` to `F^L` is the space of maps from `E ∧ L₊` to `F`. -/
private noncomputable def smashMap :
    coherentMapsSpace E (functionSpectrum F L) ⟶ coherentMapsSpace (SpectrumSmash.obj E L) F where
  app k := ↾fun g => SpectrumSmash.familyEquiv.symm (evalFamily g)
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun g => ?_
    exact (SpectrumSmash.familyEquiv_symm_precomp (SSet.stdSimplex.map θ.unop) (evalFamily g)).symm

private theorem isIso_smashMap : IsIso (smashMap (E := E) (F := F) (L := L)) :=
  have (k : SimplexCategoryᵒᵖ) : IsIso ((smashMap (E := E) (F := F) (L := L)).app k) :=
    (isIso_iff_bijective _).2 (SpectrumSmash.familyEquiv.symm.bijective.comp bijective_evalFamily)
  NatIso.isIso_of_isIso_app _

private theorem mk_ofVertex_smashMap (g : (coherentMapsSpace E (functionSpectrum F L)) _⦋0⦌) :
    SpectrumSmash.ofVertex (smashMap.app _ g) = toParameters g :=
  congrArg (fun c => CoherentSpectrumMap.toMap (CoherentSpectrumMap.precomp _ c))
    (SpectrumSmash.familyEquiv.apply_symm_apply (evalFamily g))

/-- The components of the space of maps from `E` to `F^L` are the homotopy classes of maps from `L`
to the space of maps from `E` to `F`, for all spectra `E` and `F`. -/
noncomputable def componentsEquiv (E F : SSet.Spectrum.{u}) (L : SSet.{u}) :
    SSet.π₀ (coherentMapsSpace E (functionSpectrum F L)) ≃
      HomotopyClass L (coherentMapsSpace E F) :=
  .ofBijective (SSet.π₀.lift (fun g => HomotopyClass.mk (toParameters g)) fun g g' e => by
      rw [← mk_ofVertex_smashMap, ← mk_ofVertex_smashMap]
      exact SpectrumSmash.mk_ofVertex_eq_of_edge (e.map smashMap)) (by
    have := isIso_smashMap (E := E) (F := F) (L := L)
    convert SpectrumSmash.classEquiv.bijective.comp
      (HigherCat.isWeakEquivalence_of_isIso (smashMap (E := E) (F := F) (L := L))).bijective_mapπ₀
    ext c
    induction c with | mk g => exact congrArg HomotopyClass.mk (mk_ofVertex_smashMap g).symm)

end

/-- The **exponential law** for homotopy classes of maps of spectra: the bijection from the set `[E,
F^L]` of homotopy classes of maps to the function spectrum of an Ω-spectrum `F` and a simplicial set
`L` to the set of homotopy classes of maps from `L` to the space `Map(E, F)` of maps.  It sends the
class of a map `g` to the class of the map whose value at a simplex `l` is `g` followed by the
evaluation at `l`.

See more: standard textbooks
Convention: as in `Classes`, for an Ω-spectrum `F` of Kan complexes; then `F^L` is one too. -/
noncomputable def exponentialEquiv (E : SSet.Spectrum.{u}) (F : SSet.Spectrum.OmegaSpectrum.{u})
    (L : SSet.{u}) :
    Classes E ⟨functionSpectrum F.obj L, isOmegaSpectrum_functionSpectrum L F.property⟩ ≃
      HomotopyClass L (spectrumMappingSpace E F) :=
  componentsEquiv E F.obj L

end Published2.SpectrumClasses
