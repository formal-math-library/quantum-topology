import Canon.CobordismProgram.SpectrumStabilisation.Sanity
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Invariance
import Canon.Published2.Spectrum.OmegaUnit

/-!
# Tests of the map of a spectrum to its Ω-spectrum

* On the singular complex of a spectrum `Y` of spaces it becomes the canonical map to `LY`.
* At an Ω-spectrum with Kan levels it is a weak equivalence in every level.
* At the singular complex of the sphere spectrum it is not null: the fundamental point of level `0`
  stays away from the component of the base point.
-/

namespace Published2.OmegaSpectrumTests

open CategoryTheory Simplicial Opposite CobordismProgram HigherCat OmegaSpectrum
open CobordismProgram.SpectrumStabilisationSanity

universe u

/-- On singular complexes it is the canonical map to the Ω-spectrum. -/
theorem unit_comp_map_counit (Y : SequentialSpectrum.{u}) :
    unit.app (singularSpectrum.obj Y) ≫
        simplicialStabilisation.map (RealisationAdjunction.counit.app Y) =
      simplicialStabilisationUnit.app Y := by
  have h : RealisationAdjunction.unit.app (singularSpectrum.obj Y) ≫
      singularSpectrum.map (RealisationAdjunction.counit.app Y) = 𝟙 _ :=
    SSet.Spectrum.Hom.ext (funext fun n =>
      sSetTopAdj.right_triangle_components (TopCat.of (Y.space n)))
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (simplicialStabilisationUnit.naturality _).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))

/-- At an Ω-spectrum with Kan levels it is a weak equivalence in every level. -/
theorem isWeakEquivalence_unit (E : SSet.Spectrum.{0}) (hE : ∀ n, SSet.KanComplex (E.X n))
    (hΩ : ∀ n, IsWeakEquivalence (E.adjointStructureMap n)) (n : ℕ) :
    IsWeakEquivalence ((unit.app E).app n) := by
  let Y := singularSpectrum.obj (spectrumRealisation.obj E)
  let u : E ⟶ Y := RealisationAdjunction.unit.app E
  have hu : ∀ m, IsWeakEquivalence (u.app m) := fun m =>
    Realization.isWeakEquivalence_sSetTopAdj_unit (E.X m)
  have hY : ∀ m, SSet.KanComplex (Y.X m) := fun _ => TopCat.kanComplex_toSSet_obj _
  refine (hu n).comp (SimplicialStabilisation.isWeakEquivalence_unit Y hY (fun m => ?_) n)
  have := hE (m + 1)
  have := hY (m + 1)
  refine IsWeakEquivalence.of_comp_left (hu m) ?_
  rw [SimplicialStabilisation.adjointStructureMap_naturality u m]
  exact (hΩ m).comp (LoopLevel.isWeakEquivalence_map _ _ (hu (m + 1)))

/-- At the singular complex of the sphere spectrum it is not null. -/
theorem π₀_mk_unit_ne :
    SSet.π₀.mk (((unit.app (singularSpectrum.obj SequentialSpectrum.sphereSpectrum.{0})).app 0).app
        (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm (SequentialSpectrum.sphereLoop.{0} 0 Fin.elim0))) ≠
      SSet.π₀.mk (((simplicialStabilisation.obj (spectrumRealisation.obj (singularSpectrum.obj
        SequentialSpectrum.sphereSpectrum.{0}))).base 0).app (op ⦋0⦌) PUnit.unit) := by
  intro h
  let S := SequentialSpectrum.sphereSpectrum.{0}
  let g := simplicialStabilisation.map (RealisationAdjunction.counit.app S)
  refine π₀_mk_unit_sphereVertex_ne ?_
  have e := congrArg (SSet.mapπ₀ (g.app 0)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  refine Eq.trans ?_ (e.trans ?_)
  · exact congrArg (fun φ => SSet.π₀.mk ((φ.app 0).app (op ⦋0⦌) sphereVertex))
      (unit_comp_map_counit S).symm
  · exact congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌) PUnit.unit)) (g.base 0)

end Published2.OmegaSpectrumTests
