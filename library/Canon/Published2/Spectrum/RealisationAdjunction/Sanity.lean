import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Published2.Spectrum.RealisationAdjunction

/-!
# Tests of the adjunction between realisation and singular complex of spectra

* The two natural maps are the unit and the counit of an adjunction.
* The unit sends a simplex to its characteristic map, and is a weak equivalence in every level.
* The counit evaluates singular simplices.
-/

namespace Published2.RealisationAdjunctionTests

open CategoryTheory Simplicial Opposite CobordismProgram RealisationAdjunction

/-- The natural maps are the unit and the counit of an adjunction. -/
theorem exists_adjunction : ∃ adj : spectrumRealisation.{0} ⊣ singularSpectrum.{0},
    adj.unit = unit ∧ adj.counit = counit :=
  ⟨{ unit := unit
     counit := counit
     left_triangle_components := fun E => SequentialSpectrum.hom_ext fun n q =>
      ConcreteCategory.congr_hom (sSetTopAdj.left_triangle_components (E.X n)) q
     right_triangle_components := fun X => SSet.Spectrum.Hom.ext (funext fun n =>
      sSetTopAdj.right_triangle_components (TopCat.of (X.space n))) }, rfl, rfl⟩

/-- The unit sends a simplex to its characteristic map. -/
theorem unit_apply : ∀ (E : SSet.Spectrum.{0}) (n : ℕ) (k : SimplexCategory)
    (x : (E.X n).obj (op k)) (z : stdSimplex ℝ (Fin (k.len + 1))),
      TopCat.toSSetObjEquiv _ (op k) (((unit.app E).app n).app (op k) x) z =
        SSet.toTopSimplexMap x z :=
  fun _ _ _ _ _ => rfl

/-- The unit is a weak equivalence in every level. -/
theorem isWeakEquivalence_unit : ∀ (E : SSet.Spectrum.{0}) (n : ℕ),
    HigherCat.IsWeakEquivalence ((unit.app E).app n) :=
  fun E n => Realization.isWeakEquivalence_sSetTopAdj_unit (E.X n)

/-- The counit sends a point of a singular simplex to its value there. -/
theorem counit_apply : ∀ (X : SequentialSpectrum.{0}) (n : ℕ) (k : SimplexCategory)
    (x : (TopCat.toSSet.obj (TopCat.of (X.space n))).obj (op k))
    (z : stdSimplex ℝ (Fin (k.len + 1))),
      (counit.app X).app n (SSet.toTopSimplexMap x z) = TopCat.toSSetObjEquiv _ (op k) x z :=
  fun _ _ _ x z => counit_toTopSimplexMap x z

end Published2.RealisationAdjunctionTests
