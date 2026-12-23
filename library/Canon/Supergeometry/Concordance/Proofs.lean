/-
Concordance classes of field theories of dimension 0|1 and de Rham cohomology: the proof.
-/
import Canon.Lemmas.Supergeometry.Concordance
import Canon.Supergeometry.Concordance.Statements

/-!
# Concordance classes of `0|1`-dimensional Euclidean field theories: proof

The bijection sends the class of a theory to the classes of the homogeneous parts of its closed
form.
-/

open CategoryTheory DirectSum
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u uE uH

namespace Supermanifold.EuclideanFieldTheory

/-- **Concordance classes of `0|1`-dimensional Euclidean field theories of degree `n` are de Rham
cohomology in the degrees of the parity of `n`** (Hohnhold, Kreck, Stolz and Teichner).

Route: the source deduces the theorem from the identification of field theories with closed forms
and from the fact that two closed forms are concordant if and only if they represent the same class.
The functions on the supermanifold of maps of `ℝ^(0|1)` to `X` are the differential forms
(`Supermanifold.OddTangent.nonempty_universalOddPath`); those on which the Euclidean isometries act
as on theories of degree `n` are the closed forms of the parity of `n`
(`Supermanifold.UniversalOddPath.isTwistInvariant_iff`), and they are the theories
(`Supermanifold.EuclideanFieldTheory.exists_equivalence_closedForms`).  The form of a theory is
`Supermanifold.EuclideanFieldTheory.closedForm`
(`Supermanifold.EuclideanFieldTheory.nonempty_iso_iff`,
`Supermanifold.EuclideanFieldTheory.closedForm_surjective`,
`Supermanifold.EuclideanFieldTheory.closedForm_pullback`); concordant means cohomologous by
`Supermanifold.EuclideanFieldTheory.isConcordant_iff`, from the homotopy formula and the
interpolation in `Manifold.sub_mem_exactForms_iff_exists_slices`; the bijection is
`Supermanifold.EuclideanFieldTheory.classEquiv` and its naturality
`Supermanifold.EuclideanFieldTheory.deRhamClass_pullback`. -/
theorem exists_natural_bijection_concordanceClasses_proved (n : ℤ) :
    (∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
        [SecondCountableTopology X],
      Equivalence (IsConcordant (n := n) (I := I) (X := X))) ∧
    ∃ b : ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
        [SecondCountableTopology X],
        Quot (IsConcordant (n := n) (I := I) (X := X)) ≃
          ⨁ q : {q : ℕ // Even ((q : ℤ) - n)}, Manifold.deRhamCohomology I X q,
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
        [SecondCountableTopology X]
        (F : Type uE) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        (G : Type uH) [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
        (Y : Type u) [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
        [SecondCountableTopology Y] (g : C^∞⟮J, Y; I, X⟯)
        (Φ : EuclideanFieldTheory n I X) (q : {q : ℕ // Even ((q : ℤ) - n)}),
        b F G J Y (Quot.mk _ (Φ.pullback g)) q =
          Manifold.deRhamCohomologyMap g q (b E H I X (Quot.mk _ Φ) q) := by
  refine ⟨fun E _ _ _ H _ I _ X _ _ _ _ _ => concordance_equivalence,
    fun E _ _ _ H _ I _ X _ _ _ _ _ => classEquiv, ?_⟩
  intro E _ _ _ H _ I _ X _ _ _ _ _ F _ _ _ G _ J _ Y _ _ _ _ _ g Φ q
  exact deRhamClass_pullback g Φ q

end Supermanifold.EuclideanFieldTheory
