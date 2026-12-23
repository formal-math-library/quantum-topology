/-
Concordance classes of field theories of dimension 0|1 and de Rham cohomology.
-/
import Canon.Supergeometry.Concordance
import Canon.Manifold.DeRhamMap
import Mathlib.Algebra.DirectSum.Basic

/-!
# Concordance classes of `0|1`-dimensional Euclidean field theories

The theorem of Hohnhold, Kreck, Stolz and Teichner that concordance classes of the field theories
of degree `n` over a manifold are its de Rham cohomology in the degrees of the parity of `n`.
-/

open CategoryTheory DirectSum
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u uE uH

namespace Supermanifold.EuclideanFieldTheory

/-- On every manifold without boundary concordance of `0|1`-dimensional Euclidean field theories
of degree `n` is an equivalence relation, and its classes are in bijection with the direct sum
of the de Rham cohomologies in the degrees of the parity of `n`, naturally in smooth maps.
Manifolds that are compared lie in one universe, as do their models.

Catalogue: qt-thm-w-hkst-concordance-classes-of-degree-n-0-1-euclide
First proved or stated (we believe): Hohnhold, Kreck, Stolz, Teichner (2011), Differential forms and 0-dimensional supersymmetric field theories. -/
theorem exists_natural_bijection_concordanceClasses (n : ℤ) :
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
          Manifold.deRhamCohomologyMap g q (b E H I X (Quot.mk _ Φ) q) := sorry

end Supermanifold.EuclideanFieldTheory
