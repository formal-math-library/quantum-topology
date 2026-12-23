/-
The conjecture of Stolz and Teichner on field theories of dimension 1|1 and real K-theory.
-/
import Canon.KTheory.RepresentableKO
import Canon.Supergeometry.EuclideanLine.FieldTheory
import Canon.Supergeometry.EuclideanLine.Twist.Clifford

/-!
# `1|1`-dimensional Euclidean field theories and `KO`

The conjecture that concordance classes of supersymmetric `1|1`-dimensional Euclidean field
theories of degree `n` over a manifold are its real K-theory in degree `n`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe uE uH

namespace Supermanifold.LineFieldTheory

/-- The **Stolz–Teichner conjecture** in dimension `1|1`: for every integer `n` the concordance
classes of `1|1`-dimensional Euclidean field theories of degree `n`, that is twisted by the `n`-th
power `Tⁿ` of the Clifford twist, over smooth manifolds without boundary are in bijection with
`KOⁿ`, naturally in smooth maps.

Catalogue: qt-thm-w-stolzteichner-conjecture-1-1-euclidean-field-the
First proved or stated (we believe): Stolz, Teichner (2011), Supersymmetric field theories and generalized cohomology (concordance form, for complex K-theory); Stolz, Teichner (2004), What is an elliptic object? (theorem on spaces of field theories); Hohnhold, Stolz, Teichner (2010), From minimal geodesics to supersymmetric field theories (more precise account).
See more: stolz-teichner-supersymmetric-field-theories p.56 -/
theorem exists_natural_bijection_koClasses (n : ℤ) :
    ∃ b : ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (X : Type) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
        [SecondCountableTopology X],
        Quot (IsConcordant (T := cliffordTwist n) (I := I) (X := X)) ≃ KTheory.KOClasses n X,
      ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (X : Type) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
        [SecondCountableTopology X]
        (F : Type uE) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        (G : Type uH) [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
        (Y : Type) [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
        [SecondCountableTopology Y] (g : C^∞⟮J, Y; I, X⟯)
        (Φ : LineFieldTheory (cliffordTwist n) I X), b F G J Y (Quot.mk _ (Φ.pullback g)) =
          KTheory.KOClasses.pullback ⟨g, g.contMDiff.continuous⟩ (b E H I X (Quot.mk _ Φ)) := sorry

end Supermanifold.LineFieldTheory
