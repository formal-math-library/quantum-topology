/-
Field theories of dimension 0|1 and closed differential forms.
-/
import Canon.Supergeometry.PiTangent
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Euclidean field theories of dimension `0|1` are closed forms

The theorem of Hohnhold, Kreck, Stolz and Teichner that identifies the field theories of degree
`n` over a manifold with the closed forms of parity `n`.
-/

open CategoryTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u uE uH uF uG

namespace Supermanifold.EuclideanFieldTheory

/-- Supersymmetric `0|1`-dimensional Euclidean field theories of degree `n` over `X` form a
groupoid equivalent to the discrete groupoid of closed forms of parity `n`, by evaluation on the
universal family over `SM(ℝ^{0|1}, X) ≅ ΠTX`, naturally in `X`; the twist-invariant functions on
that supermanifold are exactly these forms.  Manifolds that are compared lie in one universe; a
second countable manifold has a copy in each.

Catalogue: qt-thm-w-hkst-0-1-dimensional-euclidean-field-theories-ar
Convention: a Euclidean structure on `S × ℝ^{0|1}` is carried by the morphisms of `EuclideanBordism`, whose points of the isometry group of `ℝ^{0|1}` are `SuperCommAlgebra.OddIsometry`; their action, with the degree `n` twist, is the invariance of `IsTwistInvariant`.
First proved or stated (we believe): Hohnhold, Kreck, Stolz, Teichner (2011), Differential forms and 0-dimensional supersymmetric field theories. -/
theorem equivalence_closedForms
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    [SecondCountableTopology X] (n : ℤ) :
    Nonempty (UniversalOddPath I X) ∧
    (∀ (U : UniversalOddPath I X) (a : U.base.functions ⊤),
      U.IsTwistInvariant n a ↔ (U.forms a).1 ∈ closedFormsOfParity I X n) ∧
    ∃ e : EuclideanFieldTheory n I X ≌ Discrete (closedFormsOfParity I X n),
      ∀ Φ : EuclideanFieldTheory n I X,
        Φ.HasValue (e.functor.obj Φ).as.1 ∧
        ∀ {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
          {G : Type uG} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) [J.Boundaryless]
          (Y : Type u) [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
          [SecondCountableTopology Y] (g : C^∞⟮J, Y; I, X⟯),
          (Φ.pullback g).HasValue
            (pullbackForms g (e.functor.obj Φ).as.1) := sorry

end Supermanifold.EuclideanFieldTheory
