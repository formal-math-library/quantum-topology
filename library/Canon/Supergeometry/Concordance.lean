/-
Concordance of Euclidean field theories over a manifold.
-/
import Canon.Supergeometry.EuclideanFieldTheory
import Mathlib.CategoryTheory.Iso
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Concordance of field theories

Two field theories over `X` are concordant if they are, up to isomorphism, the restrictions to
`X × {0}` and `X × {1}` of a field theory over `X × ℝ`.

## Main definitions

* `Supermanifold.EuclideanFieldTheory.slice I X t`: the inclusion `x ↦ (x, t)`.
* `Supermanifold.EuclideanFieldTheory.IsConcordant`: concordance.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.EuclideanFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The inclusion `i_t : X → X × ℝ`, `x ↦ (x, t)`. -/
def slice (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
    (t : ℝ) : C^∞⟮I, X; I.prod 𝓘(ℝ), X × ℝ⟯ :=
  ⟨fun x => (x, t), contMDiff_id.prodMk contMDiff_const⟩

variable {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {n : ℤ}

/-- Two field theories `Φ₀`, `Φ₁` of degree `n` over `X` are concordant if a field theory `Θ` of
degree `n` over `X × ℝ` has `i₀^* Θ` isomorphic to `Φ₀` and `i₁^* Θ` isomorphic to `Φ₁`.

See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: the ends are the slices at the times `0` and `1`, as in Hohnhold, Kreck, Stolz and Teichner, not the two half cylinders beyond `±1` of the survey; both give the same classes. -/
def IsConcordant (Φ₀ Φ₁ : EuclideanFieldTheory n I X) : Prop :=
  ∃ Θ : EuclideanFieldTheory n (I.prod 𝓘(ℝ)) (X × ℝ),
    Nonempty (Θ.pullback (slice I X 0) ≅ Φ₀) ∧ Nonempty (Θ.pullback (slice I X 1) ≅ Φ₁)

end Supermanifold.EuclideanFieldTheory
