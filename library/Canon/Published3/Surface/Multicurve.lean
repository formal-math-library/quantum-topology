/-
Multicurves in a manifold.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Multicurves in a manifold

A multicurve consists of finitely many disjoint embedded circles.  The attaching circles of either
kind on a Heegaard surface form one, with or without the condition that they be independent in
homology.

## Main definition

* `Published3.IsMulticurve n I γ`: the closed curves `γ k` form a multicurve of class `C^n`.
-/

namespace Published3

open scoped Manifold ContDiff

/-- The closed curves `γ 0, …, γ (d - 1)` of the manifold `M` form a **multicurve** of class `C^n`:
each of them is an embedded circle, oriented by its parametrisation, and any two of them are
disjoint.

See more: kindred-simple-proof-crowell p.8
Convention: the circles are numbered and parametrised; there may be none; `M` is any manifold with model `I`, and `n` is `∞` for smooth circles. -/
def IsMulticurve (n : ℕ∞ω) {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {d : ℕ} (γ : Fin d → Circle → M) : Prop :=
  (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) I n (γ k)) ∧
    Pairwise fun k l => Disjoint (Set.range (γ k)) (Set.range (γ l))

end Published3
