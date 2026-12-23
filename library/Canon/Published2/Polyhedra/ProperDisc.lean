/-
Properly embedded discs in a piecewise-linear manifold.
-/
import Canon.Published2.Polyhedra.Ball
import Canon.Published2.Polyhedra.Embedding

/-!
# Piecewise-linear discs

## Main definitions

* `Published2.Polyhedra.IsProperDisc I Γ D`: the subset `D` of a piecewise-linear manifold is a
  piecewise-linear disc that is properly embedded relative to `Γ`.
-/

namespace Published2.Polyhedra

/-- The subset `D` of a piecewise-linear manifold `M` modelled on `I` is a *piecewise-linear disc,
properly embedded relative to* the subset `Γ` of `M`: it is the image of the square `[-1, 1]²` under
a piecewise-linear embedding for which the points sent to `Γ` are those of the boundary of the
square.  So the disc meets `Γ` in its boundary curve `D ∩ Γ`.  The usual case is that of a
3-manifold `M` with boundary `Γ`.

See more: standard textbooks -/
def IsProperDisc {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    [HasGroupoid M (PL.plGroupoid I)] (Γ D : Set M) : Prop :=
  ∃ g : ball 2 → M, IsEmbedding I g ∧ Set.range g = D ∧
    ∀ z, g z ∈ Γ ↔ (z : Fin 2 → ℝ) ∈ frontier (ball 2)

end Published2.Polyhedra
