import Canon.Topology.Knot.FiniteType.JacobiDiagram

/-!
# Maps out of graph groups

The homomorphism on the group of uni-trivalent graphs given by compatible values on its
generators.
-/

noncomputable section

namespace LinkPattern.Link

open scoped Manifold ContDiff

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]

/-- The homomorphism out of the group of degree-`k` uni-trivalent graphs with the values `f` on
generators, which respect the framing independence and STU relations. The map from chords to
double points in the graded Vassiliev–Goussarov group is of this form. -/
def jacobiToGraded {P : LinkPattern 𝓜 M} {k : ℕ} {A : Type*} [AddCommGroup A]
    (f : UniTrivalentGraph.GeneratorClass P k → A)
    (hf : UniTrivalentGraph.jacobiRelations P k ≤ (FreeAbelianGroup.lift f).ker) :
    UniTrivalentGraph.JacobiGroup P k →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) hf

end LinkPattern.Link
