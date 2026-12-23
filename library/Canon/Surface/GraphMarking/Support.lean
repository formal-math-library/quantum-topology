/-
Changes of markings inside a subsurface.
-/
import Canon.Surface.GraphMarking

/-!
# Markings which agree outside a subsurface

A subsurface is adapted to a marking when it consists of pieces of the marking.  Two markings agree
outside it when it is adapted to both and the rest of the surface carries the same curves, points
and edges.

## Main definitions

* `FurtherTheory.Marking.AgreeOutside U M M'`
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace FurtherTheory.Marking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {𝒢 : GraphFamily}

/-- The interior `U` of a subsurface is *adapted* to the marking `M`: it is a component of the
surface cut along some of the curves of `M`, so it is made of pieces of `M` glued along the curves
inside it. -/
def IsAdapted (M : Marking X 𝒢) (U : Set S) : Prop :=
  ∃ D ⊆ M.curves, IsCutComponent I D U

/-- The markings `M` and `M'` **agree outside** the subsurface with interior `U`: the subsurface is
made of pieces of either marking, and outside it they have the same curves with the same points, the
same edges and the same distinguished edges.

See more: standard textbooks
Convention: a subsurface is connected and recorded by its interior; two of its boundary circles may lie over one curve. -/
def AgreeOutside (U : Set S) (M M' : Marking X 𝒢) : Prop :=
  M.IsAdapted U ∧ M'.IsAdapted U ∧
    {c ∈ M.curves | ¬ c ⊆ U} = {c ∈ M'.curves | ¬ c ⊆ U} ∧ M.points \ U = M'.points \ U ∧
    M.edges \ seamsIn M.edges U = M'.edges \ seamsIn M'.edges U ∧
    M.distinguished \ seamsIn M.distinguished U = M'.distinguished \ seamsIn M'.distinguished U

end FurtherTheory.Marking
