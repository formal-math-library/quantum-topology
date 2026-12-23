import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Data.Set.Card

/-!
# Double branched covers

A double branched cover of a space along a branch set is two-to-one off the branch set, where it
is a covering map, and looks like `(z, t) ↦ (z², t)` on `ℂ × T` near the branch set, `T` standing
for the branch set itself near the point: a point for the plane, a line for a three-manifold, a
half-line where the branch set ends on the boundary. For the three-sphere and a link this is the
space written `M_{2,L}` or `Σ₂(L)`.
-/

namespace Canon

open Set

/-- A double branched cover of `X` along `B`: a continuous map that is a two-sheeted covering
over the complement of `B`, takes every point of `B` once, and near such a point reads
`(z, t) ↦ (z², t)` in charts into `ℂ × T` in which `B` is `z = 0`, for some space `T`.

-/
structure IsDoubleBranchedCover.{u, v} {M : Type u} {X : Type v} [TopologicalSpace M]
    [TopologicalSpace X] (p : M → X) (B : Set X) : Prop where
  continuous : Continuous p
  isCoveringMapOn : IsCoveringMapOn p Bᶜ
  ncard_fiber : ∀ x ∉ B, (p ⁻¹' {x}).ncard = 2
  existsUnique_of_mem : ∀ x ∈ B, ∃! y, p y = x
  exists_chart : ∀ y, p y ∈ B →
    ∃ (T : Type v) (_ : TopologicalSpace T) (e : OpenPartialHomeomorph M (ℂ × T))
      (f : OpenPartialHomeomorph X (ℂ × T)),
      p y ∈ f.source ∧ e.source = p ⁻¹' f.source ∧
      (∀ x ∈ f.source, (x ∈ B ↔ (f x).1 = 0)) ∧
      ∀ z ∈ e.source, f (p z) = ((e z).1 ^ 2, (e z).2)

end Canon
