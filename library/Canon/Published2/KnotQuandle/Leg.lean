/-
Paths that leave a subspace of codimension two, the representatives of the elements of its
fundamental quandle.
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Legs

The elements of the fundamental quandle of a knot or a surface-knot are represented by paths from the
knot to a base point that meet the knot only at their start.  Two of them represent the same element
when they are homotopic through such paths.

## Main definitions

* `Published2.KnotQuandle.IsLeg S B γ`: `γ` leads from `S` to `B` and meets `S` only at its start.
-/

open unitInterval

namespace Published2.KnotQuandle

/-- The path `γ` is a *leg* of the subset `S`, a knot or a surface-knot, with end in `B`: it starts at a
point of `S`, is never in `S` afterwards, and ends in `B`.  Classes of legs under homotopy through legs
are the elements of the fundamental quandle of `S`.

See more: standard notion (Joyce, A classifying invariant of knots, the knot quandle; Carter, A survey of
quandle ideas, arXiv:1002.4429, Section 2 (fundamental quandle) (after Fenn, Rourke, 1992))
Convention: `B` is a base point, or a contractible set outside `S` in its place. -/
structure IsLeg {X : Type*} [TopologicalSpace X] (S B : Set X) (γ : C(I, X)) : Prop where
  /-- The path starts in `S`. -/
  source_mem : γ 0 ∈ S
  /-- It is not in `S` afterwards. -/
  notMem : ∀ t, t ≠ 0 → γ t ∉ S
  /-- It ends in `B`. -/
  target_mem : γ 1 ∈ B

end Published2.KnotQuandle
