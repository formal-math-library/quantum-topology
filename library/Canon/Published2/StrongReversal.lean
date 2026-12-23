/-
Strongly reversible links.
-/
import Canon.Knot.Basic
import Canon.Manifold.Orientation

/-!
# Strongly reversible links

A link is strongly reversible, or strongly invertible, when the ambient manifold has an involution
that preserves its orientation and reverses the direction of every component of the link.  Such an
involution fixes two points of each component.

## Main definitions

* `Published2.IsStrongReversal o L τ`: the map `τ` is such an involution for the link `L`.
* `Published2.IsStronglyReversible o L`: the link `L` is strongly reversible.
-/

open scoped Manifold ContDiff

namespace Published2

/-- The map `τ` of the oriented manifold `(M, o)` to itself is a **strong reversal** of the link
`L`, an equivalence of `L` with its reverse that is an involution: it is a smooth involution, it
preserves the orientation of `M`, and it carries each component of `L` to itself with the opposite
direction.  That `τ` reverses the component `L i` is said by a change of parameter `θ` of the circle
that keeps its direction, such that `τ (L i t) = L i (-θ t)`.

See more: livingston-survey-knot-concordance p.18
Convention: any oriented manifold and any number of components, each being carried to itself; the source has a knot in the 3-sphere. A change of parameter is an increasing bijection of the line that commutes with the translation by `2π`. -/
structure IsStrongReversal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ} (o : Manifold.Orientation I M)
    (L : Knot.Link I M n) (τ : M → M) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff I I ∞ τ
  /-- The map is an involution. -/
  involutive : Function.Involutive τ
  /-- The map preserves the orientation of the manifold. -/
  preserves : o.Preserves o τ
  /-- The map reverses each component of the link. -/
  reverses (i : Fin n) : ∃ θ : ℝ ≃o ℝ, (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
    ∀ t, τ (L i t) = L i (-θ t)

/-- The link `L` of the oriented manifold `(M, o)` is **strongly reversible**, or *strongly
invertible*: there is an equivalence of `L` with its reverse that is an involution.

See more: livingston-survey-knot-concordance p.18
Convention: any oriented manifold and any number of components, each being carried to itself; the source has a knot in the 3-sphere. -/
def IsStronglyReversible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ} (o : Manifold.Orientation I M)
    (L : Knot.Link I M n) : Prop :=
  ∃ τ : M → M, IsStrongReversal o L τ

end Published2
