/-
The local picture of a link diagram at a crossing.
-/
import Canon.Export.Skein.ShadowDiagram

/-!
# The standard picture of a crossing

Near a crossing of its diagram a link consists of two strands, one above the other, which the
projection maps to two curves meeting transversally.  In suitable vertical coordinates the two
curves are the axes of the plane and the strand over the first axis is the upper one.

## Main definitions

* `Published2.LinkProjection.IsCrossingChart o p K e ψ`: the link `K` has the standard picture of
  a crossing in the vertical coordinates `ψ` over the chart `e` of the surface.
-/

open scoped Manifold ContDiff

namespace Published2.LinkProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The link `K` has **the standard picture of a crossing** in the vertical coordinates `ψ` over the
chart `e` of the surface: the part of `K` over the domain of `e` consists of two smooth strands
`x ↦ ψ (x, 0, f x)` and `y ↦ ψ (0, y, g y)`, which project to the two axes of the plane, and at the
crossing the first strand, the overcrossing, is higher than the second, the undercrossing.

See more: cdm-vassiliev-book p.21
Convention: heights are those of vertical coordinates positive for `o`, and the overcrossing lies over the first axis; a framed link enters by the cores of its bands. -/
def IsCrossingChart (o : Manifold.Orientation I M) (p : M → F) (K : Set M)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  Export.IsVerticalChart o p e ψ ∧ ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ g 0 < f 0 ∧
    K ∩ p ⁻¹' e.source =
      Set.range (fun x => ψ !₂[x, 0, f x]) ∪ Set.range fun y => ψ !₂[0, y, g y]

end Published2.LinkProjection
