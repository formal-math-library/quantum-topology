/-
The resolutions of a crossing of a link over a disc.
-/
import Canon.Published2.LinkProjection.CrossingChart

/-!
# The resolutions of a crossing

Near a crossing the diagram of a link consists of two strands, one above the other, which end in
four points on the boundary of a small disc.  To resolve the crossing is to replace them by two
strands that join the four points in one of the two other ways and do not cross.

## Main definitions

* `Published2.LinkProjection.IsSmoothedOver o p e ψ b K K'`: the link `K'` is the `0`-resolution
  (`b = false`) or the `1`-resolution (`b = true`) of the link `K` at a crossing.
-/

open Metric Set
open scoped Manifold ContDiff

namespace Published2.LinkProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The link `K'` is a **resolution** of the link `K` at a crossing, the `0`-resolution if `b` is
`false` and the `1`-resolution if `b` is `true`.  Let `D` be the unit disc in the plane of the
vertical coordinates `ψ` over the chart `e` of the surface.  Over `D` the link `K` has the standard
picture of a crossing, with the upper strand over the first axis.  The links `K` and `K'` agree off
`D`, and over `D` the link `K'` consists of two strands, at the heights `h`, whose projections `α`
and `β` are disjoint simple arcs inside the disc.  In the `0`-resolution they join each end of the
upper strand of `K` to the next end clockwise, in the `1`-resolution to the next end
counterclockwise.

See more: khovanov-functor-valued-tangles p.29
Convention: a link is given by the set of its points; the `0`-resolution is Kauffman's `A`-smoothing, as in `TangleB.PD.resolution`. -/
def IsSmoothedOver (o : Manifold.Orientation I M) (p : M → F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (ψ : EuclideanSpace ℝ (Fin 3) → M)
    (b : Bool) (K K' : Set M) : Prop :=
  let D := p ⁻¹' (e.symm '' closedBall 0 1)
  let c : ℝ := if b then 1 else -1
  (∃ L, IsCrossingChart o p L e ψ ∧ K ∩ D = L ∩ D) ∧ K' \ D = K \ D ∧
    ∃ (α : Path (X := EuclideanSpace ℝ (Fin 2)) !₂[1, 0] !₂[0, c])
      (β : Path (X := EuclideanSpace ℝ (Fin 2)) !₂[-1, 0] !₂[0, -c])
      (h : EuclideanSpace ℝ (Fin 2) → ℝ),
      Function.Injective α ∧ Function.Injective β ∧ Disjoint (range α) (range β) ∧
      range α ∪ range β ⊆ ball 0 1 ∪ {!₂[1, 0], !₂[0, c], !₂[-1, 0], !₂[0, -c]} ∧
      ContinuousOn h (range α ∪ range β) ∧
      K' ∩ D = (fun v => ψ !₂[v 0, v 1, h v]) '' (range α ∪ range β)

end Published2.LinkProjection
