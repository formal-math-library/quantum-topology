import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere
import Canon.Other.Proofs.TQFT.NonSemisimple.LineFusion

/-!
# The pants and the ball between grading spheres

The three-dimensional pants lie in space as the ball of radius four without two balls of radius
one; the graph lies in the upper half of the vertical plane of symmetry. The ball with one arc
gives the unit of the graded theory.

## Main definitions

* `Canon.DecoratedCobordism.IsPants`: the pants `Ŝ_k ⊔ Ŝ_l → Ŝ_(k+l)`.
* `Canon.DecoratedCobordism.IsUnitBall`: the ball bounded by `Ŝ_0` with one arc.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo]

/-- A decorated cobordism lies in space by the map `ι` onto the region `D`: a positively oriented
embedding whose graph is in the upper half of the plane `y = 0` and framed parallel to it, and
which has value zero on every path between base points in the lower half. -/
def IsPlanarIn {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
    (D : Set (EuclideanSpace ℝ (Fin 3))) (ι : M.Carrier → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContMDiff (collarModel 2) (𝓡 3) ∞ ι ∧ Function.Injective ι ∧
    (∀ x, Function.Injective (differential (collarModel 2) (𝓡 3) ι x)) ∧
    IsOrientationPreserving M.bordism.orientation (standardOrientation 3) ι ∧
    range ι = D ∧
    (∀ x ∈ M.graph.image, ι x 1 = 0 ∧ 0 < ι x 2) ∧
    (∀ e, ∀ t ∈ M.graph.domain e, ∃ a : ℝ, 0 < a ∧
      differential (collarModel 2) (𝓡 3) ι (M.graph.curve e t) (M.graph.band e t).2 =
        a • planeFraming
          (differential (collarModel 2) (𝓡 3) ι (M.graph.curve e t) (M.graph.velocity e t))) ∧
    ∀ (p q : M.Complement) (γ : Path p q) (hp : p.1 ∈ M.basePoints) (hq : q.1 ∈ M.basePoints),
      (∀ t, ι (γ t).1 2 ≤ 0) → RelativeCohomologyOne.pathValue γ hp hq M.omega = 0

/-- Some arc of the graph runs from `a` to `b` in space. -/
def HasArc {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
    (ι : M.Carrier → EuclideanSpace ℝ (Fin 3)) (a b : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ i, ι (M.graph.edge i 0).proj = a ∧ ι (M.graph.edge i 1).proj = b

/-- `M` is the pants `Ŝ_k ⊔ Ŝ_l → Ŝ_n`, with `n = k + l`, of weight zero: the ball of radius `4`
without the unit balls about `(-2, 0, 0)` and `(2, 0, 0)`, parametrised by translating and
scaling the unit sphere. Three arcs join the points coloured `V₀` of neighbouring spheres, and
the points coloured by the one-dimensional modules are joined to one coupon, which identifies
the product of the two smaller modules with the large one. The graph lies in the upper half of the
plane `y = 0`, framed parallel to it, and the class is zero in the lower half (`IsPlanarIn`).

-/
def IsPants (k l : ℤ) {n : ℤ}
    (M : DecoratedCobordism
      ((DecoratedSurface.gradingSphere r k).disjointUnion (DecoratedSurface.gradingSphere r l))
      (DecoratedSurface.gradingSphere r n)) : Prop :=
  n = k + l ∧ M.weight = 0 ∧ M.graph.numLoops = 0 ∧ M.graph.numCoupons = 1 ∧
    M.graph.numEdges =
      3 + ([k, l, k + l].filter (· ≠ 0)).length ∧
    (∃ h, ∀ c, M.graph.label c = UnrolledWeightModule.lineFusionLabel r
      (([k + l].filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j)
      (([l, k].filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j) h) ∧
    (∀ i b c, M.graph.endpoint (i, b) = Sum.inl c →
      ∃ e, M.graph.endpoint (i, Equiv.swap 0 1 b) = Sum.inr e) ∧
    ∃ ι : M.Carrier → EuclideanSpace ℝ (Fin 3),
      M.IsPlanarIn (closedBall 0 4 \ (ball !₂[-2, 0, 0] 1 ∪ ball !₂[2, 0, 0] 1)) ι ∧
      (∀ x, ι (M.bordism.inFace (Sum.inl x)) = !₂[-2, 0, 0] + Subtype.val x) ∧
      (∀ x, ι (M.bordism.inFace (Sum.inr x)) = !₂[2, 0, 0] + Subtype.val x) ∧
      (∀ y, ι (M.bordism.outFace y) = (4 : ℝ) • Subtype.val y) ∧
      M.HasArc ι !₂[-16 / 5, 0, 12 / 5] !₂[-14 / 5, 0, 3 / 5] ∧
      M.HasArc ι !₂[-6 / 5, 0, 3 / 5] !₂[6 / 5, 0, 3 / 5] ∧
      M.HasArc ι !₂[14 / 5, 0, 3 / 5] !₂[16 / 5, 0, 12 / 5]

/-- `M` is the ball bounded by `Ŝ_0` with weight zero, whose graph is one arc from the first to
the second point in the plane through both.

-/
def IsUnitBall {n : ℤ}
    (M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.gradingSphere r n)) :
    Prop :=
  n = 0 ∧ M.weight = 0 ∧ M.graph.numLoops = 0 ∧ M.graph.numCoupons = 0 ∧ M.graph.numEdges = 1 ∧
    ∃ ι : M.Carrier → EuclideanSpace ℝ (Fin 3), M.IsPlanarIn (closedBall 0 1) ι ∧
      (∀ y, ι (M.bordism.outFace y) = Subtype.val y) ∧
      M.HasArc ι !₂[-4 / 5, 0, 3 / 5] !₂[4 / 5, 0, 3 / 5]

end Canon.DecoratedCobordism

end
