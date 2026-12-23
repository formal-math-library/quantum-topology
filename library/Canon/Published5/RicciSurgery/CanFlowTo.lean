/-
Riemannian three-manifolds whose Ricci flow with surgery lasts up to a given time.
-/
import Canon.Published5.RicciSurgery.SurgeryFlow
import Canon.Riemannian.Isometry

/-!
# Surgical solutions of the Ricci flow

* `Published5.RicciSurgery.SurgeryFlow.IsSurgicalSolution F`: in the surgeries of the Ricci flow
  with surgery `F` only simple pieces are thrown away, and the least scalar curvature does not
  decrease.
* `Published5.RicciSurgery.CanFlowTo T g a`: there is such a flow from the time `a` to the time `T`
  that starts with the metric `g`.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

universe u

namespace Published5.RicciSurgery

open Riemannian

/-- The Ricci flow with surgery `F` is a surgical solution: closed with balls, like the part that is
kept, what is thrown away in a surgery consists of spherical space forms, products of the two-sphere
and the circle, and connected sums of two real projective spaces; and the least scalar curvature
does not decrease.

See more: Bessières, Besson, Maillot (2011), Ricci flow on open 3-manifolds and positive scalar curvature, surgical solution
Convention: the manifolds are closed and need not be orientable; what is thrown away is not cut any further, and where both sides of a sphere are kept, the metric may change between two parallel copies of the sphere. -/
structure SurgeryFlow.IsSurgicalSolution (F : SurgeryFlow.{u}) : Prop where
  /-- Only standard pieces are thrown away. -/
  isRemovable (i : Fin F.card) :
    IsRemovable (Opens.interior (F.kept i : Set (F.carrier i.castSucc))ᶜ)
  /-- Lower bounds of the scalar curvature survive the surgeries. -/
  le_scalarCurvature (i : Fin F.card) (m : ℝ) :
    (∀ x, m ≤ scalarCurvature (F.metric i.castSucc (F.finish i.castSucc)) x) →
      ∀ x, m ≤ scalarCurvature (F.metric i.succ (F.start i.succ)) x

/-- There is a surgical solution of the Ricci flow from the time `a` to the time `T` that starts
with the metric `g` on the closed three-manifold `M`.

See more: Perelman (2003), Ricci flow with surgery on three-manifolds, 4
See more: Bessières, Besson, Maillot (2011), Ricci flow on open 3-manifolds and positive scalar curvature, surgical solution with initial condition -/
def CanFlowTo (T : ℝ) {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (g : RiemannianMetric 3 M)
    (a : ℝ) : Prop :=
  ∃ F : SurgeryFlow.{u}, F.IsSurgicalSolution ∧ F.start 0 = a ∧ F.finish (Fin.last F.card) = T ∧
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ F.carrier 0, IsIsometry g (F.metric 0 a) f

end Published5.RicciSurgery
