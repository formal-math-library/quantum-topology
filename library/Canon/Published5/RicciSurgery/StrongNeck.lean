/-
Strong necks in a Ricci flow with surgery.
-/
import Canon.Published5.RicciSurgery.Ancestor
import Canon.Published5.RicciSurgery.Neck
import Canon.Published5.RicciSurgery.ShrinkingCylinder

/-!
# Strong necks

* `Published5.RicciSurgery.SurgeryFlow.IsStrongNeck F ε j t x e`: the domain of the coordinates `e`
  is a strong `ε`-neck with centre `x` at the time `t`.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Published5.RicciSurgery

open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- The domain of the coordinates `e` is a strong `ε`-neck with centre `x` at the time `t` of the
Ricci flow with surgery `F`, on the manifold number `j`. It is an `ε`-neck, it has met no surgery
since the time `t - 1 / R`, where `R` is the scalar curvature at the centre, and in this time its
metric, scaled by `R`, was within `ε` of that of the shrinking round cylinder.

See more: Perelman (2003), Ricci flow with surgery on three-manifolds, notation and terminology
See more: Morgan, Tian (2007), Ricci Flow and the Poincaré Conjecture, strong ε-neck
Convention: as in Morgan and Tian, the scale is that of the scalar curvature at the centre, and ε bounds as many derivatives as the integral part of 1 / ε; at each time the metrics are compared with their derivatives in space; those in time are given by the Ricci flow. -/
structure SurgeryFlow.IsStrongNeck (F : SurgeryFlow.{u}) (ε : ℝ) (j : Fin (F.card + 1))
    (t : Icc (F.start j) (F.finish j)) (x : F.carrier j)
    (e : OpenPartialHomeomorph (F.carrier j) (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The domain is a neck. -/
  isNeck : IsNeck ε (F.metric j t) x e
  /-- At each earlier time `t + s / R` coordinates `f` of the ancestors show it near the shrinking
  cylinder. -/
  exists_isCloseOn (s : ℝ) : s ∈ Icc (-1) 0 →
    ∃ i, t + s / scalarCurvature (F.metric j t) x ∈ Icc (F.start i) (F.finish i) ∧
      ∃ f ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (F.carrier i), f.target = e.target ∧
        (∀ y ∈ e.target, F.IsAncestor ⟨i, f.symm y⟩ ⟨j, e.symm y⟩) ∧
        IsCloseOn ε (shrinkingCylinder s) (fun y => scalarCurvature (F.metric j t) x •
          chartMetric (F.metric i (t + s / scalarCurvature (F.metric j t) x)).inner f y) e.target

end Published5.RicciSurgery
