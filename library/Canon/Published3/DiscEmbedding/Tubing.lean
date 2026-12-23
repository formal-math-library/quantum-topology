import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Tubing a surface into a sphere

Let `a` and `c` be surfaces in a 4-manifold that meet in a point `p`, and let `k` be a sphere that
meets `c` in a point `q`.  The crossing `p` can be removed by tubing `a` into `k` along an arc of
`c` from `p` to `q`: cut a small disc around `p` out of `a` and a small disc around `q` out of `k`,
and join the two boundary circles by the tube of small circles that link the arc.  The new surface
misses the arc, and has the further intersections of a copy of `k`.

## Main definitions

* `Published3.Tubing a c k f`: the surface `f` arises from `a` by tubing into `k` along an arc of
  `c`.
* `Published3.IsTubedDisc a k f`: the surface `f` arises from `a` by tubing into `k` along some arc.
-/

open Metric Set

namespace Published3

variable {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M]

/-- A **tubing** of the surface `a` into the sphere `k` along an arc of the surface `c`, with the
surface `f` as its result.  The arc is the core of a solid tube `D² × [0, 1]`, embedded in the
4-manifold, which meets `a` in the disc `D² × 0`, `k` in the disc `D² × 1` and `c` in the core only.
The surface `f` is `a` without the first disc, the side `S¹ × [0, 1]` of the tube and `k` without
the second disc.

See more: standard textbooks
Convention: the surfaces are continuous maps, whose other properties are stated separately; corners are not rounded, or are so by the parametrisation of the tube; maps of the closed disc are written as maps of the plane. -/
structure Tubing (a : C(A, M)) (c : C(B, M)) (k : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M))
    (f : C(A, M)) where
  /-- The solid tube. -/
  tube : ℂ × ℝ → M
  /-- The solid tube is continuous. -/
  continuousOn_tube : ContinuousOn tube (closedBall 0 1 ×ˢ Icc 0 1)
  /-- The solid tube is embedded. -/
  injOn_tube : InjOn tube (closedBall 0 1 ×ˢ Icc 0 1)
  /-- The disc that is cut out of the surface `a`. -/
  disc : ℂ → A
  /-- This disc is continuous. -/
  continuousOn_disc : ContinuousOn disc (closedBall 0 1)
  /-- The surface `a` runs over the bottom of the tube on this disc. -/
  apply_disc : ∀ z ∈ closedBall (0 : ℂ) 1, a (disc z) = tube (z, 0)
  /-- The surface `a` does not meet the tube elsewhere. -/
  mem_disc : ∀ x, a x ∈ tube '' (closedBall 0 1 ×ˢ Icc 0 1) → x ∈ disc '' closedBall 0 1
  /-- The disc that is cut out of the sphere. -/
  cap : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- This disc is continuous. -/
  continuousOn_cap : ContinuousOn cap (closedBall 0 1)
  /-- The sphere runs over the top of the tube on this disc. -/
  apply_cap : ∀ z ∈ closedBall (0 : ℂ) 1, k (cap z) = tube (z, 1)
  /-- The sphere does not meet the tube elsewhere. -/
  mem_cap : ∀ x, k x ∈ tube '' (closedBall 0 1 ×ˢ Icc 0 1) → x ∈ cap '' closedBall 0 1
  /-- The arc of the surface `c`. -/
  arc : ℝ → B
  /-- The arc is continuous. -/
  continuousOn_arc : ContinuousOn arc (Icc 0 1)
  /-- The surface `c` runs along the core of the tube on the arc. -/
  apply_arc : ∀ t ∈ Icc (0 : ℝ) 1, c (arc t) = tube (0, t)
  /-- The surface `c` does not meet the tube elsewhere. -/
  mem_arc : ∀ x, c x ∈ tube '' (closedBall 0 1 ×ˢ Icc 0 1) → x ∈ arc '' Icc 0 1
  /-- The sphere without the open disc, as a closed disc. -/
  rest : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- This closed disc is continuous. -/
  continuousOn_rest : ContinuousOn rest (closedBall 0 1)
  /-- This closed disc is embedded. -/
  injOn_rest : InjOn rest (closedBall 0 1)
  /-- It is the sphere without the open disc. -/
  image_rest : rest '' closedBall 0 1 = (cap '' ball 0 1)ᶜ
  /-- Outside the disc the new surface is the surface `a`. -/
  eq_of_notMem : ∀ x ∉ disc '' ball 0 1, f x = a x
  /-- On the outer half of the disc the new surface runs over the side of the tube. -/
  apply_side : ∀ u : ℂ, ‖u‖ = 1 → ∀ t ∈ Icc (0 : ℝ) 1, f (disc ((1 - t / 2 : ℝ) * u)) = tube (u, t)
  /-- On the inner half of the disc it runs over the rest of the sphere. -/
  apply_half : ∀ z ∈ closedBall (0 : ℂ) 1, f (disc (z / 2)) = k (rest z)

/-- The surface `f` arises from the surface `a` by **tubing into the sphere** `k` along some arc in
the 4-manifold: `f` consists of `a` without a disc, `k` without a disc and a tube round the arc.

See more: standard textbooks
Convention: the arc is the image of a map of the unit interval; the rest as for a tubing along an arc of a surface. -/
def IsTubedDisc (a : C(A, M)) (k : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M)) (f : C(A, M)) :
    Prop :=
  ∃ c : C(unitInterval, M), Nonempty (Tubing a c k f)

end Published3
