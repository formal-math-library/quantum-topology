/-
Cutting a three-manifold along two-spheres and closing the part that is kept with balls.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Capping off the part of a three-manifold that is kept

In a Ricci flow with surgery a three-manifold `M` is cut along the middle spheres of disjoint
necks, a part `K` of it is kept, and a ball is glued to `K` along each of these spheres.

* `Published5.RicciSurgery.IsCapped ρ e φ c`: the manifold `N` is obtained in this way from the
  part `K` of `M` and contains it by the map `φ : K → N`, for the necks `e i` and the balls `c i`.

A neck is given by coordinates `e i` with values in the shell `1 / ρ < |y| < ρ` of `ℝ³`. This is
the product of the two-sphere and an interval, with the position `log |y|` on the interval; the
middle sphere is `|y| = 1`, and the outer half `1 < |y|` is kept. The glued ball fills the hole of
the shell: its coordinates `c i` have values in the ball `|y| < ρ` and extend those of the outer
half.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Published5.RicciSurgery

/-- The three-manifold `N` is obtained from the open part `K` of the three-manifold `M` by gluing in
balls along the outer halves of necks.

* The necks are pairwise disjoint open subsets of `M` with smooth coordinates `e i` onto the shell
  `1 / ρ < |y| < ρ` of `ℝ³`; the part of a neck that lies in `K` is its outer half `1 < |y|`, and
  the boundary of `K` in `M` is the union of the middle spheres `|y| = 1`.
* `φ` is a diffeomorphism of `K` onto an open subset of `N`.
* The balls are open subsets of `N` with smooth coordinates `c i` onto the ball `|y| < ρ`; on the
  outer half of the neck `e i` the coordinates `c i` after `φ` are those of the neck, and the points
  of `N` outside the image of `K` are those with `|y| ≤ 1` in the balls.

See more: Morgan, Tian (2007), Ricci Flow and the Poincaré Conjecture, 13.1
See more: Perelman (2003), Ricci flow with surgery on three-manifolds, 4.4
Convention: a neck is parametrised by a shell of ℝ³ in place of the product of S² and an interval, and its outer half |y| > 1 is the side that is kept; a sphere both of whose sides are kept needs two necks. -/
structure IsCapped {M N ι : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N]
    (ρ : ℝ) (e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    {K : TopologicalSpace.Opens M} (φ : K → N)
    (c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The shell is not empty. -/
  one_lt : 1 < ρ
  /-- The coordinates of the necks are smooth. -/
  neck_mem (i : ι) : e i ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  /-- Each neck is a shell. -/
  neck_target (i : ι) : (e i).target = ball 0 ρ \ closedBall 0 ρ⁻¹
  /-- The necks are disjoint. -/
  neck_disjoint : Pairwise fun i j => Disjoint (e i).source (e j).source
  /-- The outer half of a neck is the part that is kept. -/
  neck_inter (i : ι) : ∀ x ∈ (e i).source, x ∈ K ↔ 1 < ‖e i x‖
  /-- The part that is kept ends at the middle spheres. -/
  frontier_eq : frontier (K : Set M) = ⋃ i, (e i).source ∩ e i ⁻¹' sphere 0 1
  /-- The part that is kept is not changed, … -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ
  /-- … and no two of its points are identified. -/
  injective : Function.Injective φ
  /-- The coordinates of the glued balls are smooth. -/
  cap_mem (i : ι) : c i ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N
  /-- The pieces that are glued in are balls. -/
  cap_target (i : ι) : (c i).target = ball 0 ρ
  /-- A ball is glued in along the outer half of its neck, in the coordinates of the neck. -/
  cap_eq (i : ι) (x : K) : (x : M) ∈ (e i).source → φ x ∈ (c i).source ∧ c i (φ x) = e i x
  /-- The new points are those with `|y| ≤ 1` in the balls. -/
  compl_range : (range φ)ᶜ = ⋃ i, (c i).source ∩ c i ⁻¹' closedBall 0 1

end Published5.RicciSurgery
