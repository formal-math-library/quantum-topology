/-
Maps between manifolds glued along collars.
-/
import Canon.Lemmas.Links2.CollarGluing.Basic

/-!
# Maps of manifolds glued along collars

Gluing along collars is functorial.  A map `f` of the first pieces and a map `f'` of the second
pieces that preserve the collars near the common piece fit together to a map `f ∪ f'` of the glued
manifolds.  It is smooth when `f` and `f'` are; for diffeomorphisms see
`Published2.CollarGluing.congr`.

## Main definitions

* `Published2.CollarGluing.PreservesCollars c d f f' g`: the maps `f` and `f'` preserve the collars.
* `Published2.CollarGluing.map h`: the map `f ∪ f'` of the glued manifolds.
-/

open Topology Manifold
open scoped ContDiff

namespace Published2.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {Z Z' W : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace Z'] [ChartedSpace H Z'] [IsManifold I ∞ Z']
  [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J ∞ W]

/-- Two maps `f : X → Z` and `f' : X' → Z'` **preserve the collars** of the gluing data `c` of
`X ∪_Y X'` and `d` of `Z ∪_W Z'`, with the map `g : Y → W` on the common pieces, when close to the
common piece the point `(t, y)` of the collar of `X` goes to the point `(t, g y)` of the collar of
`Z`, and likewise for the collars of `X'` and `Z'`.

See more: haioun-wrt-boundary-crane-yetter p.22
Convention: the condition is asked only for the points of the collars close to the common piece. -/
structure PreservesCollars (c : CollarGluing I J X X' Y) (d : CollarGluing I J Z Z' W)
    (f : X → Z) (f' : X' → Z') (g : Y → W) : Prop where
  left (y : Y) : ∀ᶠ p in 𝓝 ((0 : EuclideanHalfSpace 1), y), f (c.left p) = d.left (p.1, g p.2)
  right (y : Y) : ∀ᶠ p in 𝓝 ((0 : EuclideanHalfSpace 1), y), f' (c.right p) = d.right (p.1, g p.2)

/-- The map `f ∪ f'` from `X ∪_Y X'` to `Z ∪_W Z'` **glued from two maps `f` and `f'` that preserve
the collars**: it is `f` on `X` and `f'` on `X'`.

See more: haioun-wrt-boundary-crane-yetter p.22 -/
def map {c : CollarGluing I J X X' Y} {d : CollarGluing I J Z Z' W} {f : X → Z} {f' : X' → Z'}
    {g : Y → W} (h : PreservesCollars c d f f' g) : c.Space → d.Space :=
  GluedSpace.desc (fun x => d.inl (f x)) (fun x => d.inr (f' x)) fun y => by
    rw [(h.left y).self_of_nhds, (h.right y).self_of_nhds, d.inl_left_zero]

end Published2.CollarGluing
