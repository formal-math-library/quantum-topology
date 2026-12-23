/-
The diffeomorphisms by which a manifold absorbs a collar attached to its boundary.
-/
import Canon.Lemmas.Links2.CollarGluing.Basic
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Collaring diffeomorphisms

Let a cylinder `Y × [0, 1]` be attached along its bottom `Y × {0}` to a manifold `W` of which `Y`
is a face.  The result is diffeomorphic to `W`.  Together with a collar of `Y` in `W` the cylinder
is a bicollar of `Y`, and there are diffeomorphisms that only move the points of the bicollar, along
its fibres.

## Main definitions

* `Published2.CollarGluing.Collaring`: the diffeomorphisms of this kind.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {W Z Y : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

/-- A **collaring diffeomorphism** `W ∪ (Y × [0, 1]) → W`.  The gluing data `c` attach a cylinder
over `Y` along its bottom to the manifold `W`, so that the fibres of the cylinder continue those of
the collar of `Y` in `W`; the union of the cylinder and the collar is a bicollar of `Y`.  The
diffeomorphism is the identity outside the bicollar and preserves the fibres of the bicollar.

See more: morrison-walker-blob-complex p.16
Convention: in the category of smooth manifolds (the source allows any category of manifolds and calls its isomorphisms homeomorphisms). -/
structure Collaring (c : CollarGluing I J W Z Y) where
  /-- The manifold `Z` that is attached to `W` is a cylinder over `Y`. -/
  cylinder : (Icc (0 : ℝ) 1 × Y) ≃ₘ^∞⟮(𝓡∂ 1).prod J, I⟯ Z
  /-- It is attached along its bottom, by a collar that preserves its fibres. -/
  exists_right_eq : ∀ t y, ∃ s, c.right (t, y) = cylinder (s, y) ∧ (t = 0 → s = 0)
  /-- The diffeomorphism from `W ∪ (Y × [0, 1])` to `W`. -/
  toDiffeomorph : c.Space ≃ₘ^∞⟮I, I⟯ W
  /-- It is the identity outside the bicollar. -/
  apply_inl : ∀ w ∉ range c.left, toDiffeomorph (c.inl w) = w
  /-- It maps the fibre of the bicollar over a point `y` of `Y` to the fibre of the collar of `W`
  over `y`. -/
  mapsTo_fibre : ∀ y, MapsTo toDiffeomorph
    (range (fun t => c.inl (c.left (t, y))) ∪ range fun s => c.inr (cylinder (s, y)))
    (range fun t => c.left (t, y))

end Published2.CollarGluing
