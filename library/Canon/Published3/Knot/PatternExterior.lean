/-
Thickened patterns in the solid torus, and their exteriors.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Thickened patterns in the solid torus

A pattern is a knot in the solid torus `S¹ × D²`.  A satellite of a companion knot with this pattern
is the image of the pattern in a tube of the companion, and its exterior is obtained by gluing the
exterior of the pattern to the exterior of the companion.  Here the pattern is given together with a
tube around it.

The solid torus is the subset `‖w‖ ≤ 1` of `S¹ × ℂ`.

## Main definitions

* `Published3.IsPatternTube e`: the map `e` is a thickened pattern.
* `Published3.patternExterior e`: the exterior of the pattern in the solid torus.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The map `e` of `S¹ × ℂ` into itself is a **thickened pattern**: a smooth embedding onto an open
subset of the interior of the solid torus `S¹ × D²`.  The pattern is the knot `z ↦ e (z, 0)` in the
solid torus, and the image of `e` is an open tubular neighbourhood of it.

Every knot in the interior of the solid torus may be the pattern, also one that lies in a ball or
that is isotopic to the core `S¹ × {0}`.

See more: purcell-hyperbolic-knot-theory p.163
See more: motegi-takata-slope-graph-knots p.7
Convention: the solid torus is the part `‖w‖ ≤ 1` of `S¹ × ℂ`; the tube is parametrised by the whole of `S¹ × ℂ`, and the closed tubular neighbourhood of the sources is the image of its part `‖w‖ ≤ 1`. -/
structure IsPatternTube (e : Circle × ℂ → Circle × ℂ) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ e
  /-- It is a homeomorphism onto an open subset. -/
  isOpenEmbedding : Topology.IsOpenEmbedding e
  /-- Its differentials are injective. -/
  injective_mfderiv :
    ∀ p, Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) e p)
  /-- Its values lie in the interior of the solid torus. -/
  norm_lt_one : ∀ p, ‖(e p).2‖ < 1

/-- The **exterior of a pattern** in the solid torus `S¹ × D²`, for the thickened pattern `e`: the
solid torus without the open tube around the pattern that is the image of the points `(z, w)` with
`‖w‖ < 1`.  Its boundary consists of the boundary torus of the solid torus and the boundary torus of
the tube.

See more: motegi-takata-slope-graph-knots p.7
See more: kalfagianni-tran-knot-cabling p.4
Convention: the solid torus is the part `‖w‖ ≤ 1` of `S¹ × ℂ`; the pattern is any knot in it, a torus knot in the sources, where the exterior is a cable space. -/
def patternExterior (e : Circle × ℂ → Circle × ℂ) : Set (Circle × ℂ) :=
  {p | ‖p.2‖ ≤ 1} \ e '' {p | ‖p.2‖ < 1}

end Published3
