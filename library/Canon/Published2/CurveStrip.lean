/-
Parametrised regular neighbourhoods of simple closed curves on a surface.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Strips along curves

A simple closed curve on a surface has a regular neighbourhood that is an annulus or a Möbius band.
Both are quotients of the strip `ℝ × [-1, 1]`: of the annulus by the translation
`(x, y) ↦ (x + 1, y)`, of the Möbius band by the glide reflection `(x, y) ↦ (x + 1, -y)`.

## Main definitions

* `Published2.CurveStrip S`: the parametrised regular neighbourhoods of curves on the surface `S`.
* `Published2.CurveStrip.core`: the core curve of such a neighbourhood.
-/

namespace Published2

/-- A *strip along a curve* on the surface `S`, that is, a regular neighbourhood of a simple closed
curve with a parametrisation.  It is a local homeomorphism from the plane to `S` that does not
change under the transformation `(x, y) ↦ (x + 1, ε y)` of the plane, where the sign `ε` is `1` or
`-1`, and that identifies two points of the strip `ℝ × [-1, 1]` only if a power of this
transformation takes one to the other.  The neighbourhood is the image of this strip: an annulus for
`ε = 1` and a Möbius band for `ε = -1`.

See more: standard textbooks
Convention: beyond the closed neighbourhood the map is only a local homeomorphism; the surface is any space, without smooth structure. -/
structure CurveStrip (S : Type*) [TopologicalSpace S] where
  /-- The sign: `1` for an annulus and `-1` for a Möbius band. -/
  sign : ℤˣ
  /-- The parametrisation. -/
  toFun : ℝ × ℝ → S
  /-- The parametrisation is a local homeomorphism. -/
  isLocalHomeomorph : IsLocalHomeomorph toFun
  /-- The parametrisation is invariant under the deck transformation. -/
  map_deck : ∀ x y, toFun (x + 1, sign • y) = toFun (x, y)
  /-- Points of the closed strip are identified only by powers of the deck transformation. -/
  exists_eq_deck : ∀ x y x' y', |y| ≤ 1 → |y'| ≤ 1 → toFun (x, y) = toFun (x', y') →
    ∃ k : ℤ, x' = x + k ∧ y' = sign ^ k • y

/-- The *core* of a strip along a curve: the closed curve `x ↦ Θ (x, 0)` of period `1`, where `Θ` is
the parametrisation of the strip.

See more: standard textbooks -/
def CurveStrip.core {S : Type*} [TopologicalSpace S] (Θ : CurveStrip S) (x : ℝ) : S :=
  Θ.toFun (x, 0)

end Published2
