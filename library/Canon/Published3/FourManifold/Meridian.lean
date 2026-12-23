import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Path

/-!
# Meridians of surfaces in a 4-manifold

A thickened surface in a 4-manifold `M` is a map `F : S × ℂ → M`: the surface is the image of
`S × {0}`, its core, and the image of `{x} × ℂ` is the normal fibre over the point `x`. A meridian
of the surface is a circle around the centre of such a fibre, small enough to bound a disc of the
fibre which meets the surface nowhere else.

## Main definitions

* `Published3.meridianLoop F x r`: the circle of radius `r` in the fibre over `x`, as a loop.
* `Published3.IsMeridianLoop F x r γ`: the based loop `γ` runs once round this circle.
* `Published3.IsMeridianCircle F X i x r`: for a family of surfaces, the circle is a meridian of the
  surface `i` in the complement of the set `X`.
-/

noncomputable section

open Complex

namespace Published3

variable {S M : Type*}

/-- The **meridian loop** of radius `r` of the thickened surface `F` over the point `x`: the circle
of radius `r` around the centre of the normal fibre over `x`, run through once, counterclockwise,
while the time `t` goes from `0` to `1`.

See more: cot-knot-concordance-whitney p.56
See more: fnop-foundations-four-manifolds p.124
Convention: the circle lies in the fibre `{x} × ℂ` of a tubular neighbourhood, and the orientation is that of `ℂ`. -/
def meridianLoop (F : S × ℂ → M) (x : S) (r t : ℝ) : M :=
  F (x, r * exp (2 * Real.pi * I * t))

/-- The loop `γ` based at the point `p` **runs once round** the circle of radius `r` in the normal
fibre over `x`: it is the meridian loop over `x`, begun at some point of the circle.

See more: standard notion (meridian of a surface in a 4-manifold)
Convention: the direction is counterclockwise in the fibre, and the speed is constant. -/
def IsMeridianLoop [TopologicalSpace M] (F : S × ℂ → M) (x : S) (r : ℝ) {p : M}
    (γ : Path p p) : Prop :=
  ∃ a : ℝ, ∀ t : unitInterval, γ t = meridianLoop F x r (a + t)

/-- For a family of thickened surfaces `F i` in `M` and a subset `X` of `M`, the circle of radius
`r` in the normal fibre over the point `x` of the surface `i` is a **meridian** of this surface in
the complement of `X`: it bounds the closed disc of radius `r` in the fibre, this disc misses `X`,
and its centre is the only point in which it meets the surfaces. In particular `x` is not a double
point.

See more: standard textbooks
See more: cot-knot-concordance-whitney p.56
Convention: the surfaces are the cores `F j (y, 0)`; each of them may meet itself and the others. -/
structure IsMeridianCircle {ι : Type*} {S : ι → Type*} (F : ∀ i, S i × ℂ → M) (X : Set M) (i : ι)
    (x : S i) (r : ℝ) : Prop where
  /-- The circle is not a point. -/
  radius_pos : 0 < r
  /-- The disc misses the set `X`. -/
  notMem : ∀ v : ℂ, ‖v‖ ≤ r → F i (x, v) ∉ X
  /-- The disc meets the surfaces in its centre only. -/
  eq_centre : ∀ v : ℂ, ‖v‖ ≤ r → ∀ (j : ι) (y : S j), F j (y, 0) = F i (x, v) →
    v = 0 ∧ (⟨j, y⟩ : Σ j, S j) = ⟨i, x⟩

end Published3

end
