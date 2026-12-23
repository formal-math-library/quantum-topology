import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# String links in the cylinder over a region of the plane

A string link is a family of disjoint arcs that climb from the bottom to the top of a cylinder, each
to the point above the one at which it starts. On their way they may be knotted and linked and may
go up and down. The cylinder stands over a region of the plane, for instance a disc, an annulus or
the whole plane.

## Main definitions

* `Published3.IsCylinderStringLink C p L`: the curves `L i` form a string link in `C × [0, 1]` over
  the points `p i`.
-/

open Set
open scoped ContDiff

namespace Published3

variable {ι : Type*}

/-- The curves `L i`, with parameters from `0` to `1`, form a **string link** over the points `p i`
in the cylinder `C × [0, 1]` over the region `C` of the plane: they are disjoint, smooth and regular
arcs without self-intersections, the `i`-th oriented from `(p i, 0)` at the bottom to `(p i, 1)` at
the top, which otherwise stay between the bottom and the top.

See more: habiro-claspers p.38
See more: N. Habegger, X.-S. Lin, The classification of links up to link-homotopy, Section 1
Convention: the surface under the cylinder is a region of the plane; derivatives at the two ends of an arc are one-sided; the number of arcs may be infinite. -/
structure IsCylinderStringLink (C : Set ℂ) (p : ι → ℂ) (L : ι → ℝ → ℂ × ℝ) : Prop where
  /-- The arcs are smooth. -/
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (L i) (Icc 0 1)
  /-- The arcs are regular. -/
  derivWithin_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (L i) (Icc 0 1) t ≠ 0
  /-- The `i`-th arc starts at the bottom. -/
  apply_zero : ∀ i, L i 0 = (p i, 0)
  /-- It ends at the top, above its starting point. -/
  apply_one : ∀ i, L i 1 = (p i, 1)
  /-- The arcs stay over the region. -/
  mem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (L i t).1 ∈ C
  /-- Between its ends an arc meets neither the bottom nor the top. -/
  height_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (L i t).2 ∈ Ioo (0 : ℝ) 1
  /-- The arcs meet neither each other nor themselves. -/
  injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, L i s = L j t → i = j ∧ s = t

end Published3
