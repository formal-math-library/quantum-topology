import Canon.TopologicalFour.Skyscraper.BingWhitehead

/-!
# The design

For each finite binary word `w` let `T w` be a union of solid tori in a space `X`, where the tori of
a longer word lie inside those of its beginnings.  The words also number the intervals that occur in
the construction of the Cantor set.  The design is the part of `X × [0, 1]` that is left when the
open tori `T w` are removed from the levels in the middle third of the interval of `w`.

For the solid torus `X = S¹ × D²`, the levels are the cylinders `D² × rS¹` of the standard handle
`D² × D²`, and the design lies in this handle.

## Main definitions

* `Published3.design T`: the design in `X × [0, 1]`.
* `Published3.designEnds T`: the ends of the design, the limits of the tori.
* `Published3.handleDesign T`: the design in the standard handle.
-/

open Metric Set

namespace Published3

/-- The affine map of `[0, 1]` onto the interval of a binary word in the construction of the Cantor
set: the letters choose the lower third, for `false`, or the upper third, for `true`, of `[0, 1]`
and of the intervals chosen before. -/
noncomputable def cantorMap : List Bool → ℝ → ℝ
  | [], t => t
  | b :: w, t => ((if b then 2 else 0) + cantorMap w t) / 3

variable {X : Type*} [TopologicalSpace X]

/-- The **design** of a family of subsets `T w` of a space `X`, one for each finite binary word `w`:
the part of `X × [0, 1]` that is left when for each `w` the interior of `T w` is removed from the
levels in the open middle third of the interval of `w`.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Calegari, The 4 dimensional Poincaré conjecture, Section 4.4
Convention: for any family of subsets; in the standard construction they are unions of solid tori in the interior of the solid torus, and those of a longer word lie inside those of its beginnings. -/
def design (T : List Bool → Set X) : Set (X × ℝ) :=
  univ ×ˢ Icc 0 1 \ ⋃ w, interior (T w) ×ˢ (cantorMap w '' Ioo (1 / 3) (2 / 3))

/-- The **ends** of the design of a family of subsets `T w` of a space: the points that for each `n`
lie in a product `T w × J` for a word `w` of length `n` and its interval `J` in the construction of
the Cantor set.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Calegari, The 4 dimensional Poincaré conjecture, Section 4.4
Convention: for any family of subsets, as for the design. -/
def designEnds (T : List Bool → Set X) : Set (X × ℝ) :=
  ⋂ n, ⋃ w ∈ {w : List Bool | w.length = n}, T w ×ˢ (cantorMap w '' Icc 0 1)

/-- The **design in the standard handle** `D² × D²`, for a family of subsets of the solid torus: the
level `t` of the design is carried to the cylinder `D² × rS¹` with `r = (1 + t) / 2`, so that the
central hole, where `r < 1/2`, is not in the design.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Calegari, The 4 dimensional Poincaré conjecture, Section 4.4
Convention: a point of the solid torus consists of the point of the circle and that of the disc, a point of the handle of that of the disc and the one whose norm is the radius. -/
def handleDesign (T : List Bool → Set TopologicalFour.SolidTorus) : Set (ℂ × ℂ) :=
  (fun p => ((p.1.2 : ℂ), ((1 + p.2) / 2 : ℝ) * (p.1.1 : ℂ))) '' design T

end Published3
