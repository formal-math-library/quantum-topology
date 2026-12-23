/-
The Bing double and the Whitehead doubles as solid tori in the solid torus.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The patterns of a Bing–Whitehead decomposition

The solid torus is `S¹ × D²`, where `D²` is the closed unit disc of `ℂ`, with the angle `2 π t` on
the circle.  Its Bing double consists of two solid tori in it, each of which reaches around half of
the circle and is clasped with the other one at both ends.  Its Whitehead double is one solid torus
that reaches once around the circle and is clasped with itself.

All these solid tori are neighbourhoods of the boundary of a flat rectangle, one side of which runs
along the circle.  The plane of the second rectangle of the Bing double is perpendicular to that of
the first one, and the plane of the rectangle of the Whitehead double makes a quarter turn while it
goes around the circle.

## Main definitions

* `Published3.BingWhitehead.bingTorus j`: the two solid tori of the Bing double.
* `Published3.BingWhitehead.whiteheadTorus b`: the Whitehead double with the clasp of the sign `b`.
* `Published3.BingWhitehead.ramifiedBing n`: the solid tori of the `n`-fold ramified Bing double.
* `Published3.BingWhitehead.ramifiedWhitehead σ`: the ramified Whitehead double.
-/

noncomputable section

namespace Published3.BingWhitehead

open Metric Real

/-- The points `(w, t)` of `ℂ × ℝ` near the boundary of the rectangle `|Re w| ≤ 1 / 4`,
`|t - c| ≤ h + 1 / 16` in the plane `Im w = 0`. The boundaries of the rectangles `|Re w| ≤ r`,
`|t - c| ≤ h + r / 4` are the level sets of a function of the point `(Re w, t)`, and the points
are those where the value `r` of this function and the number `Im w` satisfy
`(r - 1 / 4)² + (Im w)² ≤ (1 / 16)²`. -/
def ring (c h : ℝ) : Set (ℂ × ℝ) :=
  {x | (max |x.1.re| (4 * (|x.2 - c| - h)) - 1 / 4) ^ 2 + x.1.im ^ 2 ≤ (1 / 16) ^ 2}

/-- The two solid tori of the **Bing double** of the solid torus `S¹ × D²`. The first is a
neighbourhood of the boundary of a rectangle in the plane where the coordinate `w` of the disc `D²`
is real, over the interval `[-1 / 16, 9 / 16]` of the coordinate `t` of the circle. The second is
the image of the first under the half turn `t ↦ t + 1 / 2` along the circle with the quarter turn
`w ↦ i w` of the disc. Each of them passes twice through the rectangle of the other one. Together
with a meridian of the solid torus their cores form the Borromean rings.

See more: Ancel and Starbird, The shrinkability of Bing–Whitehead decompositions
See more: habiro-claspers p.57
See more: standard textbooks
Convention: the point with the angle `2 π t` on the circle and the coordinate `w` in the disc is `(exp (2 π i t), w)`. -/
def bingTorus (j : Fin 2) : Set (Circle × closedBall (0 : ℂ) 1) :=
  {x | ∃ t : ℝ, x.1 = Circle.exp (2 * π * t) ∧
    ((-Complex.I) ^ (j : ℕ) * x.2, t) ∈ ring (1 / 4 + j / 2) (1 / 4)}

/-- The **Whitehead double** of the solid torus `S¹ × D²`, untwisted, with a positive clasp for
`b = true` and a negative clasp for `b = false`. It is a neighbourhood of the boundary of a long
rectangle over the interval `[-1 / 16, 17 / 16]` of the coordinate `t` of the circle, whose plane
makes a quarter turn of the disc while `t` grows by `1`: to the left for `b = true` and to the
right for `b = false`. So the ends of the rectangle are perpendicular to each other where they meet,
and they are clasped.

See more: Ancel and Starbird, The shrinkability of Bing–Whitehead decompositions
See more: oss-concordance-homomorphisms-knot p.40
See more: standard textbooks
Convention: signs of crossings are meant for the orientation by the coordinates `t`, `Re w`, `Im w` in this order; the point with the angle `2 π t` on the circle and the coordinate `w` in the disc is `(exp (2 π i t), w)`. -/
def whiteheadTorus (b : Bool) : Set (Circle × closedBall (0 : ℂ) 1) :=
  {x | ∃ t : ℝ, x.1 = Circle.exp (2 * π * t) ∧
    ((Circle.exp ((if b then -1 else 1) * (π / 2 * t)) : ℂ) * x.2, t) ∈ ring (1 / 2) (1 / 2)}

/-- The copy of a subset `S` of the solid torus in the `j`-th of `n` parallel solid tori `S¹ × D_j`,
where `D_j` is the disc with the centre `(2 j + 1) / n - 1` and the radius `1 / (2 n)`. -/
def parallelCopy (n : ℕ) (j : Fin n) (S : Set (Circle × closedBall (0 : ℂ) 1)) :
    Set (Circle × closedBall (0 : ℂ) 1) :=
  {x | ∃ y ∈ S, x.1 = y.1 ∧ (x.2 : ℂ) = (2 * j + 1) / n - 1 + y.2 / (2 * n)}

/-- The `2 n` solid tori of the **`n`-fold ramified Bing double** of the solid torus `S¹ × D²`: the
two solid tori of the Bing double in each of `n` parallel copies `S¹ × D_j` of the solid torus,
where the `D_j` are disjoint discs in `D²`.

See more: standard textbooks -/
def ramifiedBing (n : ℕ) (i : Fin n × Fin 2) : Set (Circle × closedBall (0 : ℂ) 1) :=
  parallelCopy n i.1 (bingTorus i.2)

/-- The `n` solid tori of a **ramified Whitehead double** of the solid torus `S¹ × D²`: the
Whitehead double with the clasp of the sign `σ j` in the `j`-th of `n` parallel copies `S¹ × D_j` of
the solid torus, where the `D_j` are disjoint discs in `D²`.

See more: standard textbooks -/
def ramifiedWhitehead {n : ℕ} (σ : Fin n → Bool) (j : Fin n) :
    Set (Circle × closedBall (0 : ℂ) 1) :=
  parallelCopy n j (whiteheadTorus (σ j))

end Published3.BingWhitehead

end
