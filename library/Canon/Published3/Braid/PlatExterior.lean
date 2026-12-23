/-
The exterior of the plat closure of a braid.
-/
import Canon.Lemmas.Braid.StraightenHomeo
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The exterior of a plat

A braid moves the points `0, …, n - 1` of the plane, and this motion can be extended to the whole
plane. The homeomorphism in which it ends glues two halves of the exterior of a straight plat to
the exterior of the plat closure of the braid.

## Main definitions

* `Published3.braidHomeo w`: the homeomorphism of the plane that the braid word `w` induces.
* `Published3.platExterior m r w`: the exterior of the plat closure of `w` in `ℂ × ℝ`.
-/

noncomputable section

open Braid.Straighten

namespace Published3

/-- The **homeomorphism of the plane that a braid induces**, for the braid of the word `w` on `n`
strands: it is the end of a motion of the plane that carries the points `0, …, n - 1` along the
strands of the braid. It is the composite of half twists, one for each letter of `w`, the first
letter acting first. The half twist of a letter that exchanges the strands over `i` and `i + 1`
turns the disc of radius `5 / 8` about `i + 1 / 2` by half a turn and fixes all points at distance
at least `7 / 8` from this centre.

See more: rolfsen-tutorial-braid-groups p.7
See more: paris-braid-groups-artin p.10
Convention: the strands run from top to bottom as in `Braid.geometricBraid w`, so a generator `(i, true)` gives a clockwise half turn and its inverse a counterclockwise one; the source has the isotopy class, this is one homeomorphism in it. -/
def braidHomeo {n : ℕ} (w : List (Fin (n - 1) × Bool)) : ℂ ≃ₜ ℂ where
  toFun := wordMap w w.length
  invFun := wordInv w w.length
  left_inv := wordInv_wordMap w _
  right_inv := wordMap_wordInv w _
  continuous_toFun := (continuous_wordMap_prod w).comp (.prodMk_right _)
  continuous_invFun := (continuous_wordInv_prod w).comp (.prodMk_right _)

/-- The straight plat with `m` open strands, the vertical lines over `0, …, m - 1`, and `r` closed
ones in the plane of the picture: the closed strand number `i` consists of the vertical segments
over `m + 2 i` and `m + 2 i + 1` between the levels `-1` and `1` and of half circles that join
their ends. -/
def straightPlat (m r : ℕ) : Set (ℂ × ℝ) :=
  {q | (∃ k : Fin m, q.1 = (k : ℕ)) ∨ ∃ i : Fin r, q.1.im = 0 ∧
    (q.1.re - (m + 2 * i + 1 / 2)) ^ 2 + max 0 (|q.2| - 1) ^ 2 = (1 / 2) ^ 2}

/-- The exterior of the straight plat: the points of space at distance at least `1 / 8` from it. -/
def straightExterior (m r : ℕ) : Set (ℂ × ℝ) :=
  {q | ∀ p ∈ straightPlat m r, 1 / 8 ≤ dist (WithLp.toLp 2 q) (WithLp.toLp 2 p)}

/-- The **exterior of the plat closure** of the braid word `w` on `m + 2 r` strands, the complement
of an open tube around it in the space `ℂ × ℝ` with the height as last coordinate. At both ends of
the braid the `2 r` strands on the right are joined in neighbouring pairs by arcs, and the `m`
strands on the left go on vertically. Below the height `0` the exterior is that of the straight
plat. Above the height `0` it is the image of the exterior of the straight plat under the
homeomorphism of the plane that the braid induces.

See more: bigelow-homological-definition-jones p.3
See more: aharonov-jones-landau p.8
Convention: the complement in space of an open tube about the plat closure; with `m = 0` all strands are joined, as in the sources. The word is read from top to bottom; the braid is not drawn, its homeomorphism glues the two halves of the exterior of the straight plat at the height `0`. -/
def platExterior (m r : ℕ) (w : List (Fin (m + 2 * r - 1) × Bool)) : Set (ℂ × ℝ) :=
  {q | (q.2 ≤ 0 → q ∈ straightExterior m r) ∧
    (0 < q.2 → ((braidHomeo w).symm q.1, q.2) ∈ straightExterior m r)}

end Published3
