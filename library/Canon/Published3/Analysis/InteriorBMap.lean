/-
Interior b-maps between quadrants.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Interior b-maps

A manifold with corners looks like a quadrant, where some of the coordinates are nonnegative.  These
coordinates are defining functions of the boundary hypersurfaces.  An interior b-map is a smooth map
between manifolds with corners that pulls every defining function of the boundary of the target back
to the product of a positive smooth function and powers of the defining functions of the boundary of
the source.  The powers are its exponents.  The b-maps are the maps along which conormal and
polyhomogeneous functions can be pulled back.

## Main definition

* `Published3.IsInteriorBMap B B' e S F`: the map `F` is an interior b-map with the exponents `e` on
  the part `S` of a quadrant.
-/

open scoped ContDiff

namespace Published3

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The map `F` is an **interior b-map with the exponents `e`** on `S`, which is open in the
quadrant where `z i ≥ 0` for all `i ∈ B`. The target is the quadrant where `w j ≥ 0` for all
`j ∈ B'`. The map is smooth on `S`, up to the boundary, and for every `j ∈ B'` there is a positive
smooth function `a` on `S` such that the coordinate `j` of `F` is `a` times the product of the
powers `z i ^ e i j` over all `i ∈ B`.

So `F` takes values in the quadrant, and interior points go to interior points. A boundary point
`z i = 0` goes to a boundary point `w j = 0` when `e i j ≥ 1`.

See more: standard notion (R. B. Melrose, Differential analysis on manifolds with corners, b-maps)
Convention: in coordinates; a coordinate has one exponent on all of `S`, though the part of `S` where it vanishes may have several components. -/
def IsInteriorBMap (B : Finset ι) (B' : Finset κ) (e : ι → κ → ℕ) (S : Set (ι → ℝ))
    (F : (ι → ℝ) → κ → ℝ) : Prop :=
  (∃ U : Set (ι → ℝ), IsOpen U ∧ S = U ∩ {z | ∀ i ∈ B, 0 ≤ z i}) ∧
  ContDiffOn ℝ ∞ F S ∧
  ∀ j ∈ B', ∃ a : (ι → ℝ) → ℝ, ContDiffOn ℝ ∞ a S ∧
    ∀ z ∈ S, 0 < a z ∧ F z j = a z * ∏ i ∈ B, z i ^ e i j

end Published3
