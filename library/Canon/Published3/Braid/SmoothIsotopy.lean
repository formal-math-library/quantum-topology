import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Smooth braids in a region of the plane and their isotopies

A braid can be seen as a motion of points in the plane that never meet; its strands are the graphs
of the motion over the time. Here the points move smoothly and stay in a region of the plane, for
instance a strip, a disc or the whole plane.

## Main definitions

* `Published3.IsSmoothBraid U P Q γ`: the points `γ i` form a smooth braid in `U` from the points `P
  i` to the points `Q i`.
* `Published3.SmoothBraidIsotopic U γ γ'`: the smooth braids `γ` and `γ'` are isotopic in `U`.
-/

open Set
open scoped ContDiff

namespace Published3

variable {ι : Type*}

/-- The moving points `γ i` form a smooth braid in the region `U` of the plane: the `i`-th point
moves smoothly from `P i`, its place at the time `0`, to `Q i`, its place at the time `1`, and at
every time in between the points are at distinct places of `U`. The braid is pure if every point
comes back to its place, `Q = P`.

See more: paris-braid-groups-artin p.4
See more: cdm-vassiliev-book p.29
Convention: the motion is defined and smooth at all real times, of which only those from 0 to 1 matter; the end points are arbitrary, the sources' case being that the `Q i` are the `P i` in another order. -/
structure IsSmoothBraid (U : Set ℂ) (P Q : ι → ℂ) (γ : ι → ℝ → ℂ) : Prop where
  /-- Every point moves smoothly. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (γ i)
  /-- The places at the time `0`. -/
  apply_zero : ∀ i, γ i 0 = P i
  /-- The places at the time `1`. -/
  apply_one : ∀ i, γ i 1 = Q i
  /-- The points never meet. -/
  injective : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun i => γ i t
  /-- The points stay in the region. -/
  mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, γ i t ∈ U

/-- The smooth braids `γ` and `γ'` are isotopic in the region `U`: they are the first and the last
member of a smooth family of smooth braids `Γ v` in `U`, for `0 ≤ v ≤ 1`, all with the same end
points.

See more: cdm-vassiliev-book p.29
See more: paris-braid-groups-artin p.4
Convention: the isotopy consists of braids; braids are compared at the times from 0 to 1 only. -/
def SmoothBraidIsotopic (U : Set ℂ) (γ γ' : ι → ℝ → ℂ) : Prop :=
  ∃ Γ : ℝ → ι → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, IsSmoothBraid U (fun i => γ i 0) (fun i => γ i 1) (Γ v)) ∧
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Γ 0 i t = γ i t ∧ Γ 1 i t = γ' i t

end Published3
