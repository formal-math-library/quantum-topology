import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.TangleGeneral.Continuous.Proofs.ChartBound

/-!
# Walled families of bordisms

A grid in `e` directions of space has an open region of points inside its box and off all of its
intervals.  A family of bordisms which needs only `e` space coordinates and lies in this region is
walled by the grid: it is a family of tangles of its dimension in `ℝ^e` times the coordinates of
time, seen as a family of bordisms, so the moves of framed functions apply to it.

## Main definitions

* `TangleGeneral.Continuous.gapRegion J`: inside the box of `J` and off its intervals.
* `TangleGeneral.Continuous.wallRegion n J`: the points above it with times.
* `TangleGeneral.Continuous.IsWalled J σ`: the walled families.

## Main results

* `TangleGeneral.Continuous.IsWalled.of_zero`: families without further coordinates off the
  intervals are walled.
* `TangleGeneral.Continuous.IsWalled.isChartBound`: walled families are bounded by `e` coordinates.
-/

open Set Canon Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open scoped Topology

noncomputable section

namespace TangleGeneral.Continuous

variable {e n m l : ℕ} {j : Fin e → ℕ} {k : Fin n → ℕ}

/-- Inside the box of a grid and off all of its intervals. -/
def gapRegion (J : IntervalGrid j l) : Set ((Fin e → ℝ) × TopologicalSimplex l) :=
  J.box ∩ {q | ∀ i t, q.1 i ∉ Icc ((J i).lo t q.2) ((J i).hi t q.2)}

/-- The region off the intervals is open. -/
theorem isOpen_gapRegion (J : IntervalGrid j l) : IsOpen (gapRegion J) := by
  refine J.isOpen_box.inter ?_
  simp only [ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun t ↦ ?_
  exact ((isClosed_le (((J i).continuous_lo t).comp continuous_snd)
      ((continuous_apply i).comp continuous_fst)).inter
    (isClosed_le ((continuous_apply i).comp continuous_fst)
      (((J i).continuous_hi t).comp continuous_snd))).isOpen_compl

/-- The space coordinates and the parameter of a point. -/
def spacePoint (e : ℕ) (p : Point n l) : (Fin e → ℝ) × TopologicalSimplex l :=
  ((projLinear n e p.1).1, p.2)

/-- The points, in the first coordinates and the times, above the region off the intervals. -/
def wallRegion (n : ℕ) (J : IntervalGrid j l) :
    Set (((Fin e → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :=
  (fun q ↦ (q.1.1, q.2)) ⁻¹' gapRegion J

/-- The region of the walls is open. -/
theorem isOpen_wallRegion (n : ℕ) (J : IntervalGrid j l) : IsOpen (wallRegion n J) :=
  (isOpen_gapRegion J).preimage (by fun_prop)

/-- A family needing `e` space coordinates which lies off the intervals of the grid of space. -/
structure IsWalled (J : IntervalGrid j l) (σ : BordismFamily n m k l) : Prop where
  zero : ∀ p ∈ σ.total, ∀ i, e ≤ i → p.1.1 i = 0
  part : ∀ β, IsFibrewiseSubmanifold n (inclPoint e ⁻¹' σ.part β)
  total : IsFibrewiseSubmanifold n (inclPoint e ⁻¹' σ.total)
  mem_region : ∀ p ∈ σ.total, (projLinear n e p.1, p.2) ∈ wallRegion n J

variable {J : IntervalGrid j l} {σ : BordismFamily n m k l}

/-- A walled family is bounded by `e` coordinates. -/
theorem IsWalled.isChartBound (h : IsWalled J σ) : IsChartBound σ e :=
  ⟨h.zero, h.part, h.total⟩

/-- A family without coordinates beyond the first `e` in the region of the walls is walled. -/
theorem IsWalled.of_zero (h : ∀ p ∈ σ.total, ∀ i, e ≤ i → p.1.1 i = 0)
    (hr : ∀ p ∈ σ.total, (projLinear n e p.1, p.2) ∈ wallRegion n J) : IsWalled J σ :=
  ⟨h, (isChartBound_of_zero σ h).part,
    (isChartBound_of_zero σ h).total, hr⟩

/-- The space coordinates of a walled family are off the intervals. -/
theorem IsWalled.spacePoint_mem (h : IsWalled J σ) {p : Point n l} (hp : p ∈ σ.total) :
    spacePoint e p ∈ gapRegion J :=
  h.mem_region p hp

end TangleGeneral.Continuous
