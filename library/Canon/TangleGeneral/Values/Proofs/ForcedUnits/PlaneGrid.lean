import Canon.Tangle.Higher.Point
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.PlaneCurve
import Canon.TangleGeneral.Values.Proofs.Plane

/-!
# Intervals of a plane inside a box

Families of intervals in the last two of `j + 2` directions extend to the level read by the plane
by standard intervals.  The intervals selected by a face of the plane are those of the plane and
the earlier ones again.

## Main definitions

* `TangleGeneral.Values.gridIntervals`: the extended intervals.
* `TangleGeneral.Values.PlanePath.IsClear`: the conditions on a path over plane intervals.

## Main results

* `TangleGeneral.Values.selectedIntervals_plane`: the intervals of the plane are kept.
-/

open CategoryTheory Simplicial HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Values

variable {l : ℕ} {K K' : Fin 2 → SimplexCategory}

/-- The intervals at the level of a plane index. -/
def gridIntervals (D : ∀ r, IntSimplex (K r).len l) :
    ∀ (j : ℕ) (i : Fin (j + 2)), IntSimplex ((planeIndex j).obj K i).len l
  | 0 => D
  | j + 1 => Fin.cases (motive := fun i ↦ IntSimplex ((planeIndex (j + 1)).obj K i).len l)
      (standardIntervals 1 l) (gridIntervals D j)

/-- The intervals selected by a map of plane indices. -/
def selectedIntervals (D : ∀ r, IntSimplex (K r).len l) (j : ℕ) (θ : K' ⟶ K) (i : Fin (j + 2)) :
    IntSimplex ((planeIndex j).obj K' i).len l :=
  (gridIntervals D j i).reindex ((planeIndex j).map θ i).toOrderHom

variable (D : ∀ r, IntSimplex (K r).len l) (θ : K' ⟶ K)

/-- The intervals of the plane are kept. -/
theorem selectedIntervals_plane : ∀ (j : ℕ) (i : Fin (j + 2)) (r : Fin 2), (i : ℕ) = j + r →
    ((selectedIntervals D j θ i).a 0 = (D r).a ((θ r).toOrderHom 0) ∧
      (selectedIntervals D j θ i).b (Fin.last _) = (D r).b ((θ r).toOrderHom (Fin.last _))) ∧
      ∀ y, ∃ x, (selectedIntervals D j θ i).a y = (D r).a ((θ r).toOrderHom x) ∧
        (selectedIntervals D j θ i).b y = (D r).b ((θ r).toOrderHom x)
  | 0, i, r, h => by
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    exact ⟨⟨rfl, rfl⟩, fun y ↦ ⟨y, rfl, rfl⟩⟩
  | j + 1, i, r, h => by
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact selectedIntervals_plane j i r (by simp at h; omega)

namespace PlanePath

variable (P : PlanePath l)

/-- A path is clear of selected plane intervals: in their box it lies over none of the first
direction and is timed over those of the second. -/
structure IsClear : Prop where
  /-- No point of the box lies over an interval of the space direction. -/
  avoid : ∀ τ (s : ExtSimplex l),
    ((D 0).a ((θ 0).toOrderHom 0) s < (P.point (τ, s.1)).1 ∧
      (P.point (τ, s.1)).1 < (D 0).b ((θ 0).toOrderHom (Fin.last _)) s) →
    ((D 1).a ((θ 1).toOrderHom 0) s < (P.point (τ, s.1)).2 ∧
      (P.point (τ, s.1)).2 < (D 1).b ((θ 1).toOrderHom (Fin.last _)) s) →
    ∀ x, (D 0).a ((θ 0).toOrderHom x) s ≤ (P.point (τ, s.1)).1 →
      (D 0).b ((θ 0).toOrderHom x) s < (P.point (τ, s.1)).1
  /-- Over an interval of the time the time moves. -/
  transverse : ∀ τ (s : ExtSimplex l),
    ((D 0).a ((θ 0).toOrderHom 0) s < (P.point (τ, s.1)).1 ∧
      (P.point (τ, s.1)).1 < (D 0).b ((θ 0).toOrderHom (Fin.last _)) s) →
    ∀ x, (D 1).a ((θ 1).toOrderHom x) s ≤ (P.point (τ, s.1)).2 →
      (P.point (τ, s.1)).2 ≤ (D 1).b ((θ 1).toOrderHom x) s → (P.velocity (τ, s.1)).2 ≠ 0

end PlanePath

end TangleGeneral.Values

end
