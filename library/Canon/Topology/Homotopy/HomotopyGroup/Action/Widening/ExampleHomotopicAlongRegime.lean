import Canon.Topology.Homotopy.HomotopyGroup.Action
import Mathlib.Topology.Connected.TotallyDisconnected

universe u v

namespace ContinuousMap.HomotopicAlong.Regime

/-- At the basepoint: for `A = {x₀}` the relation holds exactly when some homotopy `h`
from `f` to `g` has `h (t, x₀) = a t` at every time `t`, for a loop `a` of class `α`. Then `h`
starts at `f` and `x₀` traces `a`. No hypothesis on `X` or `Y` is used,
so the equivalence holds in particular for compactly generated, path-connected spaces with
nondegenerate basepoints.
Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
theorem singleton_iff {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {y : Y} (α : FundamentalGroup.Concat Y y) (x₀ : X) (f g : C(X, Y)) :
    HomotopicAlong α {x₀} f g ↔
      ∃ (h : f.Homotopy g) (a : Path y y),
        FundamentalGroup.Concat.mk a = α ∧ ∀ t : unitInterval, h (t, x₀) = a t := by
  refine exists_congr fun h => exists_congr fun a => and_congr_right fun _ => ?_
  exact ⟨fun hh t => hh t x₀ rfl, fun hh t x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hh t⟩

end ContinuousMap.HomotopicAlong.Regime
