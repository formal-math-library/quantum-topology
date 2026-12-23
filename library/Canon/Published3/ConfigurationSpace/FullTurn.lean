/-
The full twist of two neighbouring points as a loop of configurations.
-/
import Canon.Braid.PlaneConfiguration

/-!
# The full twist of two neighbouring points

* `Published3.ConfigurationSpace.fullTurn j`: the loop of ordered configurations of points of the
  plane, based at `(1, 2, …, n)`, in which two neighbouring points make a full turn.
-/

open Braid unitInterval

namespace Published3.ConfigurationSpace

/-- The **full twist** of two neighbouring points, a loop of ordered configurations of `n` points of
the plane that starts at `(1, 2, …, n)`: the points `j + 1` and `j + 2` make one full turn about
their midpoint, counterclockwise, while the other points stay.  As a braid it is the square of the
half twist `σ_{j+1}`, the generator `A_{j+1,j+2}` of the pure braid group.

See more: birman-brendle-braids-survey p.5
See more: cdm-vassiliev-book p.361
Convention: `j` counts from `0`; the turn is counterclockwise, as for the half twist `Braid.halfTwistLoop`. -/
noncomputable def fullTurn {n : ℕ} (j : Fin (n - 1)) : Path (orderedBase n) (orderedBase n) where
  toFun t := ⟨halfTwistPoints j (2 * t), halfTwistPoints_injective j (2 * t)⟩
  continuous_toFun := UnorderedConfigurationSpace.continuous_tuple fun k => by
    simp only [halfTwistPoints]
    split_ifs <;> fun_prop
  source' := Subtype.ext <| funext fun k => by
    simp only [orderedBase, halfTwistPoints, slot, Set.Icc.coe_zero, mul_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]
    split_ifs with h h' <;> [rw [h]; rw [h']; rfl] <;> push_cast <;> ring
  target' := Subtype.ext <| funext fun k => by
    have h2 : (Real.pi : ℂ) * ((2 * ((1 : I) : ℝ) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I := by
      rw [Set.Icc.coe_one]; push_cast; ring
    simp only [orderedBase, halfTwistPoints, slot, h2, Complex.exp_two_pi_mul_I]
    split_ifs with h h' <;> [rw [h]; rw [h']; rfl] <;> push_cast <;> ring

end Published3.ConfigurationSpace
