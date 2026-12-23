/-
Weighted bounds on the derivatives of a function near the boundary.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weighted bounds near the boundary

Near the boundary `y = 0` of a half-space the solutions of uniformly degenerate equations are
estimated with the vector fields `y ∂ₓ` and `y ∂_y`.  A function is of the weight `s` up to the
order `m` if it is `O(y^s)` and stays so under `m` of these derivatives, that is, if each
derivative loses one power of `y`.

## Main definition

* `Published3.KapustinWitten.IsEdgeBounded m s S f`: the derivatives of `f` of order `k ≤ m` are
  `O(y^(s - k))` on `S`.
-/

open scoped ContDiff

namespace Published3.KapustinWitten

open _root_.KapustinWitten

/-- The function `f` of the coordinates `(x, y)` is *bounded with the weight `y^s` up to the
order `m`* on `S`, or is a smooth element of the weighted space `y^s C₀^m`: it is smooth for
`y > 0`, and there is a constant `C` such that for every `k ≤ m` its `k`-th derivative is at most
`C y^(s - k)`.

See more: standard notion (weighted function spaces of uniformly degenerate operators)
Convention: only functions that are smooth for `y > 0` are considered; `S` is a set that is open in `y ≥ 0`, `y` is the last coordinate, and only the points with `y > 0` matter; the norm of a derivative is that of a multilinear map; one constant serves all of `S`. -/
def IsEdgeBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (s : ℝ)
    (S : Set Coord) (f : Coord → E) : Prop :=
  ContDiffOn ℝ ∞ f (S ∩ {z | 0 < z 3}) ∧
    ∃ C : ℝ, ∀ k ≤ m, ∀ z ∈ S, 0 < z 3 → ‖iteratedFDeriv ℝ k f z‖ ≤ C * z 3 ^ (s - k)

end Published3.KapustinWitten
