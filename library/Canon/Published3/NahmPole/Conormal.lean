/-
Functions that are conormal at the boundary of a half space.
-/
import Canon.Gauge.NahmPole.Polyhomogeneous

/-!
# Conormal functions

In coordinates `(x, y)` with `y ≥ 0` a function is conormal of order `a` at `y = 0` when it is
smooth where `y > 0` and is `O(y^a)` near the boundary, together with all its derivatives along the
vector fields `y ∂_y` and `∂ₓ`, which are tangent to the boundary.  If the bounds are asked only of
the derivatives of order at most `k`, the conormal regularity is of finite order.

## Main definition

* `Published3.IsConormalOn k a S f`: `f` is conormal of order `a` on `S`, with `k` derivatives.
-/

open Set Filter KapustinWitten
open scoped ContDiff Topology

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function `f` of the coordinates `(x, y)`, with values in a real normed space, is
**conormal of order `a`** at `y = 0` on the set `S`, which is open in `y ≥ 0`, **with `k`
derivatives**: it is smooth where `y > 0`, and every derivative of `f` along at most `k` of the
vector fields `y ∂_y` and `∂ₓ`, `f` itself included, is `O(y^a)` near each boundary point of `S`.
For `k = ∞` this is conormality of order `a`.

See more: mazzeo-witten-nahm-pole-boundary p.40
Convention: a bound near each boundary point of `S`, so uniform on compact sets; the source has `k = ∞`; for finite `k` only the bounds are limited to `k` derivatives, and `f` is smooth where `y > 0` for every `k`. -/
def IsConormalOn (k : ℕ∞) (a : ℝ) (S : Set Coord) (f : Coord → E) : Prop :=
  (∃ U : Set Coord, IsOpen U ∧ S = U ∩ {z | 0 ≤ z 3}) ∧
  ContDiffOn ℝ ∞ f (S ∩ {z | 0 < z 3}) ∧
  ∀ l : List (Fin 4), (l.length : ℕ∞) ≤ k → ∀ z₀ ∈ S, z₀ 3 = 0 →
    ∃ C : ℝ, ∀ᶠ z in 𝓝[S ∩ {z | 0 < z 3}] z₀, ‖conormalDeriv l f z‖ ≤ C * z 3 ^ a

end Published3
