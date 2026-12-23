/-
Expansions at a boundary up to a remainder of a given order.
-/
import Canon.Published3.NahmPole.Conormal

/-!
# Partial expansions at the boundary

In coordinates `(x, y)` with `y ≥ 0` the expansion of a polyhomogeneous function may be broken off:
up to a remainder that is conormal of order `M` the function is a finite sum of terms
`y^γ (log y)^p c(x)` with smooth coefficients.

## Main definition

* `Published3.HasExpansionTo M S f`: `f` has an expansion at `y = 0` on `S` to the order `M`.
-/

open Set KapustinWitten
open scoped ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function `f` of the coordinates `(x, y)`, with values in a real normed space, has a
**partial expansion to the order `M`** at `y = 0` on the set `S`, which is open in `y ≥ 0`: it is
smooth where `y > 0`, and it is a finite sum of terms `y^γ (log y)^p c(x)`, with coefficients smooth
on the boundary part of `S`, up to a remainder that is conormal of order `M` on the part of `S`
above these boundary points.

See more: mazzeo-witten-nahm-pole-boundary p.40
Convention: a real function has the real parts of `y^γ (log y)^p (a + i b)` as terms; any finite set of exponents is allowed, also above `M`; the remainder is bounded with all its derivatives along `y ∂_y` and `∂ₓ`. -/
def HasExpansionTo (M : ℝ) (S : Set Coord) (f : Coord → E) : Prop :=
  (∃ U : Set Coord, IsOpen U ∧ S = U ∩ {z | 0 ≤ z 3}) ∧
  ContDiffOn ℝ ∞ f (S ∩ {z | 0 < z 3}) ∧
  ∃ (I : Finset (ℂ × ℕ)) (c : ℂ × ℕ → (Fin 3 → ℝ) → E × E),
    (∀ q ∈ I, ContDiffOn ℝ ∞ (c q) {x | (Fin.snoc x 0 : Coord) ∈ S}) ∧
    IsConormalOn ⊤ M {z ∈ S | (Fin.snoc (Fin.init z : Fin 3 → ℝ) 0 : Coord) ∈ S}
      fun z => f z - ∑ q ∈ I, expansionTerm q (c q) z

end Published3
