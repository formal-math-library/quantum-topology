/-
The model one-form with a Nahm pole.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The Nahm pole

Let `t₁, t₂, t₃` be the images of a standard basis of `su(2)` in a Lie algebra, and let
`e¹, e², e³` be a coframe of the boundary `y = 0` of a four-manifold.  The one-form
`∑ tₐ eᵃ / y` is the model of a singular solution of the Kapustin–Witten equations.

## Main definition

* `Published3.KapustinWitten.nahmPole t e`: the components of the one-form in coordinates.
-/

noncomputable section

namespace Published3.KapustinWitten

open _root_.KapustinWitten

/-- The *Nahm pole* `y⁻¹ ∑ tₐ eᵃ` of the triple `t` in the coframe `e` of the boundary, as a
function of the coordinates `(x¹, x², x³, y)`: it has the components `y⁻¹ ∑ₐ tₐ eᵃ_b` along `dx^b`
and no component along `dy`.  Here `e x a b` is the component of `eᵃ` along `dx^b` at the boundary
point `x`, and the coframe does not depend on `y`.  For the coframe `eᵃ = dxᵃ` of the boundary of a
half-space this is `∑ tₐ dxᵃ / y`.

See more: mazzeo-witten-nahm-pole-boundary p.33
Convention: at `y = 0`, outside the domain `y > 0` of the source, the value is 0; any triple and coframe are allowed: that the triple obeys the relations of `su(2)` and the coframe is orthonormal are hypotheses where they are needed; indices start at 0 and `y` is the last coordinate. -/
def nahmPole {𝔸 : Type*} [Ring 𝔸] [Module ℝ 𝔸] (t : Fin 3 → 𝔸)
    (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (z : Coord) : Fin 4 → 𝔸 :=
  (z 3)⁻¹ • (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • t a) 0 : Fin 4 → 𝔸)

end Published3.KapustinWitten

end
