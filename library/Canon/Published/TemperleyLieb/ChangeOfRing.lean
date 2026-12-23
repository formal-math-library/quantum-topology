/-
Change of coefficients in the Temperley–Lieb algebras.
-/
import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.TemperleyLieb.Category

/-!
# Change of coefficients in the Temperley–Lieb algebras

A homomorphism of commutative rings which carries the loop value `δ` to `τ` induces a homomorphism
from the Temperley–Lieb algebra with loop value `δ` to the one with loop value `τ`.

* `Published.TemperleyLieb.mapCoefficients`: this homomorphism.
-/

noncomputable section

namespace Published.TemperleyLieb

open TemperleyLiebB

universe u v

variable {k : Type u} [CommRing k] {k' : Type v} [CommRing k'] {l m p : ℕ}

/-- Applying a ring homomorphism to all coefficients commutes with the composition of combinations
of diagrams, the loop value being carried along. -/
theorem mapRange_compose (φ : k →+* k') (δ : k) (x : Diagram l m →₀ k) (y : Diagram m p →₀ k) :
    (compose δ x y).mapRange φ φ.map_zero =
      compose (φ δ) (x.mapRange φ φ.map_zero) (y.mapRange φ φ.map_zero) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, Finsupp.mapRange_add φ.map_add, hx, hx']
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, Finsupp.mapRange_add φ.map_add, hy, hy']
    | single b s => simp [compose_single_single]

/-- The *change of coefficients* along a homomorphism `φ : k → k'` of commutative rings with
`φ δ = τ`: the ring homomorphism from the Temperley–Lieb algebra on `n` strands over `k` with loop
value `δ` to the one over `k'` with loop value `τ` which applies `φ` to every coefficient of a
combination of diagrams.

See more: standard textbooks -/
def mapCoefficients {δ : k} {τ : k'} (φ : k →+* k') (h : φ δ = τ) (n : ℕ) :
    TL k δ n →+* TL k' τ n where
  toFun := Finsupp.mapRange φ φ.map_zero
  map_zero' := Finsupp.mapRange_zero
  map_add' := Finsupp.mapRange_add φ.map_add
  map_one' := Finsupp.mapRange_single.trans (congrArg _ φ.map_one)
  map_mul' x y := by
    subst h
    exact mapRange_compose φ δ y x

end Published.TemperleyLieb
