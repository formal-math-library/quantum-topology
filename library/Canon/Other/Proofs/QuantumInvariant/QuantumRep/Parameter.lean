import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Parameters of the Kauffman bracket TQFT

The theory of level `k` uses the root of unity `A = exp (2πi/(4r))`, `r = k + 2`, or another
primitive `4r`-th root of unity such as its negative. The negatives tend to `-1` along the formal
parameter `-exp (iħ/4)`, whose value at `ħ = 2π/r` is `-exp (2πi/(4r))`.
-/

noncomputable section

open PowerSeries

namespace Canon.QuantumRep

/-- The parameter of the level `k` Kauffman bracket TQFT: the primitive `4r`-th root of unity
`exp (2πi/(4r))` for `r = k + 2`.

-/
def levelRoot (k : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (4 * (k + 2) : ℕ))) (Complex.exp_ne_zero _)

/-- The formal parameter `-exp (iħ/4)`, a unit of the ring of power series in `ħ`.
-/
def formalParameter : (PowerSeries ℂ)ˣ where
  val := -rescale (Complex.I / 4) (exp ℂ)
  inv := -rescale (-(Complex.I / 4)) (exp ℂ)
  val_inv := by rw [neg_mul_neg, exp_mul_exp_eq_exp_add]; simp
  inv_val := by rw [neg_mul_neg, exp_mul_exp_eq_exp_add]; simp

end Canon.QuantumRep
