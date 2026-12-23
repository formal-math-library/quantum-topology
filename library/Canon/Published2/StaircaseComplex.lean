/-
Staircase complexes.
-/
import Canon.KnotFloer.MappingCone

/-!
# Staircase complexes

Let `K` be a knot of the three-sphere with a positive surgery that is an L-space.  Then the full
knot complex of `K` is chain homotopy equivalent to a staircase complex: its generators are the
corners of a staircase in the plane of the two filtrations, and the differential goes along the
steps.

## Main definitions

* `Published2.IsStaircaseComplex C`: the knot complex `C` is a staircase complex.
-/

open Finsupp

namespace Published2

/-- The knot complex `C` is a *staircase complex*: its generators are `x₀, …, xₙ` and `y₁, …, yₙ`
with `∂ xₖ = 0` and with `∂ yₖ` the sum of two terms, one with the generator `xₖ₋₁` at the end of a
horizontal step and one with `xₖ` at the end of a vertical step.  The horizontal step lowers the
first filtration by a positive number `p` and keeps the second one; the vertical step keeps the
first filtration and lowers the second one.

See more: ozsvath-szabo-knot-floer-homology p.19 ; ozsvath-szabo-knot-floer-homology p.17 ; jmz-knot-cobordisms-bridge p.17
Convention: the coefficients are the field with two elements. -/
def IsStaircaseComplex {G : Type*} (C : KnotFloer.KnotComplex G) : Prop :=
  ∃ (n : ℕ) (x : Fin (n + 1) → G) (y : Fin n → G), Function.Bijective (Sum.elim x y) ∧
    (∀ k, C.differential (single (x k) 1) = 0) ∧
    ∀ k, C.alexander (x k.succ) < C.alexander (y k) ∧
      ∃ p : ℕ, 0 < p ∧ C.alexander (x k.castSucc) = C.alexander (y k) + p ∧
        C.differential (single (y k) 1) =
          single (x k.castSucc) (MvPolynomial.X 0 ^ p) + single (x k.succ) 1

end Published2
