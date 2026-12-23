import Canon.StatementNotions.SupercohomologySpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Stacks of supercohomology cocycles

Cocycles with the same twist are stacked.  The Majorana layers `n₂` and `m₂` add up, the fermion
layers `n₃` and `m₃` add up to `n₃ + m₃ + m₂ ∪₁ n₂`, and the phases multiply, up to an eighth root
of unity that depends on the lower layers.

## Main definitions

* `StatementNotions.Supersimplex.IsStack x y z`: the cocycle `z` is the stack of `x` and `y`.
-/

namespace StatementNotions.Supersimplex

open Supercocycle

variable {ι : Type}

/-- The eighth root of unity `exp (π i / 4)`. -/
noncomputable def eighthRoot : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _)

/-- Steenrod's product `x ∪₁ y` of cochains of degree two. -/
def cupOne (x y : ι → ι → ι → ZMod 2) (a b c d : ι) : ZMod 2 :=
  x a c d * y a b c + x a b d * y b c d

/-- The cochain `x ∪₂ y + q ∪₃ y` of cochains `x` and `y` of degree three and the coboundary `q` of
`x`.  It bounds the difference between the square of `x + y` and the squares of `x` and of `y`. -/
def cross (q : ι → ι → ι → ι → ι → ZMod 2) (x y : ι → ι → ι → ι → ZMod 2) (a b c d e : ι) :
    ZMod 2 :=
  x a b c d * (y a b d e + y b c d e) + x a c d e * y a b c e + x a b d e * y b c d e +
    q a b c d e * (y a b c d + y a b d e + y b c d e)

/-- The exponent of the eighth root of unity in the phase of a stack: the cochain
`n ∪ m - m ∪₁ dn + 2 (n + m - t) ∪ n m` of the twist `t` and the Majorana layers `n` and `m`, lifted
to the integers `0` and `1`. -/
def stackExponent (t n m : ι → ι → ι → ZMod 2) (a b c d e : ι) : ℤ :=
  let n a b c := ((n a b c).val : ℤ)
  let m a b c := ((m a b c).val : ℤ)
  n a b c * m c d e - m a d e * (n b c d - n a c d + n a b d - n a b c) -
    m a b e * (n c d e - n b d e + n b c e - n b c d) +
    2 * (n a b c + m a b c - (t a b c).val) * (n c d e * m c d e)

/-- The exponent of the sign in the phase of a stack, a function of the twist `t`, the Majorana
layers `n₂` and `m₂` and the fermion layers `n₃` and `m₃`. -/
def stackSign (t n₂ m₂ : ι → ι → ι → ZMod 2) (n₃ m₃ : ι → ι → ι → ι → ZMod 2) (a b c d e : ι) :
    ZMod 2 :=
  let w a b c d := cupOne n₂ m₂ a b c d + cupOne (fun a b c => n₂ a b c * m₂ a b c) n₂ a b c d
  m₂ a d e * w a b c d + m₂ a b e * w b c d e +
    n₂ a b c * m₂ c d e * (m₂ a c e + n₂ a c d * m₂ a d e) +
    m₂ a b c * n₂ c d e * (n₂ a b c * m₂ a c e + n₂ a c d * m₂ a d e) +
    t a b c * (n₂ a b c * m₂ c d e + m₂ a b c * n₂ c d e + m₂ a b c * (n₂ c d e * m₂ c d e)) +
    cross (fermionCoboundary t n₂) n₃ m₃ a b c d e +
    cross (fun a b c d e => n₂ a b c * m₂ c d e + m₂ a b c * n₂ c d e) (cupOne m₂ n₂)
      (fun a b c d => n₃ a b c d + m₃ a b c d) a b c d e

/-- The cocycle `z` is the stack of the cocycles `x` and `y`.  All three have the same
trivialisation of the twist, and each layer of `z` is the sum of those of `x` and `y` with a
correction that depends on the lower layers. -/
def IsStack (x y z : Supersimplex ι) : Prop :=
  x.parity = z.parity ∧ y.parity = z.parity ∧
  (∀ a b c, z.majorana a b c = x.majorana a b c + y.majorana a b c) ∧
  (∀ a b c d, z.fermion a b c d =
    x.fermion a b c d + y.fermion a b c d + cupOne y.majorana x.majorana a b c d) ∧
  ∀ a b c d e, z.phase a b c d e = x.phase a b c d e * y.phase a b c d e *
    (-1) ^ (stackSign (twist z.parity) x.majorana y.majorana x.fermion y.fermion a b c d e).val *
      eighthRoot ^ stackExponent (twist z.parity) x.majorana y.majorana a b c d e

end StatementNotions.Supersimplex
