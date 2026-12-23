import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Matrix.Mul

/-!
# Weyl operators

A point `(p, q)` of the phase space `R^n × R^n` acts on functions on `R^n` by a translation by `q`
and a multiplication with the character of `p`. For `R = ℤ/d` these are the displacement operators
of finite-dimensional quantum systems.

## Main definitions

* `Published2.weylOperator χ p q`: the Weyl operator of `(p, q)`, with the symmetric phase.
-/

namespace Published2

/-- The **Weyl operator** `w(p, q)`, also called Heisenberg–Weyl or displacement operator, of a
point `(p, q)` of the phase space over a commutative ring `R` in which `2` is invertible, for an
additive character `χ` of `R`. It acts on functions on the configuration space by
`(w(p, q) f) x = χ (p · x - (p · q) / 2) f (x - q)`.

See more: standard textbooks
Convention: the phase is the symmetric one, with which `w(p, q)` and `w(-p, -q)` are inverse to each other; the translation moves a function by `q`. The values of `χ` and of the functions lie in any commutative ring. -/
def weylOperator {ι R k : Type*} [Fintype ι] [CommRing R] [Invertible (2 : R)] [CommRing k]
    (χ : AddChar R k) (p q : ι → R) : Module.End k ((ι → R) → k) where
  toFun f x := χ (p ⬝ᵥ x - ⅟2 * (p ⬝ᵥ q)) * f (x - q)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

end Published2
