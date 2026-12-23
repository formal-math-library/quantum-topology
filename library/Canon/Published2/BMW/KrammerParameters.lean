/-
The parameters for which Krammer's representation is one of the Birman–Wenzl–Murakami algebra.
-/
import Mathlib.Algebra.Ring.Units

/-!
# Parameters of Krammer's representation

Krammer's representation of the braid group has two parameters, as has the algebra of Birman and
Wenzl.

## Main definitions

* `Published2.BMW.KrammerParameters`: the relations between them.
-/

namespace Published2.BMW

/-- The relations `q = -κ⁻²`, `m = κ (1 - q)` and `l⁻¹ = κ t q²` between the parameters `q`, `t` of
Krammer's representation and the parameters `l`, `m` of the Birman–Wenzl–Murakami algebra. Here `κ`
is the number by which the crossings act on the vector that generates the representation.

See more: zinno-krammer-representation p.14 -/
structure KrammerParameters {R : Type*} [CommRing R] (κ q t l m : Rˣ) : Prop where
  q_eq : q = -κ⁻¹ ^ 2
  m_eq : (m : R) = κ * (1 - q)
  l_inv_eq : l⁻¹ = κ * t * q ^ 2

end Published2.BMW
