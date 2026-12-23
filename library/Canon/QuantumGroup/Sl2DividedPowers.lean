/-
Divided powers of the generators of quantum `sl₂` over `ℚ(q)`.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The divided powers `E^(a)`, `F^(a)` of `U_q(sl₂)`

Over the field `ℚ(q)` of rational functions, the algebra `U = U_q(sl₂)` is presented by
generators `E`, `F`, `K`, `K⁻¹`.  The divided powers of `E` and `F` are the elements
`E^(a) = E ^ a / [a]!` and `F^(a) = F ^ a / [a]!`, where `[a]!` is the product of the quantum
integers `[1], …, [a]`.

## Main definition

* `QuantumGroup.RatSl2.dividedPowers a`: the pair `(E^(a), F^(a))`.

The algebra `U`, its generators and the quantum integers are spelled out here, over `ℚ(q)`, as
the source does.  The tests compare them with the quantum integers, factorials and divided
powers of `Canon.QuantumGroup.QNumber` and `Canon.QuantumGroup.DividedPower`, which are defined
over any commutative ring.
-/

namespace QuantumGroup.RatSl2

/-- The indeterminate `q` of the field `ℚ(q)` of rational functions. -/
noncomputable def q : RatFunc ℚ :=
  RatFunc.X

/-- The free generator for `E`. -/
noncomputable def genE : FreeAlgebra (RatFunc ℚ) (Fin 4) :=
  FreeAlgebra.ι (RatFunc ℚ) 0

/-- The free generator for `F`. -/
noncomputable def genF : FreeAlgebra (RatFunc ℚ) (Fin 4) :=
  FreeAlgebra.ι (RatFunc ℚ) 1

/-- The free generator for `K`. -/
noncomputable def genK : FreeAlgebra (RatFunc ℚ) (Fin 4) :=
  FreeAlgebra.ι (RatFunc ℚ) 2

/-- The free generator for `K⁻¹`. -/
noncomputable def genKinv : FreeAlgebra (RatFunc ℚ) (Fin 4) :=
  FreeAlgebra.ι (RatFunc ℚ) 3

/-- The defining relations of `U_q(sl₂)`: `Rel x y` holds when `x = y` is one of
`K K⁻¹ = 1`, `K⁻¹ K = 1`, `K E = q² E K`, `K F = q⁻² F K` and
`E F - F E = (K - K⁻¹) / (q - q⁻¹)`. -/
def Rel (x y : FreeAlgebra (RatFunc ℚ) (Fin 4)) : Prop :=
  (x = genK * genKinv ∧ y = 1) ∨
  (x = genKinv * genK ∧ y = 1) ∨
  (x = genK * genE ∧ y = q ^ 2 • (genE * genK)) ∨
  (x = genK * genF ∧ y = (q ^ 2)⁻¹ • (genF * genK)) ∨
  (x = genE * genF - genF * genE ∧ y = (q - q⁻¹)⁻¹ • (genK - genKinv))

/-- The algebra `U = U_q(sl₂)` over `ℚ(q)`: the unital associative algebra with generators `E`,
`F`, `K`, `K⁻¹` and the relations `Rel`. -/
abbrev Uq : Type :=
  RingQuot Rel

/-- The generator `E` of `U_q(sl₂)`. -/
noncomputable def E : Uq :=
  RingQuot.mkAlgHom (RatFunc ℚ) Rel genE

/-- The generator `F` of `U_q(sl₂)`. -/
noncomputable def F : Uq :=
  RingQuot.mkAlgHom (RatFunc ℚ) Rel genF

/-- The quantum integer `[a] = (q ^ a - q ^ (-a)) / (q - q⁻¹)` of an integer `a`. -/
noncomputable def qInt (a : ℤ) : RatFunc ℚ :=
  (q ^ a - q ^ (-a)) / (q - q⁻¹)

/-- The quantum factorial `[a]! = [1] [2] ⋯ [a]`, the empty product `1` for `a = 0`. -/
noncomputable def qFactorial (a : ℕ) : RatFunc ℚ :=
  ∏ i ∈ Finset.Icc 1 a, qInt i

/-- The divided powers of the generators `E` and `F` of `U_q(sl₂)` over `ℚ(q)`: for a natural
number `a`, the pair `(E^(a), F^(a))` with `E^(a) = E ^ a / [a]!` and `F^(a) = F ^ a / [a]!`,
the `a`-th powers of `E` and of `F` multiplied by the scalar `1 / [a]!`.

See more: lauda-categorification-quantum-sl2 p.9; lauda-categorification-quantum-sl2 p.9 -/
noncomputable def dividedPowers (a : ℕ) : Uq × Uq :=
  ((qFactorial a)⁻¹ • E ^ a, (qFactorial a)⁻¹ • F ^ a)

end QuantumGroup.RatSl2
