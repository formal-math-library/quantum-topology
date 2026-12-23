import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.PadicExtension

/-!
# Coefficients in the algebraic closure of the `ℓ`-adic numbers

A constructible sheaf with coefficients in the algebraic closure of the `ℓ`-adic numbers is defined
over a finite extension `E` of the `ℓ`-adic numbers in it. There it has lattices, which are sheaves
of modules over the ring of integers of `E`.

## Main definitions

* `WebsterWilliamson.IntegerRing E`: the ring of integers of `E`.
* `WebsterWilliamson.SquareRoot E k`: the square roots in `E` of the number of elements of `k`.
-/

noncomputable section

namespace WebsterWilliamson

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The ring of integers of an extension `E` of the field of `ℓ`-adic numbers. -/
def IntegerRing : Type := integralClosure ℤ_[ℓ] E

instance : CommRing (IntegerRing E) :=
  Equiv.commRing (α := IntegerRing E) (β := integralClosure ℤ_[ℓ] E) (.refl _)

instance : IsDomain (IntegerRing E) := inferInstanceAs (IsDomain (integralClosure ℤ_[ℓ] E))

instance : CharZero (IntegerRing E) := inferInstanceAs (CharZero (integralClosure ℤ_[ℓ] E))

instance : IsLocalRing (IntegerRing E) := inferInstanceAs (IsLocalRing (integralClosure ℤ_[ℓ] E))

instance : Algebra ℤ_[ℓ] (IntegerRing E) :=
  inferInstanceAs (Algebra ℤ_[ℓ] (integralClosure ℤ_[ℓ] E))

instance : Algebra (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) :=
  RingHom.toAlgebra (R := IntegerRing E) (algebraMap (integralClosure ℤ_[ℓ] E) _)

instance : IsScalarTower ℤ_[ℓ] (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) :=
  .of_algebraMap_eq fun _ ↦ rfl

section

variable [FiniteDimensional ℚ_[ℓ] E]

instance : Module.Finite ℤ_[ℓ] (IntegerRing E) :=
  inferInstanceAs (Module.Finite ℤ_[ℓ] (integralClosure ℤ_[ℓ] E))

instance : IsPrincipalIdealRing (IntegerRing E) :=
  inferInstanceAs (IsPrincipalIdealRing (integralClosure ℤ_[ℓ] E))

end

/-- The square roots in `E` of the number of elements of a finite field `k` whose characteristic is
not `ℓ`. They are units of the ring of integers.

See more: webster-williamson-geometric-construction-colored p.10 -/
abbrev SquareRoot (k : Type) : Type :=
  {r : (IntegerRing E)ˣ // (r : IntegerRing E) ^ 2 = Nat.card k}

end WebsterWilliamson
