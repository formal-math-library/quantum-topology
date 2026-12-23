import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AlgebraicClosure
import Canon.StatementNotions.WebsterWilliamson.Charts.ConstructibleSheaf
import Canon.StatementNotions.WebsterWilliamson.ScalarExtensionShift
import Canon.StatementNotions.WebsterWilliamson.ScalarExtensionTriangles
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The equivariant derived category with coefficients in the algebraic closure

A complex with coefficients in the algebraic closure of the `ℓ`-adic numbers is a direct summand of
a complex of sheaves of modules over the ring of integers of a finite extension of the `ℓ`-adic
numbers, a lattice, after extension of scalars.

## Main definitions

* `WebsterWilliamson.Charts.RationalComplex S F E`: the bounded equivariant derived category of a
  quotient stack.
-/

open CategoryTheory Idempotents Limits

noncomputable section

namespace WebsterWilliamson.Charts

variable {k : Type} [Field k] [Fintype k]

/-- The bounded equivariant derived category of a quotient stack, with coefficients in the algebraic
closure of the `ℓ`-adic numbers: the idempotent completion of the extension of scalars of the
category of the constructible complexes of `ℓ`-adic sheaves of modules over the ring of integers of
a finite extension `E` of the `ℓ`-adic numbers. -/
abbrev RationalComplex (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] : Type _ :=
  Karoubi (ScalarExtension (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (constructibleComplex S F (IntegerRing E) ℓ).FullSubcategory)

section

variable (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

instance : Category (RationalComplex S F E) := inferInstance

instance : Preadditive (RationalComplex S F E) := inferInstance

instance : Linear (AlgebraicClosure ℚ_[ℓ]) (RationalComplex S F E) := inferInstance

instance : HasZeroObject (RationalComplex S F E) := inferInstance

instance : HasShift (RationalComplex S F E) ℤ := inferInstance

instance (n : ℤ) : (shiftFunctor (RationalComplex S F E) n).Additive := inferInstance

instance : Pretriangulated (RationalComplex S F E) := inferInstance

/-- The complex with coefficients in the algebraic closure of a lattice. -/
abbrev ofLattice :
    (constructibleComplex S F (IntegerRing E) ℓ).FullSubcategory ⥤ RationalComplex S F E :=
  ScalarExtension.of _ _ _ ⋙ toKaroubi _

end

variable {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- A complex is a direct summand of a complex that has a lattice with the property `P`. -/
def HasLattice (P : ObjectProperty (DerivedCategory.Plus (WeilSheaf S F (IntegerRing E)))) :
    ObjectProperty (RationalComplex S F E) :=
  ((P.inverseImage (constructibleComplex S F (IntegerRing E) ℓ).ι).map
    (ofLattice S F E)).retractClosure

end WebsterWilliamson.Charts
