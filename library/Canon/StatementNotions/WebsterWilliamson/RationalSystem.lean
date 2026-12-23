import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AlgebraicClosure
import Canon.StatementNotions.WebsterWilliamson.ScalarExtensionTriangles
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf
import Canon.StatementNotions.WebsterWilliamson.WeilSystemLinear
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# The equivariant derived category with coefficients in the algebraic closure

A complex with coefficients in the algebraic closure of the `ℓ`-adic numbers is a direct summand of
a complex of sheaves of modules over the ring of integers of a finite extension of the `ℓ`-adic
numbers, a lattice, after extension of scalars.

## Main definitions

* `WebsterWilliamson.Weil.RationalComplex S F E`: the bounded equivariant derived category of a
  quotient stack.
-/

open CategoryTheory Idempotents Limits

noncomputable section

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k]

/-- The bounded equivariant derived category of a quotient stack, with coefficients in the algebraic
closure of the `ℓ`-adic numbers: the idempotent completion of the extension of scalars of the
category of the constructible complexes of `ℓ`-adic sheaves of modules over the ring of integers of
a finite extension `E` of the `ℓ`-adic numbers.

See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.14
Original citation: Milne (2013), Lectures on Étale Cohomology, p.126.
See more: Sun, L-series of Artin stacks over finite fields, arXiv:1008.3689, §2.3; Shinder, Group
actions on categories and Elagin's theorem revisited, arXiv:1706.01714
Convention: all complexes come from one finite extension `E`; the category does not depend on it, as a complex over a larger one is a direct summand of one over `E`. Weil sheaves take the place of the sheaves over `k`; these are the same, as the sections are finite. The bounded complexes are those that the constructible sheaves generate. Coefficients in the algebraic closure are by definition coefficients in a finite extension. -/
abbrev RationalComplex (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F]
    [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] : Type _ :=
  Karoubi (ScalarExtension (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (constructibleComplex S F E).FullSubcategory)

section

variable (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

instance : Category (RationalComplex S F E) := inferInstance

/-- The constructible complex of a lattice. -/
def constructibleOfLattice :
    (latticeComplex S F E).FullSubcategory ⥤ (constructibleComplex S F E).FullSubcategory :=
  (constructibleComplex S F E).lift ((latticeComplex S F E).ι ⋙ AdicComplex.of S F _)
    constructibleComplex_of

instance : (constructibleOfLattice S F E).Additive :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Additive

instance : (constructibleOfLattice S F E).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).CommShift ℤ)

instance : (constructibleOfLattice S F E).IsTriangulated :=
  inferInstanceAs (ObjectProperty.lift _ _ _).IsTriangulated

instance : (constructibleOfLattice S F E).Linear (IntegerRing E) where
  map_smul f r := ObjectProperty.hom_ext _ ((AdicComplex.of S F _).map_smul r f.hom)

/-- The complex with coefficients in the algebraic closure of a lattice. -/
abbrev ofLattice : (latticeComplex S F E).FullSubcategory ⥤ RationalComplex S F E :=
  constructibleOfLattice S F E ⋙ ScalarExtension.of _ _ _ ⋙ toKaroubi _

end

variable {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- A complex is a direct summand of a complex that has a lattice with the property `P`. -/
def HasLattice (P : ObjectProperty (DerivedCategory.Plus (WeilSystem S F (IntegerRing E)))) :
    ObjectProperty (RationalComplex S F E) :=
  ((P.inverseImage (latticeComplex S F E).ι).map (ofLattice S F E)).retractClosure

end WebsterWilliamson.Weil
