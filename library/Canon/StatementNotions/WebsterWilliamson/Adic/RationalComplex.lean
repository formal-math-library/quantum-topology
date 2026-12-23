import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AlgebraicClosure
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex.Descent
import Canon.StatementNotions.WebsterWilliamson.ScalarExtensionTriangles
import Canon.StatementNotions.WebsterWilliamson.WeilSystemLinear
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# The equivariant derived category with coefficients in the algebraic closure

A complex with coefficients in the algebraic closure of the `ℓ`-adic numbers is a direct summand of
a complex of modules over the ring of integers of a finite extension of the `ℓ`-adic numbers, a
lattice, after extension of scalars. The sheaves over the finite field `k` are described by Galois
descent, as sheaves over its algebraic closure with a continuous action of the Galois group.

## Main definitions

* `WebsterWilliamson.Adic.RationalComplex S F E`: the bounded equivariant derived category of a
  quotient stack.
* `WebsterWilliamson.Adic.HasLattice P`: the complexes that have a lattice with the property `P`.
-/

open CategoryTheory Idempotents Limits Supplements.WebsterWilliamson

noncomputable section

/-- A copy of a type with another definition. It is useful to fix definitional equalities. -/
protected abbrev Supplements.copyType.{u} (A B : Type u) (_ : B = A) : Type u :=
  B

namespace WebsterWilliamson.Adic

variable {k : Type} [Field k] [Fintype k]

/-- The bounded equivariant derived category of the quotient of a variety by an affine algebraic
group over the finite field `k`, with coefficients in the algebraic closure of the `ℓ`-adic numbers:
the idempotent completion of the extension of scalars of the category of the constructible complexes
of sheaves over `k` with coefficients in the ring of integers of a finite extension `E` of the
`ℓ`-adic numbers. These are the constructible complexes of Weil sheaves whose cohomology sheaves come
from sheaves over `k`. All constructible complexes of Weil sheaves with integral coefficients do.

By `exists_isBicolimit`, this category is the inductive limit of the categories with coefficients in
the finite extensions of the `ℓ`-adic numbers. By `exists_rationalBaseComplex_equivalence`, it is
equivalent to the category of the constructible complexes of sheaves over `k`.

See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.14
Original citation: Milne (2013), Lectures on Étale Cohomology, p.126.
See more: Sun, L-series of Artin stacks over finite fields, arXiv:1008.3689, §2.3; Riche, Lectures on
modular representation theory of reductive algebraic groups
See more: bbd-faisceaux-pervers p.75
Convention: all lattices lie over one finite extension `E`, on which the category does not depend, idempotents being split; Weil sheaves with integral coefficients take the place of sheaves over `k`, the same by Galois descent; the source's square root of `q` enters only with the half twist. In full: in the source, a complex with coefficients in the algebraic closure has coefficients in some finite extension. Here all lattices have coefficients in one extension `E`; the category does not depend on it, as a complex over a larger one is a direct summand of one over `E`. Weil sheaves with integral coefficients take the place of the sheaves over `k`: these are the same by Galois descent, with the same maps. -/
abbrev RationalComplex (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F]
    [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] : Type _ :=
  Supplements.copyType
    (Karoubi (ScalarExtension (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
      (constructibleComplex S F E ⊓ cohomologyProperty IsOverBase).FullSubcategory))
    (Karoubi (ScalarExtension (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
      (constructibleComplex S F E).FullSubcategory)) (by rw [inf_eq_left.2 constructibleComplex_le])

section

variable (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

instance : Category (RationalComplex S F E) := inferInstance

instance : Preadditive (RationalComplex S F E) := inferInstance

instance : Linear (AlgebraicClosure ℚ_[ℓ]) (RationalComplex S F E) := inferInstance

instance : HasZeroObject (RationalComplex S F E) := inferInstance

instance : HasShift (RationalComplex S F E) ℤ := inferInstance

instance (n : ℤ) : (shiftFunctor (RationalComplex S F E) n).Additive := inferInstance

instance : Pretriangulated (RationalComplex S F E) := inferInstance

/-- The complex with coefficients in the algebraic closure of a lattice. -/
abbrev ofLattice : (constructibleComplex S F E).FullSubcategory ⥤ RationalComplex S F E :=
  ScalarExtension.of _ _ _ ⋙ toKaroubi _

end

variable {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- A complex is a direct summand of a complex that has a lattice with the property `P`. -/
def HasLattice (P : ObjectProperty (DerivedCategory.Plus (ModuleSystem S F E))) :
    ObjectProperty (RationalComplex S F E) :=
  ((P.inverseImage (constructibleComplex S F E).ι).map (ofLattice S F E)).retractClosure

end WebsterWilliamson.Adic
