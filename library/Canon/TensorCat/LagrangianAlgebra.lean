import Canon.TensorCat.Condensable
import Canon.TensorCat.FPdim

/-!
# Lagrangian algebras

A connected étale algebra `A` of a non-degenerate braided fusion category `C` is Lagrangian when
the square of the Frobenius–Perron dimension of `A` is the Frobenius–Perron dimension of `C`.
These are the algebras by which the braided fusion category is the Drinfeld centre of a fusion
category.

* `TensorCat.IsLagrangianAlgebra k A`: the algebra object `A` is a Lagrangian algebra.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- An algebra object `A` of a braided fusion category `C` over an algebraically closed field
`k` is a Lagrangian algebra when it is connected étale (`TensorCat.IsCondensable`: commutative,
separable, and with a line of morphisms from the unit object) and
`FPdim(A)² = FPdim(C)`.

Convention: the source takes `C` non-degenerate; the property is stated for every braided fusion category, with the same condition.

See more: dmno-witt-group-non p.19 -/
def IsLagrangianAlgebra (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
    (A : C) [MonObj A] : Prop :=
  IsCondensable k A ∧ FPdim A ^ 2 = FPdimCat k C

end TensorCat
