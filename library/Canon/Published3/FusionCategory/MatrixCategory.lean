import Canon.Lemmas.FusionMat.Monoidal
import Canon.Lemmas.FusionMat.Realization
import Canon.Lemmas.Links3.FusionCategory.FSymbolSystem

/-!
# The fusion category of a system of F-symbols in coordinates

A system `T` of F-symbols gives a category `T.MatrixCat`. An object is a finite family of labels,
read as the direct sum of the simple objects `[a]` with these labels, and a morphism is a matrix of
scalars whose entries between different labels are zero.

* `Published3.FSymbolSystem.MatrixCat.monoidalCategory`: the tensor product of this category.
-/

universe v u

open CategoryTheory Limits

namespace Published3.FSymbolSystem

variable {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S]

/-- The objects of the fusion category of a system of F-symbols in coordinates: the finite families
of labels, in which `none` stands for a zero summand. -/
def MatrixCat (_T : FSymbolSystem k S) : Type (u + 1) :=
  FusionMat.Obj k S

namespace MatrixCat

variable (T : FSymbolSystem k S)

/-- A morphism is a matrix whose entries between different labels are zero. -/
noncomputable instance category : Category.{max u v} T.MatrixCat :=
  FusionMat.category

/-- Matrices are added entry by entry. -/
noncomputable instance preadditive : Preadditive T.MatrixCat :=
  FusionMat.preadditive

/-- Matrices are multiplied by scalars entry by entry. -/
noncomputable instance linear : Linear k T.MatrixCat :=
  FusionMat.linear

/-- The **tensor product** of the fusion category of a system `T` of F-symbols. The product of the
objects `[a]` and `[b]` is the direct sum of the objects `[c]` for the labels `c` that occur in the
product of `a` and `b`, and the product of two direct sums is formed summand by summand. The entries
of the associativity isomorphisms are the F-symbols. The unit object is that of the vacuum label.

See more: kitaev-anyons p.99
Convention: there are no fusion multiplicities; the category is written in coordinates: an object is a finite family of labels, for the direct sum of the simple objects with these labels, and a morphism is a matrix of scalars. -/
noncomputable instance monoidalCategory : MonoidalCategory T.MatrixCat :=
  FusionMat.monoidalCategory T.N T.F T.FInv T.vacuum T.coherent

/-- The tensor product of morphisms is additive. -/
instance monoidalPreadditive : MonoidalPreadditive T.MatrixCat :=
  FusionMat.monoidalPreadditiveB _ _ _ _ _

/-- The tensor product of morphisms is linear. -/
instance monoidalLinear : MonoidalLinear k T.MatrixCat :=
  FusionMat.monoidalLinear _ _ _ _ _

/-- Finite families of objects have a direct sum. -/
instance hasFiniteBiproducts : HasFiniteBiproducts T.MatrixCat :=
  FusionMat.hasFiniteBiproducts

end MatrixCat

end Published3.FSymbolSystem
