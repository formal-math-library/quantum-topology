import Canon.TensorCat.Simples
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Fusion characters and fusion matrices

Let `C` be a fusion category over an algebraically closed field `k`.  The fusion
multiplicities `N_{ab}^c = TensorCat.fusionCoeff k a.out b.out c.out`, for classes `a`, `b`,
`c` of simple objects, are the structure constants of the Grothendieck ring of `C` (its fusion
ring, the Verlinde algebra) in the basis of the classes of simple objects.  This file holds two
notions attached to this ring, both written on that basis.

## Main definitions

* `TensorCat.IsFusionCharacter k χ`: the function `χ` on the classes of simple objects is a
  fusion character of `C`, that is, a homomorphism from the fusion ring to a commutative ring.
* `TensorCat.fusionMatrix k R y`: the fusion matrix of the class `y`, the matrix of the
  multiplication by `y` in the fusion ring.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section Character

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A fusion character of a fusion category `C` over an algebraically closed field `k`, with
values in a commutative semiring `R`: a function `χ` on the isomorphism classes of simple
objects that takes the value `1` at the class of the unit object and satisfies
`χ a * χ b = ∑ c, N_{ab}^c * χ c` for all classes `a` and `b`, where `N_{ab}^c` is the
multiplicity of `c` in the tensor product of `a` and `b`.  When `R` is a commutative ring,
these are the restrictions, to the basis of the classes of simple objects, of the homomorphisms
of rings from the fusion ring of `C` to `R`.

Convention: a character takes the value `1` at the class of the unit object, as a homomorphism of rings with identity does; so the zero function is not a character.

See more: kitaev-anyons p.84
See more: egno-tensor-categories p.244 -/
def IsFusionCharacter (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [IsFusion k C]
    [Fintype (SimpleClass C)] {R : Type*} [CommSemiring R] (χ : SimpleClass C → R) : Prop :=
  χ (SimpleClass.unit k C) = 1 ∧
    ∀ a b : SimpleClass C,
      χ a * χ b = ∑ c : SimpleClass C, (fusionCoeff k a.out b.out c.out : R) * χ c

end Character

section Matrix

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The fusion matrix `N_y` of a class `y` of simple objects of a fusion category over an
algebraically closed field `k`, with entries in `R`: the square matrix indexed by the classes
of simple objects whose entry in row `w` and column `z` is the multiplicity `N_{yz}^w` of `w`
in the tensor product of `y` and `z`.  Its column `z` lists the multiplicities of the classes
in the product of `y` and `z`, so it is the matrix of the multiplication by `y` on the left in
the fusion ring, in the basis of the classes of simple objects.

Convention: the entry in row `w` and column `z` is `N_{yz}^w`, as in Rowell and Wang, whose entry `(N_i)_{k,j}` is `N_{i,j}^k`; sources that index the rows by `z` and the columns by `w` have the transposed matrix.

See more: rowell-wang-math-tqc p.13 -/
noncomputable def fusionMatrix (k : Type w) [Field k] [IsAlgClosed k] (R : Type*) [NatCast R]
    [Linear k C] [IsFusion k C] (y : SimpleClass C) : Matrix (SimpleClass C) (SimpleClass C) R :=
  Matrix.of fun w z => (fusionCoeff k y.out z.out w.out : R)

end Matrix

end TensorCat
