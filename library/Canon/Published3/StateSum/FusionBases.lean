/-
Dual bases of the multiplicity spaces of a spherical fusion category.
-/
import Canon.StateSum.SphericalTrace
import Canon.TensorCat.Simples

/-!
# Dual bases of the multiplicity spaces of a spherical fusion category

To compute the state sum of a spherical fusion category one chooses a representative set of simple
objects, and for any three of them, `i`, `j` and `l`, a basis of `Hom(i ⊗ j, l)` and the dual basis
of `Hom(l, i ⊗ j)`.  The weight of a coloured tetrahedron is then a number for every choice of one
basis vector for each face.

## Main definitions

* `Published3.FusionBases`: dual bases for any three objects of a family.
-/

open CategoryTheory MonoidalCategory

universe w w' v u

namespace Published3

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- A choice of **dual bases** for the simple objects `S i` of a spherical fusion category: for all
`i`, `j` and `l` a basis of `Hom(S i ⊗ S j, S l)` and a basis of `Hom(S l, S i ⊗ S j)`, which are
dual to each other with respect to the trace pairing.  The pairing sends `f` and `g` to the trace of
the endomorphism `f ∘ g` of `S l`.

See more: crs-orbifolds-reshetikhin-turaev p.57
Convention: the members of a basis are numbered; `S` may be any family of objects, the source taking one simple object from each isomorphism class. -/
structure FusionBases {ι : Type w'} (S : ι → C) where
  /-- The basis of `Hom(S i ⊗ S j, S l)`. -/
  basis (i j l : ι) : Module.Basis (Fin (TensorCat.fusionCoeff k (S i) (S j) (S l))) k
    (S i ⊗ S j ⟶ S l)
  /-- The basis of `Hom(S l, S i ⊗ S j)`. -/
  dualBasis (i j l : ι) : Module.Basis (Fin (TensorCat.fusionCoeff k (S i) (S j) (S l))) k
    (S l ⟶ S i ⊗ S j)
  trace_comp (i j l : ι) (x y) :
    StateSum.sphericalTrace k (S l) (dualBasis i j l y ≫ basis i j l x) = if x = y then 1 else 0

end Published3
