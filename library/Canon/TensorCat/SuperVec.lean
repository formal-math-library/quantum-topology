import Canon.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# Super vector spaces over a field

The category `sVec` of super vector spaces over a field `k` is the category of
finite-dimensional vector spaces graded by `ℤ/2`, with the usual tensor product of graded
spaces and with the braiding that exchanges two homogeneous vectors up to the Koszul sign:
two odd vectors pick up the sign `-1`.  It is a symmetric fusion category.

The graded vector spaces are taken in the matrix model `TensorCat.VecG`, where a graded space
is given by a finite homogeneous basis and a linear map by its matrix, and the braiding is the
one that `TensorCat.VecG.braidedCategory` attaches to the abelian 3-cocycle `(1, (-1)^(a b))` of
the group `ℤ/2`.

## Main definition

* `TensorCat.SuperVec k`: the symmetric category of super vector spaces over `k`, the tuple of
  its type of objects `(SuperVec k).1` and of its structures.
-/

universe u

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology

/-- In the category of `ℤ/2`-graded vector spaces with the Koszul sign, exchanging two factors
twice is the identity: the two signs are equal. -/
theorem VecG.braiding_comp_braiding_sVecCocycle (k : Type u) [CommRing k]
    (X Y : VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k))) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  rw [VecG.double_braiding_eq, VecG.id_eq_mono]
  exact VecG.mono_congr (fun _ => rfl) fun p => by
    rw [VecG.sVecCocycle_pairing, Units.val_one]

/-- The symmetric fusion category `sVec` of super vector spaces over the field `k`, with all
its structure.  The first component is the type of objects of the category `Vec_{ℤ/2}` of
finite-dimensional vector spaces over `k` graded by the group `ℤ/2`, in the matrix model: a
graded space is given by a finite homogeneous basis and a linear map of degree zero by its
matrix.  The further components are the category structure, the additive and the `k`-linear
structure on morphisms, the monoidal structure, which is the usual tensor product of graded
spaces with the associativity constraint of the trivial 3-cocycle, and the symmetric braiding
`X ⊗ Y ⟶ Y ⊗ X`, which sends the tensor `x ⊗ y` of two basis vectors of degrees `a` and `b` to
`(-1)^(a b) y ⊗ x`: the sign is `-1` when both vectors are odd and `1` otherwise.

Convention: the category is the whole tuple, with type of objects `(SuperVec k).1`; the field `k` may have characteristic `2`, outside the source's domain, where the sign is `1` and the braiding is the exchange of the two factors.

See more: egno-tensor-categories p.214
See more: egno-tensor-categories p.214 -/
def SuperVec (k : Type u) [Field k] :
    (C : Type 1) × (_ : Category.{u} C) × (_ : Preadditive C) × (_ : Linear k C) ×
      (_ : MonoidalCategory C) × SymmetricCategory C :=
  ⟨VecG k (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)), inferInstance, inferInstance,
    inferInstance, inferInstance,
    { toBraidedCategory := VecG.braidedCategory (VecG.sVecCocycle k)
      symmetry := VecG.braiding_comp_braiding_sVecCocycle k }⟩

namespace SuperVec

variable (k : Type u) [Field k]

instance instCategory : Category.{u} (SuperVec k).1 := (SuperVec k).2.1

instance instPreadditive : Preadditive (SuperVec k).1 := (SuperVec k).2.2.1

instance instLinear : Linear k (SuperVec k).1 := (SuperVec k).2.2.2.1

instance instMonoidalCategory : MonoidalCategory (SuperVec k).1 := (SuperVec k).2.2.2.2.1

instance instSymmetricCategory : SymmetricCategory (SuperVec k).1 := (SuperVec k).2.2.2.2.2

end SuperVec

end TensorCat
