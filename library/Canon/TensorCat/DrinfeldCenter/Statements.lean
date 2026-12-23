import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.GaussSum
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.SemisimpleSpherical
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Modularity of the Drinfeld centre of a spherical fusion category

The statement of Müger's theorem on the centre of a spherical fusion category of non-zero
dimension over an algebraically closed field.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

universe w v u

/-- **Müger's theorem.**  Let `C` be a spherical fusion category over an algebraically closed
field `k` whose dimension `dim C = ∑ d(X)^2`, the sum over the isomorphism classes of simple
objects, is not zero.  The Drinfeld centre of `C` has an additive structure and a `k`-linear
structure inherited from `C`, in which sums and scalar multiples of morphisms of the centre are
those of `C` (`TensorCat.DrinfeldCenter.IsInherited`), and with every such pair of structures
the tensor product of the centre is `k`-linear in each variable, the centre is a fusion
category over `k`, and for the pivotal structure that the centre inherits from `C`, the induced
pivotal structure `TensorCat.DrinfeldCenter.inducedPivotal`, which assigns to an object of the
centre the pivot of its underlying object: the centre is spherical, the endomorphisms of its
unit object being the scalars; its dimension is not zero; with the twist of this pivotal
structure and its braiding, the centre is a modular category; its dimension is `(dim C)^2`;
and its two Gauss sums are both equal to `dim C`.

Catalogue: qt-thm-main-theorem-modularity-of-the-quantum-double
First proved or stated (we believe): Müger (2003), From subfactors to categories and topology II. -/
theorem isFusion_and_isModular (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
    [IsFusion k C] (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        IsInherited k C) ∧
      ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)], IsInherited k C →
        letI : PivotalCategoryB (DrinfeldCenter C) := inducedPivotal C
        ∃ (_ : MonoidalPreadditive (DrinfeldCenter C))
          (_ : MonoidalLinear k (DrinfeldCenter C))
          (_ : IsAdditiveSpherical k (DrinfeldCenter C)),
          IsFusion k (DrinfeldCenter C) ∧
          IsAdditiveSpherical.categoryDim k (DrinfeldCenter C) ≠ 0 ∧
          IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) ∧
          IsAdditiveSpherical.categoryDim k (DrinfeldCenter C) =
            IsAdditiveSpherical.categoryDim k C ^ (2 : ℕ) ∧
          gaussSum k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) 1 =
            IsAdditiveSpherical.categoryDim k C ∧
          gaussSum k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) (-1) =
            IsAdditiveSpherical.categoryDim k C :=
  sorry

end DrinfeldCenter

end TensorCat
