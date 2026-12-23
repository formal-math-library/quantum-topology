/-
The Drinfeld centre of a spherical fusion category is modular.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.Modular
import Canon.TensorCat.Pivotal
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.Simples
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Drinfeld centre of a spherical fusion category is modular

Müger's theorem in characteristic zero: the Drinfeld centre of a spherical fusion category is
semisimple with finitely many simple objects, braided by its half-braidings, spherical for a
pivotal structure lying over that of the category, and modular:
`TensorCat.isModular_drinfeldCenter`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Müger's theorem: the Drinfeld centre of a spherical fusion category is modular.** Let
`k` be a field of characteristic zero that is algebraically closed, and let `C` be a fusion
category over `k` with a spherical pivotal structure. The Drinfeld centre of `C` has an
additive structure and a `k`-linear structure inherited from `C`, in which sums and scalar
multiples of morphisms of the centre are those of `C`
(`TensorCat.DrinfeldCenter.IsInherited`), and with every such pair of structures:

* the Drinfeld centre of `C` is semisimple and has finitely many isomorphism classes of simple
  objects;
* the forgetful functor to `C` sends the braiding of two objects of the centre to the
  half-braiding of the first object at the underlying object of the second;
* the centre has a pivotal structure that the forgetful functor carries to the pivotal
  structure of `C`: its pivotal isomorphisms lie over those of `C` (the duals of the centre
  lie over those of `C`, so the forgetful functor is pivotal), and this pivotal structure is
  spherical;
* with its braiding and the twist of this pivotal structure, the centre is a modular
  category: it is pre-modular and its S-matrix is non-degenerate.

Catalogue: qt-cor-the-center-of-a-spherical-fusion-category-is-modular
First proved or stated (we believe): Izumi (2000), The structure of sectors associated with Longo–Rehren inclusions I [subfactor setting]; Müger (2003), From subfactors to categories and topology II [spherical fusion categories]. -/
theorem isModular_drinfeldCenter (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          (IsSemisimple (DrinfeldCenter C) ∧ Finite (SimpleClass (DrinfeldCenter C))) ∧
            (∀ X Y : DrinfeldCenter C, (DrinfeldCenter.forget C).map (β_ X Y).hom =
              (DrinfeldCenter.halfBraiding X ((DrinfeldCenter.forget C).obj Y)).hom) ∧
            ∃ _ : PivotalCategoryB (DrinfeldCenter C),
              (∀ X : DrinfeldCenter C,
                (DrinfeldCenter.forget C).map (PivotalCategoryB.pivotalIso X).hom =
                  (PivotalCategoryB.pivotalIso ((DrinfeldCenter.forget C).obj X)).hom) ∧
              IsSpherical (DrinfeldCenter C) ∧
                IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
  sorry

end TensorCat
