/-
Proof that the Drinfeld centre of a spherical fusion category is modular.
-/
import Canon.TensorCat.DrinfeldCenterModular.Statements
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# The Drinfeld centre of a spherical fusion category is modular: proof

The theorem `TensorCat.isModular_drinfeldCenter_proved` is assembled from results on the centre
of a spherical fusion category of non-zero dimension: the centre is a fusion category, its
Müger centre is trivial, and the pivotal isomorphisms of the category are a spherical pivotal
structure of the centre. In characteristic zero the dimension of a fusion category is not zero,
and a braided spherical fusion category with a trivial Müger centre is modular.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The Drinfeld centre of a spherical fusion category over an algebraically closed field of
characteristic zero has an additive and a linear structure inherited from the category; with
every such pair of structures it is semisimple with finitely many classes of simple objects,
braided by its half-braidings, spherical for the pivotal structure lying over that of the
category, and modular.

Route: the sources quote Müger's Theorem 1.2, which assumes `dim C ≠ 0`. Semisimplicity of the
centre (his Theorem 3.16) and the finiteness of its classes of simple objects (his Subsection 4.2)
are `TensorCat.DrinfeldCenter.isFusion_of_isFusion`, and the spherical pivotal structure of the
centre lying over that of the category (his Proposition 3.9) is
`TensorCat.DrinfeldCenter.inducedPivotal` with `TensorCat.DrinfeldCenter.instIsSpherical`.

Departure: finiteness is not obtained as in his Subsection 4.2, from the fully faithful tensor
functor `F` from the centre to his category `B`, but from the induction to the centre, since every
non-zero object of the centre receives a non-zero morphism from the induction of one of the finitely
many simple objects of the category; modularity is not obtained as in his Section 5, from the
invertibility of the S-matrix through the tube algebra (Proposition 5.10), but from the triviality
of the Müger centre of the centre, `TensorCat.DrinfeldCenter.hasTrivialMugerCenter_of_isFusion`, by
his criterion Corollary 7.11 in the form
`TensorCat.isModular_pivotalTwist_of_hasTrivialMugerCenter`; and `dim C ≠ 0` is proved, as
`CategoryTheory.PivotalCategoryB.categoryDim_out_ne_zero`, from the theorem of Etingof, Nikshych and
Ostrik that the dimension of a fusion category over a field of characteristic zero is not zero. The
additive and the linear structure of the centre, which the sources take for granted, are fixed by
`TensorCat.DrinfeldCenter.IsInherited`: the structure under which the lemmas above are proved is
inherited, by `TensorCat.DrinfeldCenter.isInherited`, and every inherited pair of structures is that
one, by `TensorCat.DrinfeldCenter.IsInherited.preadditive_eq` and
`TensorCat.DrinfeldCenter.IsInherited.linear_eq`. The duals of the centre are those of
`TensorCat.DrinfeldCenter.instRigidCategory`. -/
theorem isModular_drinfeldCenter_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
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
                IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) := by
  refine ⟨⟨DrinfeldCenter.instPreadditive, DrinfeldCenter.instLinear k,
    DrinfeldCenter.isInherited k C⟩, fun {P} {L} h => ?_⟩
  obtain rfl : P = DrinfeldCenter.instPreadditive := h.preadditive_eq
  obtain rfl : L = DrinfeldCenter.instLinear k := h.linear_eq
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hZ : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion k inferInstance hdim
  refine ⟨⟨inferInstance, SimpleClass.finite_of_isFiniteAbelian k (DrinfeldCenter C)⟩,
    DrinfeldCenter.forget_map_braiding_hom, DrinfeldCenter.inducedPivotal C,
    DrinfeldCenter.forget_map_pivotalIso_hom,
    DrinfeldCenter.instIsSpherical, ?_⟩
  exact isModular_pivotalTwist_of_hasTrivialMugerCenter k
    (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance)

end TensorCat
