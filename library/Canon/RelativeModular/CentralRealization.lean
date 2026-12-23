/-
Free realisations of abelian groups by objects of the centre of a pivotal category.
-/
import Canon.Lemmas.TensorCat.Ambidexterity.PartialTrace
import Canon.TensorCat.PartialTrace
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Free realisations in the centre

In a ribbon category the tensor products with the objects `ε t` of a free realisation of an abelian
group, `RelativeModular.IsFreeRealization`, are translations of the isomorphism classes of objects,
which commute with all objects by the braiding. A pivotal category has no braiding, so there such
translations are given by objects of the centre, which carry half-braidings.

## Main definitions

* `RelativeModular.IsCentralRealization ε`: the objects `ε t` of the centre are a free realisation.
-/

namespace RelativeModular

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- The objects `ε t` of the centre of a pivotal category `C`, for `t` in the abelian group `Z`, are
a *free realisation* of `Z`. In a ribbon category, whose objects are in the centre by the braiding,
this is the source's notion for every group:
`RelativeModular.isCentralRealization_ofBraided_iff_exists`. If the category is linear over a field,
with direct sums and a simple unit object, the isomorphisms that stand for equalities of objects can
be chosen to be coherent, so that any isomorphisms will do:
`RelativeModular.isCentralRealization_ofBraided_iff_nonempty`. The conditions are that

* they are the values of a monoidal functor on `Z`, so that `ε 0` is the unit object and `ε s ⊗ ε t`
  is `ε (s + t)`;
* the dimension of `ε t` is `1`;
* they are a commutative set, which means that their double braidings and their twists are
  identities, where the twist of an object of the centre is the partial trace of its braiding with
  itself;
* for `t ≠ 0` no object `V` of `C` but the zero objects is isomorphic to `ε t ⊗ V`.

See more: costantino-geer-patureau-surgery-non-semisimple p.23
Convention: a pivotal category has no braiding, so the objects are taken in its centre, with partial traces as twists; a ribbon category maps to its centre, and there this is the source's notion; equality of objects is a coherent isomorphism; zero objects are excepted from freeness. -/
structure IsCentralRealization {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] {Z : Type*} [AddCommGroup Z] (ε : Z → Center C) :
    Prop where
  /-- The objects `ε t` are the values of a monoidal functor on the discrete monoidal category of
  the group `Z`. -/
  monoidal : Nonempty (Discrete.functor ε).Monoidal
  /-- The objects `ε t` have dimension `1`. -/
  dim_eq : ∀ t, PivotalCategoryB.dim (ε t).1 = 𝟙 (𝟙_ C)
  /-- The double braidings are identities. -/
  braiding_braiding : ∀ s t, (β_ (ε s) (ε t)).hom ≫ (β_ (ε t) (ε s)).hom = 𝟙 (ε s ⊗ ε t)
  /-- The twists are identities. -/
  twist_eq : ∀ t, TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso
    (β_ (ε t) (ε t)).hom.f = 𝟙 (ε t).1
  /-- The group `Z` acts freely on the isomorphism classes of objects of `C` that are not zero. -/
  isEmpty_iso : ∀ t, t ≠ 0 → ∀ V : C, ¬IsZero V → IsEmpty ((ε t).1 ⊗ V ≅ V)

end RelativeModular
