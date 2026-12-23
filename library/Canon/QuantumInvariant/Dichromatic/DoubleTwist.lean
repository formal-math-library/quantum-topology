/-
The twist of the Drinfeld centre of graded vector spaces.
-/
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.Modular
import Canon.TensorCat.Simples
import Canon.TensorCat.TwistPivotal
import Canon.TensorCat.VecG.Pivotal
import Mathlib.RepresentationTheory.FDRep

/-!
# The twist of the Drinfeld centre of `Vec_G`

The vector spaces graded by a group `G`, with trivial associator, have their canonical pivotal
structure, and so has their Drinfeld centre, which is braided.  Its twist is the one of the
quantum double of `G`.

## Main definitions

* `Dichromatic.doubleTwist k G`: the twist of `Z(Vec_G)`.
* `Dichromatic.IsRepInclusion θ F`: the functor `F` is a full ribbon inclusion of `Rep G`, for a
  finite group `G`, into a modular category.
* `Dichromatic.IsUnitDegreeInclusion F`: `F` is such an inclusion into `Z(Vec_G)` whose image is
  the class of the objects supported in the degree `1`.
-/

universe w v u v' u'

noncomputable section

namespace Dichromatic

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal (μ)

/-- The twist of the Drinfeld centre `Z(Vec_G)` of the vector spaces graded by the group `G`, with
trivial associator: the twist of the pivotal structure that the centre inherits from the
canonical one of `Vec_G`.  With it the centre of a finite group over the complex numbers is the
modular category into which `Rep G` is included.

See more: barenz-barrett-dichromatic-state-sum p.46
Convention: `Z(Vec_G)` has the half-braidings `X ⊗ U ≅ U ⊗ X`, and the twist `θ` satisfies `ψ = u ∘ θ` for the pivotal structure `ψ` and the Drinfeld morphism `u`. -/
def doubleTwist (k : Type) [Field k] (G : Type v) [Group G] :
    𝟭 (DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) ≅
      𝟭 (DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) :=
  pivotalTwist (DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)))
    PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality

/-- A monoidal functor `F` from the representations of a group `G` to a category `D` with twist `θ`
is a full ribbon inclusion of `Rep G` into a modular category: `G` is finite, `(D, θ)` is modular,
and `F` is linear, fully faithful, carries the symmetry of the representations to the braiding and
has values on which `θ` is the identity, as the trivial twist of the representations asks.

See more: barenz-barrett-dichromatic-state-sum p.46
Convention: the field is any field over which `D` is modular; the source's is that of the complex numbers. -/
structure IsRepInclusion {k : Type w} [Field k] {G : Type u} [Group G]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] (θ : 𝟭 D ≅ 𝟭 D) (F : FDRep k G ⥤ D)
    [F.Monoidal] : Prop where
  /-- The group is finite. -/
  finite : Finite G
  /-- The target is a modular category. -/
  isModular : IsModular k θ
  /-- The functor is additive. -/
  additive : F.Additive
  /-- The functor is linear. -/
  linear : F.Linear k
  /-- The functor is full. -/
  full : F.Full
  /-- The functor is faithful. -/
  faithful : F.Faithful
  /-- The braiding of two representations, which exchanges the factors, goes to the braiding. -/
  map_braiding : ∀ X Y : FDRep k G,
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X
  /-- The trivial twist goes to the twist. -/
  twist_obj : ∀ X : FDRep k G, θ.hom.app (F.obj X) = 𝟙 (F.obj X)

/-- A monoidal functor from the representations of the group `G` to the Drinfeld centre
`Z(Vec_G)` includes `Rep G` as the full subcategory of the objects supported in the degree of
the unit of `G`: it is a full ribbon inclusion (`Dichromatic.IsRepInclusion`) and an object of
the centre is isomorphic to an image exactly when every simple object of `Vec_G` that is not the
unit has only the zero morphism to its underlying graded space.

See more: barenz-barrett-dichromatic-state-sum p.46
See more: egno-tensor-categories p.224
Convention: supported in a degree is said with morphisms: no simple graded space of another degree maps non-trivially. This is the standard inclusion into the centre named by the source; a braided autoequivalence of the centre can move the image, and `IsRepInclusion` allows that. -/
structure IsUnitDegreeInclusion {k : Type} [Field k] {G : Type} [Group G]
    (F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)))
    [F.Monoidal] : Prop extends IsRepInclusion (doubleTwist k G) F where
  /-- The images are the objects supported in the degree `1`. -/
  essImage_iff_supported : ∀ Z, F.essImage Z ↔ ∀ X, Simple X → IsEmpty (X ≅ 𝟙_ _) →
    ∀ f : X ⟶ (DrinfeldCenter.forget _).obj Z, f = 0

end Dichromatic
