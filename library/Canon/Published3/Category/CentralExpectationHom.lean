/-
The conditional expectation with values in the Drinfeld centre.
-/
import Canon.Published3.Category.CentralExpectation
import Canon.Lemmas.Links3.Category.CentralAverage

/-!
# The conditional expectation with values in the Drinfeld centre

The values of the conditional expectation of a semisimple pivotal category with finitely many
simple objects commute with the half-braidings, and so they are morphisms of the Drinfeld centre.

## Main definition

* `Published3.centralExpectationHom`: the conditional expectation onto the morphisms of the Drinfeld
  centre.
-/

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory
open TensorCat TensorCat.DrinfeldCenter

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type*} [Fintype ι] {S : ι → C}

/-- The values of the conditional expectation commute with the half-braidings. -/
theorem centralExpectation_comm (hS : IsSplittingFamily k S) (h1 : IsSimpleObject k (𝟙_ C))
    (X Y : TensorCat.DrinfeldCenter C) (t : (forget C).obj X ⟶ (forget C).obj Y) (U : C) :
    centralExpectation k S X Y t ▷ U ≫ (halfBraiding Y U).hom =
      (halfBraiding X U).hom ≫ U ◁ centralExpectation k S X Y t := by
  let _ := fun i => PivotalCategoryB.leftDualPairing (S i)
  have e : centralExpectation k S X Y t = (PivotalCategoryB.categoryDim k S)⁻¹ •
      CenterAveraging.average S (fun i => (S i)ᘁ) (fun i => PivotalCategoryB.scalarDim k (S i)) X Y t :=
    rfl
  rw [e, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    average_comm_of_isSplittingFamily hS h1, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The conditional expectation **with values in the Drinfeld centre**,
`E_{X,Y} : Hom_C(X, Y) → Hom_{Z(C)}(X, Y)`: the morphisms `E_{X,Y}(t)` commute with the
half-braidings of `X` and `Y`, and so they are morphisms of the Drinfeld centre. Here `S` consists
of one simple object from each isomorphism class of simple objects of a semisimple category with
finitely many classes, whose unit object is simple.

Convention: the map is formed in every pivotal category with such a family `S`, not only in a spherical one, and is zero when `∑ i, dᵢ²` is.

See more: muger-subfactors-categories-ii p.13 -/
def centralExpectationHom (hS : IsSplittingFamily k S) (h1 : IsSimpleObject k (𝟙_ C))
    (X Y : TensorCat.DrinfeldCenter C) : ((forget C).obj X ⟶ (forget C).obj Y) →ₗ[k] (X ⟶ Y) where
  toFun t := homMk (centralExpectation k S X Y t) (centralExpectation_comm hS h1 X Y t)
  map_add' t t' := hom_ext (map_add (centralExpectation k S X Y) t t')
  map_smul' a t := hom_ext (map_smul (centralExpectation k S X Y) a t)

end Published3

end
