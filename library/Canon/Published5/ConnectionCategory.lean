import Canon.Published5.ConnectionCategory.Basic
import Canon.Published5.ConnectionProduct
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The monoidal category of connections

## Main definitions

* `Published5.ConnectionCategory.monoidalCategory`: the tensor product of connections.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published5.ConnectionCategory

open VonNeumannAlgebra

variable {K : PointedGraph}

instance : (toSector K).Full := InducedCategory.full _

instance : (toSector K).Faithful := InducedCategory.faithful _

/-- The bimodule of a product of connections is the tensor product of their bimodules. -/
def tensorIso (α β : Connection K K) :
    (toSector K).obj α ⊗ (toSector K).obj β ≅ (toSector K).obj (α.prod β) :=
  Connection.prodIso α β

variable (K) in
/-- The bimodule of the trivial connection is the unit. -/
def unitIso : 𝟙_ (EndMonoidal (BimoduleBicategory.of K.standardForm)) ≅
    (toSector K).obj (Connection.one K) :=
  Connection.unitIso K

/-- The monoidal structure of the connections, which comes from that of the bimodules: the tensor
product is the product of connections and the unit is the trivial connection, since their bimodules
are the tensor product of the bimodules and the standard bimodule.

Original citation: Ocneanu, Quantized groups, string algebras and Galois theory for algebras.
See more: Kawahigashi, A remark on matrix product operator algebras, anyons and subfactors,
arXiv:1907.12169, Section 2, Theorem 2.1 (after Ocneanu, 1988) -/
instance monoidalCategory : MonoidalCategory (ConnectionCategory K) :=
  letI : MonoidalCategoryStruct (ConnectionCategory K) := {
    tensorObj := Connection.prod
    whiskerLeft := fun α _ _ f => InducedCategory.homMk
      ((tensorIso α _).inv ≫ (toSector K).obj α ◁ f.hom ≫ (tensorIso α _).hom)
    whiskerRight := fun f β => InducedCategory.homMk
      ((tensorIso _ β).inv ≫ f.hom ▷ (toSector K).obj β ≫ (tensorIso _ β).hom)
    tensorUnit := Connection.one K
    associator := fun α β γ => InducedCategory.isoMk <|
      ((tensorIso _ γ).symm ≪≫ ((tensorIso α β).symm ⊗ᵢ .refl _)) ≪≫ α_ _ _ _ ≪≫
        ((.refl _ ⊗ᵢ tensorIso β γ) ≪≫ tensorIso α _)
    leftUnitor := fun α => InducedCategory.isoMk <|
      ((tensorIso _ α).symm ≪≫ ((unitIso K).symm ⊗ᵢ .refl _)) ≪≫ λ_ _
    rightUnitor := fun α => InducedCategory.isoMk <|
      ((tensorIso α _).symm ≪≫ (.refl _ ⊗ᵢ (unitIso K).symm)) ≪≫ ρ_ _ }
  Monoidal.induced (toSector K) {
    μIso := tensorIso
    εIso := unitIso K
    whiskerLeft_eq := fun _ _ _ _ => rfl
    whiskerRight_eq := fun _ _ => rfl
    tensorHom_eq := fun f g => (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans <|
        (Category.assoc _ _ _).symm.trans <|
          congrArg (· ≫ _) (MonoidalCategory.tensorHom_def f.hom g.hom).symm
    associator_eq := fun _ _ _ => rfl
    leftUnitor_eq := fun _ => rfl
    rightUnitor_eq := fun _ => rfl }

end Published5.ConnectionCategory
