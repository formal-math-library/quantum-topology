import Canon.PrTensor.Presentation.Proofs.Model.UnitMorita
import Canon.PrTensor.Presentation.Proofs.Model.CopowerExchange
import Canon.PrTensor.Presentation.Proofs.Model4.Core.Plane

/-!
# The trivial plane

The trivial plane has the code of vector spaces on every box and the tensor product for both
compositions; their interchange is the exchange of middle factors. Its rows and its columns are
trivial collages, strictly, and so are those of its restrictions.

## Main definitions

* `BraidedDualizability.BrTensModel.trivialPlane`: the trivial plane.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.BrTensModel

open Canon TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable (k : Type u) [Field k] (P Q : Type) [Preorder P] [Preorder Q]

variable {k} in
/-- The right unitors commute with the exchange of middle factors. -/
theorem tensorμ_rightUnitor (X X' : (code k).Obj) :
    tensorμ X (𝟙_ _) X' (𝟙_ _) ≫
        bimap (curriedTensor (code k).Obj) (𝟙 (X ⊗ X')) (λ_ (𝟙_ _)).hom ≫ (ρ_ (X ⊗ X')).hom =
      bimap (curriedTensor (code k).Obj) (ρ_ X).hom (ρ_ X').hom := by
  refine tensor_hom_ext₄ fun a b c d ↦ ?_
  obtain ⟨r, rfl⟩ := bijective_smul_id.2 b
  obtain ⟨s, rfl⟩ := bijective_smul_id.2 d
  simp

/-- The right unitor on the square of the element of the unit. -/
theorem one_rightUnitor :
    tensorCopower.ι (𝟙_ (code k).Obj) (𝟙_ _) (𝟙 _) ≫
      bimap (curriedTensor (code k).Obj) (𝟙 (𝟙_ _)) (𝟙 (𝟙_ _)) ≫ (ρ_ (𝟙_ _)).hom = 𝟙 _ := by
  refine (congrArg (· ≫ _) tensorCopower_ι_one).trans ?_
  rw [bimap_id]
  exact (congrArg (pair _ _ ≫ ·) (Category.id_comp _)).trans (pair_rightUnitor _)

/-- The plane with vector spaces on every box. -/
def trivialPlane : Plane k P Q where
  row _ _ _ := trivialCollage k P
  vprod _ _ := leftProduct (trivialCollage k P) fun _ _ _ ↦ tensorCopower
  vpoint _ := trivialPoint k P
  vassoc _ _ _ _ _ _ X Y Z := α_ X Y Z
  vassoc_naturality_left _ _ _ _ _ _ _ _ f Y Z := associator_naturality_left f Y Z
  vassoc_naturality_middle _ _ _ _ _ _ X _ _ g Z := associator_naturality_middle X g Z
  vassoc_naturality_right _ _ _ _ _ _ X Y _ _ e := associator_naturality_right X Y e
  vleftUnitor _ _ _ _ := leftUnitorNatIso (code k).Obj
  vrightUnitor _ _ _ _ := rightUnitorNatIso (code k).Obj
  vpentagon _ _ _ _ _ _ _ W X Y Z := MonoidalCategory.pentagon W X Y Z
  vtriangle _ _ _ _ _ X Y := MonoidalCategory.triangle X Y
  vassoc_comp := by
    intro p q r s g g' g'' i j l h h' X Y Z X' Y' Z'
    have hα : ∀ A B C : (code k).Obj,
        α_ A B C = assocIso tensorCopower tensorCopower tensorCopower A B C := fun A B C ↦
      Iso.ext (assocIso_tensorCopower A B C).symm
    erw [hα, hα, hα]
    exact colourα_comp (B := trivialCollage k P) (.left false) (.left false) (.left false)
      (.left false) h h' X Y Z X' Y' Z'
  vassoc_unit _ _ _ i := by
    have hα : ∀ A B C : (code k).Obj,
        α_ A B C = assocIso tensorCopower tensorCopower tensorCopower A B C := fun A B C ↦
      Iso.ext (assocIso_tensorCopower A B C).symm
    erw [hα]
    exact colourα_unit (B := trivialCollage k P) (.left false) (.left false) (.left false)
      (.left false) i
  vleftUnitor_comp := by
    intro p q g i j l h h' X X'
    have hl : ∀ A : (code k).Obj, (leftUnitorNatIso (code k).Obj).hom.app A =
        (tensorCopower.unitIso A).hom := fun A ↦ (unitIso_tensorCopower A).symm
    erw [hl, hl, hl]
    exact colourυ_comp (B := trivialCollage k P) (u := false) rfl (.left false) h h' X X'
  vrightUnitor_comp := by
    intro p q g i j l h h' X X'
    change (copowerInterchange (trivialCollage k P) (fun _ _ _ ↦ tensorCopower) h h' X (𝟙_ _)
      X' (𝟙_ _)).hom ≫ bimap (curriedTensor (code k).Obj) (𝟙 (X ⊗ X')) (λ_ (𝟙_ _)).hom ≫
        (ρ_ (X ⊗ X')).hom =
      bimap (curriedTensor (code k).Obj) (ρ_ X).hom (ρ_ X').hom
    rw [copowerInterchange_trivial]
    exact tensorμ_rightUnitor X X'
  vleftUnitor_unit _ i := by
    have hl : ∀ A : (code k).Obj, (leftUnitorNatIso (code k).Obj).hom.app A =
        (tensorCopower.unitIso A).hom := fun A ↦ (unitIso_tensorCopower A).symm
    erw [hl]
    exact colourυ_unit (B := trivialCollage k P) (u := false) rfl (.left false) i
  vrightUnitor_unit _ _ := one_rightUnitor k

variable {k P Q}

/-- Restrictions of the trivial plane are trivial planes. -/
theorem trivialPlane_restrict {P' Q' : Type} [Preorder P'] [Preorder Q'] (f : P' →o P)
    (e : Q' →o Q) : (trivialPlane k P Q).restrict f e = trivialPlane k P' Q' :=
  rfl

/-- The trivial plane is a diagram of the Morita 4-category. -/
theorem isMorita_trivialPlane : (trivialPlane k P Q).IsMorita where
  row _ _ _ := isMoritaDiagram_trivialCollage
  col _ _ _ := isMoritaDiagram_trivialCollage

end BraidedDualizability.BrTensModel

end
