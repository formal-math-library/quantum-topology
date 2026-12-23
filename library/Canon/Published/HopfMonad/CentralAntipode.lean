/-
The antipodes of the central Hopf monad of a rigid category.
-/
import Canon.Lemmas.Links.HopfMonad.CentralAntipode

/-!
# The antipodes of the central Hopf monad

Let `C` be a rigid monoidal category with a centralizer `Z`, and let `∂_{V,Y} : V ⊗ Y ⟶ Y ⊗ Z(V)` be
the universal natural transformation.

* `Published.HopfMonad.leftAntipode`: the left antipode `S_X : Z(∨Z(X)) ⟶ ∨X`.
* `Published.HopfMonad.rightAntipode`: the right antipode `S_X : Z(Z(X)∨) ⟶ X∨`.
-/

universe v u

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Published.HopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism `r : Z(V) ⟶ W` with `(Y ⊗ r) ∂_{V,Y} = ξ_Y` that a natural family
`ξ_Y : V ⊗ Y ⟶ Y ⊗ W` induces. -/
def universalLift [RightRigidCategory C] (Z : Centralizer C) {V W : C} (ξ : ∀ Y : C, V ⊗ Y ⟶ Y ⊗ W)
    (hξ : ∀ {Y Y' : C} (f : Y ⟶ Y'), V ◁ f ≫ ξ Y' = ξ Y ≫ f ▷ W) : Z.functor.obj V ⟶ W :=
  Cowedge.IsColimit.desc (Z.isColimit V)
    (fun Y => (α_ _ _ _).hom ≫ (Yᘁ : C) ◁ ξ Y ≫ (α_ _ _ _).inv ≫ ε_ Y Yᘁ ▷ W ≫ (λ_ W).hom)
    fun X Y f => by
      dsimp
      rw [associator_naturality_left_assoc, associator_naturality_right_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hξ f,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation]

/-- The defining property of the induced morphism. -/
theorem universalMap_universalLift [RightRigidCategory C] (Z : Centralizer C) {V W : C}
    (ξ : ∀ Y : C, V ⊗ Y ⟶ Y ⊗ W)
    (hξ : ∀ {Y Y' : C} (f : Y ⟶ Y'), V ◁ f ≫ ξ Y' = ξ Y ≫ f ▷ W) (Y : C) :
    universalMap Z V Y ≫ Y ◁ universalLift Z ξ hξ = ξ Y := by
  have h : Z.ι V Y ≫ universalLift Z ξ hξ =
      (α_ _ _ _).hom ≫ (Yᘁ : C) ◁ ξ Y ≫ (α_ _ _ _).inv ≫ ε_ Y Yᘁ ▷ W ≫ (λ_ W).hom :=
    Cowedge.IsColimit.π_desc _ _ _ _
  calc
    _ = 𝟙 _ ⊗≫ η_ Y Yᘁ ▷ (V ⊗ Y) ⊗≫ Y ◁ (Z.ι V Y ≫ universalLift Z ξ hξ) := by
      dsimp only [universalMap]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ Y Yᘁ ▷ (V ⊗ Y) ≫ (Y ⊗ (Yᘁ : C)) ◁ ξ Y) ⊗≫ Y ◁ ε_ Y Yᘁ ▷ W ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ ξ Y ⊗≫ (η_ Y Yᘁ ▷ Y ⊗≫ Y ◁ ε_ Y Yᘁ) ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The universal natural transformation is natural in its second argument. -/
theorem universalMap_naturality [RightRigidCategory C] (Z : Centralizer C) (V : C) {Y Y' : C}
    (f : Y ⟶ Y') :
    V ◁ f ≫ universalMap Z V Y' = universalMap Z V Y ≫ f ▷ (Z.cowedge V).pt := by
  rw [universalMap_eq, universalMap_eq]
  exact CentralMonad.bend_natural (Z.isDinatural_leg V) f

variable [RigidCategory C] (Z : Centralizer C)

/-- The left duals of the universal natural transformation form a natural family. -/
theorem leftTranspose_universalMap_naturality (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    ((Z.functor.obj X)ᘁ : C) ◁ f ≫ leftTranspose (universalMap Z X (ᘁY' : C)) =
      leftTranspose (universalMap Z X (ᘁY : C)) ≫ f ▷ (Xᘁ : C) := by
  have := isHopfMonad_toMonad Z.centralStructure
  obtain ⟨t⟩ := Monad.nonempty_leftAntipode (T := Z.centralStructure.toMonad)
    Monad.IsHopfMonad.isIso_leftFusion
  rw [← universalMap_leftAntipode Z.centralStructure t X Y,
    ← universalMap_leftAntipode Z.centralStructure t X Y', ← Category.assoc,
    universalMap_naturality, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (whisker_exchange f (t.app X)).symm

/-- The right duals of the universal natural transformation form a natural family. -/
theorem rightTranspose_universalMap_naturality (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    (ᘁ(Z.functor.obj X) : C) ◁ f ≫ rightTranspose (universalMap Z X (Y'ᘁ : C)) =
      rightTranspose (universalMap Z X (Yᘁ : C)) ≫ f ▷ (ᘁX : C) := by
  have := isHopfMonad_toMonad Z.centralStructure
  obtain ⟨t⟩ := Monad.nonempty_rightAntipode (T := Z.centralStructure.toMonad)
    Monad.IsHopfMonad.isIso_rightFusion
  rw [← universalMap_rightAntipode Z.centralStructure t X Y,
    ← universalMap_rightAntipode Z.centralStructure t X Y', ← Category.assoc,
    universalMap_naturality, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (whisker_exchange f (t.app X)).symm

/-- The *left antipode* of the central Hopf monad of a rigid category: the family of morphisms
`S_X : Z(∨Z(X)) ⟶ ∨X` with `(Y ⊗ S_X) ∂_{∨Z(X),Y} = ∨(∂_{X,Y∨})`.

See more: bruguieres-virelizier-quantum-double-hopf p.28
See more: shimizu-non-degeneracy-conditions p.8
Convention: the central Hopf monad is the centralizer of the identity Hopf monad, whose antipodes are identities. -/
def leftAntipode (X : C) : Z.functor.obj ((Z.functor.obj X)ᘁ : C) ⟶ (Xᘁ : C) :=
  universalLift Z (fun Y => leftTranspose (universalMap Z X (ᘁY : C)))
    (leftTranspose_universalMap_naturality Z X)

/-- The *right antipode* of the central Hopf monad of a rigid category: the family of morphisms
`S_X : Z(Z(X)∨) ⟶ X∨` with `(Y ⊗ S_X) ∂_{Z(X)∨,Y} = (∂_{X,∨Y})∨`.

See more: bruguieres-virelizier-quantum-double-hopf p.28
See more: shimizu-non-degeneracy-conditions p.8
Convention: the central Hopf monad is the centralizer of the identity Hopf monad, whose antipodes are identities. -/
def rightAntipode (X : C) : Z.functor.obj (ᘁ(Z.functor.obj X) : C) ⟶ (ᘁX : C) :=
  universalLift Z (fun Y => rightTranspose (universalMap Z X (Yᘁ : C)))
    (rightTranspose_universalMap_naturality Z X)

end Published.HopfMonad
