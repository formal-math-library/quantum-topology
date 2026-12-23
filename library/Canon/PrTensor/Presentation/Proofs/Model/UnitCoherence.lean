import Canon.PrTensor.Presentation.Proofs.Model.CopowerExchange
import Canon.PrTensor.Presentation.Proofs.Model.UnitConstraint

/-!
# Coherence of the constraints on the colours of one point

The associativity, symmetry and unit isomorphisms of the products with the trivial collage are
natural, respect composition and units, and satisfy the coherence laws. Each law is one of the
laws of comparisons of copowers.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.TensModel.UnitVect

open Canon

open BraidedDualizability.TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B : Collage k P}
  {t u v r tu uv tv vr tuv uvr w' : Bool}

/-- Associativity is natural. -/
theorem colourα_naturality (p₁ : ColourSplit t u tu) (p₂ : ColourSplit tu v w')
    (p₃ : ColourSplit u v uv) (p₄ : ColourSplit t uv w') {i j : P} (h : i ≤ j)
    {X X' : (colourCollage B t).Cell i j h} (f : X ⟶ X')
    {Y Y' : (colourCollage B u).Cell i j h} (g : Y ⟶ Y')
    {Z Z' : (colourCollage B v).Cell i j h} (e : Z ⟶ Z') :
    (colourProd B p₂).map h ((colourProd B p₁).map h f g) e ≫
        (colourα B p₁ p₂ p₃ p₄ h X' Y' Z').hom =
      (colourα B p₁ p₂ p₃ p₄ h X Y Z).hom ≫
        (colourProd B p₄).map h f ((colourProd B p₃).map h g e) := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · exact assocIso_naturality _ _ _ f g e
  · have e₁ := commIso_naturality (copower (B.hom i j h)) (rightCopower (B.hom i j h))
      (copower (B.hom i j h)) (rightCopower (B.hom i j h)) f e g
    rw [← bimap_flip (rightCopower (B.hom i j h)).act,
      ← bimap_flip (rightCopower (B.hom i j h)).act] at e₁
    exact e₁
  · have e₁ := revAssocIso_naturality (rightCopower (B.hom i j h)) (rightCopower (B.hom i j h))
      (rightCopower (B.hom i j h)) g e f
    rw [← bimap_flip (rightCopower (B.hom i j h)).act,
      ← bimap_flip (rightCopower (B.hom i j h)).act,
      ← bimap_flip (rightCopower (B.hom i j h)).act] at e₁
    exact e₁

/-- Symmetry is natural. -/
theorem colourσ_naturality (p₁ : ColourSplit t u w') (p₂ : ColourSplit u t w') {i j : P}
    (h : i ≤ j) {X X' : (colourCollage B t).Cell i j h} (f : X ⟶ X')
    {Y Y' : (colourCollage B u).Cell i j h} (g : Y ⟶ Y') :
    (colourProd B p₁).map h f g ≫ (colourσ B p₁ p₂ h X' Y').hom =
      (colourσ B p₁ p₂ h X Y).hom ≫ (colourProd B p₂).map h g f := by
  cases p₁ <;> cases p₂
  · refine tensor_hom_ext fun x y ↦ ?_
    change _ ≫ bimap (curriedTensor _) f g ≫ (β_ X' Y').hom =
      _ ≫ (β_ X Y).hom ≫ bimap (curriedTensor _) g f
    rw [pair_bimap_curriedTensor_assoc, pair_braiding, pair_braiding_assoc,
      pair_bimap_curriedTensor]
  · exact (compareIso_naturality _ _ f g).trans (congrArg (_ ≫ ·) (bimap_flip _ f g).symm)
  · exact (congrArg (· ≫ _) (bimap_flip _ g f)).trans (compareIso_naturality _ _ g f)

/-- The unit isomorphism is natural. -/
theorem colourυ_naturality (he : t = false) (p : ColourSplit t u u) {i j : P}
    (h : i ≤ j) {X X' : (colourCollage B u).Cell i j h} (f : X ⟶ X') :
    (colourProd B p).map h (𝟙 ((colourOne B he).cell i j h)) f ≫ (colourυ B he p h X').hom =
      (colourυ B he p h X).hom ≫ f := by
  cases p with
  | left => exact unitIso_naturality _ f

/-- Associativity commutes with composition. -/
theorem colourα_comp (p₁ : ColourSplit t u tu) (p₂ : ColourSplit tu v w')
    (p₃ : ColourSplit u v uv) (p₄ : ColourSplit t uv w') {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (colourCollage B t).Cell i j h) (Y : (colourCollage B u).Cell i j h)
    (Z : (colourCollage B v).Cell i j h) (X' : (colourCollage B t).Cell j l h')
    (Y' : (colourCollage B u).Cell j l h') (Z' : (colourCollage B v).Cell j l h') :
    ((colourProd B p₂).interchange h h' _ _ _ _).hom ≫
        (colourProd B p₂).map (h.trans h') ((colourProd B p₁).interchange h h' X Y X' Y').hom
          (𝟙 _) ≫ (colourα B p₁ p₂ p₃ p₄ (h.trans h') _ _ _).hom =
      (colourCollage B w').mulHom h h' (colourα B p₁ p₂ p₃ p₄ h X Y Z).hom
          (colourα B p₁ p₂ p₃ p₄ h' X' Y' Z').hom ≫
        ((colourProd B p₄).interchange h h' _ _ _ _).hom ≫
          (colourProd B p₄).map (h.trans h') (𝟙 _)
            ((colourProd B p₃).interchange h h' Y Z Y' Z').hom := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · exact assocIso_comp _ (colourCopower B v) h h' X Y X' Y' Z Z'
      (copowerInterchange_trivial h h' X Y X' Y')
  · exact commIso_comp B (fun i j h ↦ copower (B.hom i j h))
      (fun i j h ↦ rightCopower (B.hom i j h)) h h' X Z X' Z' Y Y'
  · exact revAssocIso_comp B (fun i j h ↦ rightCopower (B.hom i j h)) h h' Y Z Y' Z' X X'
      (copowerInterchange_trivial h h' Y Z Y' Z')

/-- Associativity respects units. -/
theorem colourα_unit (p₁ : ColourSplit t u tu) (p₂ : ColourSplit tu v w')
    (p₃ : ColourSplit u v uv) (p₄ : ColourSplit t uv w') (i : P) :
    ((colourProd B p₂).unitIso i).hom ≫
        (colourProd B p₂).map le_rfl ((colourProd B p₁).unitIso i).hom (𝟙 _) ≫
          (colourα B p₁ p₂ p₃ p₄ le_rfl _ _ _).hom =
      ((colourProd B p₄).unitIso i).hom ≫
        (colourProd B p₄).map le_rfl (𝟙 _) ((colourProd B p₃).unitIso i).hom := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · exact unit_assocIso _ _ _ ((colourCollage B v).unit i) tensorCopower_ι_one
  · exact unit_commIso _ _ _ _ (B.unit i)
  · exact unit_revAssocIso _ _ _ (B.unit i) tensorCopower_ι_one

/-- Symmetry commutes with composition. -/
theorem colourσ_comp (p₁ : ColourSplit t u w') (p₂ : ColourSplit u t w') {i j l : P} (h : i ≤ j)
    (h' : j ≤ l) (X : (colourCollage B t).Cell i j h) (Y : (colourCollage B u).Cell i j h)
    (X' : (colourCollage B t).Cell j l h') (Y' : (colourCollage B u).Cell j l h') :
    ((colourProd B p₁).interchange h h' X Y X' Y').hom ≫
        (colourσ B p₁ p₂ (h.trans h') _ _).hom =
      (colourCollage B w').mulHom h h' (colourσ B p₁ p₂ h X Y).hom
          (colourσ B p₁ p₂ h' X' Y').hom ≫
        ((colourProd B p₂).interchange h h' Y X Y' X').hom := by
  cases p₁ <;> cases p₂
  · exact ((congrArg (· ≫ _) (copowerInterchange_trivial h h' X Y X' Y')).trans
      (bimap_braiding_tensorμ X Y X' Y')).trans
        (congrArg (_ ≫ ·) (copowerInterchange_trivial h h' Y X Y' X').symm)
  · exact compareIso_comp B (fun i j h ↦ copower (B.hom i j h))
      (fun i j h ↦ rightCopower (B.hom i j h)) h h' X X' Y Y'
  · exact compareIso_comp B (fun i j h ↦ rightCopower (B.hom i j h))
      (fun i j h ↦ copower (B.hom i j h)) h h' Y Y' X X'

/-- Symmetry respects units. -/
theorem colourσ_unit (p₁ : ColourSplit t u w') (p₂ : ColourSplit u t w') (i : P) :
    ((colourProd B p₁).unitIso i).hom ≫ (colourσ B p₁ p₂ le_rfl _ _).hom =
      ((colourProd B p₂).unitIso i).hom := by
  cases p₁ <;> cases p₂
  · change tensorCopower.ι (𝟙_ (code k).Obj) (𝟙_ _) (𝟙 _) ≫ (β_ _ _).hom =
      tensorCopower.ι (𝟙_ (code k).Obj) (𝟙_ _) (𝟙 _)
    rw [tensorCopower_ι_one]
    exact pair_braiding _ _
  · exact ι_compareIso_hom _ _ _ (B.unit i) _
  · exact ι_compareIso_hom _ _ _ (B.unit i) _

/-- The unit isomorphism commutes with composition. -/
theorem colourυ_comp (he : t = false) (p : ColourSplit t u u) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (colourCollage B u).Cell i j h) (X' : (colourCollage B u).Cell j l h') :
    ((colourProd B p).interchange h h' _ X _ X').hom ≫
        (colourProd B p).map (h.trans h') ((colourOne B he).compIso h h').hom (𝟙 _) ≫
          (colourυ B he p (h.trans h') _).hom =
      (colourCollage B u).mulHom h h' (colourυ B he p h X).hom (colourυ B he p h' X').hom := by
  cases p with
  | left => exact unitIso_comp (colourCollage B u) (colourCopower B u) h h' X X'

/-- The unit isomorphism respects units. -/
theorem colourυ_unit (he : t = false) (p : ColourSplit t u u) (i : P) :
    ((colourProd B p).unitIso i).hom ≫
        (colourProd B p).map le_rfl ((colourOne B he).unitIso i).hom (𝟙 _) ≫
          (colourυ B he p le_rfl _).hom = 𝟙 _ := by
  cases p with
  | left =>
    change (colourCopower B u i i le_rfl).ι _ _ (𝟙 _) ≫
      bimap (colourCopower B u i i le_rfl).act (𝟙 (𝟙_ (code k).Obj)) (𝟙 _) ≫
        ((colourCopower B u i i le_rfl).unitIso ((colourCollage B u).unit i)).hom = 𝟙 _
    simp

/-- The pentagon. -/
theorem colourα_pentagon (a : ColourSplit t u tu) (b : ColourSplit tu v tuv)
    (c : ColourSplit tuv r w') (d : ColourSplit u v uv) (e : ColourSplit t uv tuv)
    (f : ColourSplit uv r uvr) (g : ColourSplit t uvr w') (p : ColourSplit v r vr)
    (q : ColourSplit u vr uvr) (s : ColourSplit tu vr w') {i j : P} (h : i ≤ j)
    (X : (colourCollage B t).Cell i j h) (Y : (colourCollage B u).Cell i j h)
    (Z : (colourCollage B v).Cell i j h) (O : (colourCollage B r).Cell i j h) :
    (colourProd B c).map h (colourα B a b d e h X Y Z).hom (𝟙 O) ≫
        (colourα B e c f g h X _ O).hom ≫
          (colourProd B g).map h (𝟙 X) (colourα B d f p q h Y Z O).hom =
      (colourα B b c p s h _ Z O).hom ≫ (colourα B a s q g h X Y _).hom := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;>
    cases p <;> cases q <;> cases s
  · exact pentagon_assoc _ X Y Z O (assocIso_tensorCopower X Y Z)
  · exact pentagon_comm_left _ _ X Y O Z
  · exact pentagon_comm_right _ _ X Z O Y
  · exact pentagon_rev _ Y Z O X (assocIso_tensorCopower Y Z O)

/-- The hexagon. -/
theorem colourσ_hexagon (a : ColourSplit t u tu) (b : ColourSplit tu v w')
    (c : ColourSplit u v uv) (d : ColourSplit t uv w') (e : ColourSplit uv t w')
    (f : ColourSplit u t tu) (g : ColourSplit t v tv) (p : ColourSplit u tv w')
    (q : ColourSplit v t tv) {i j : P} (h : i ≤ j) (X : (colourCollage B t).Cell i j h)
    (Y : (colourCollage B u).Cell i j h) (Z : (colourCollage B v).Cell i j h) :
    (colourα B a b c d h X Y Z).hom ≫ (colourσ B d e h X _).hom ≫
        (colourα B c e q p h Y Z X).hom =
      (colourProd B b).map h (colourσ B a f h X Y).hom (𝟙 Z) ≫ (colourα B f b g p h Y X Z).hom ≫
        (colourProd B p).map h (𝟙 Y) (colourσ B g q h X Z).hom := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;>
    cases p <;> cases q
  · change (assocIso tensorCopower tensorCopower tensorCopower X Y Z).hom ≫
        (β_ X (Y ⊗ Z)).hom ≫ (assocIso tensorCopower tensorCopower tensorCopower Y Z X).hom =
      bimap (curriedTensor (code k).Obj) (β_ X Y).hom (𝟙 Z) ≫
        (assocIso tensorCopower tensorCopower tensorCopower Y X Z).hom ≫
          bimap (curriedTensor (code k).Obj) (𝟙 Y) (β_ X Z).hom
    rw [assocIso_tensorCopower, assocIso_tensorCopower, assocIso_tensorCopower]
    change _ = ((β_ X Y).hom ▷ Z ≫ (Y ⊗ X) ◁ 𝟙 Z) ≫ (α_ Y X Z).hom ≫
      𝟙 Y ▷ (X ⊗ Z) ≫ Y ◁ (β_ X Z).hom
    rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.comp_id,
      Category.id_comp]
    exact BraidedCategory.hexagon_forward X Y Z
  · exact hexagon_left _ _ X Y Z
  · exact hexagon_middle _ _ X Z Y
  · exact hexagon_right _ _ Y Z X

/-- Symmetry is an involution. -/
theorem colourσ_σ (p₁ : ColourSplit t u w') (p₂ : ColourSplit u t w') {i j : P} (h : i ≤ j)
    (X : (colourCollage B t).Cell i j h) (Y : (colourCollage B u).Cell i j h) :
    (colourσ B p₁ p₂ h X Y).hom ≫ (colourσ B p₂ p₁ h Y X).hom = 𝟙 _ := by
  cases p₁ <;> cases p₂
  · exact SymmetricCategory.symmetry X Y
  · exact compareIso_hom_compareIso_hom _ _ X Y
  · exact compareIso_hom_compareIso_hom _ _ Y X

/-- The triangle. -/
theorem colourα_υ (he : r = false) (a : ColourSplit r t t) (b : ColourSplit t u w')
    (c : ColourSplit r w' w') {i j : P} (h : i ≤ j) (X : (colourCollage B t).Cell i j h)
    (Y : (colourCollage B u).Cell i j h) :
    (colourα B a b b c h _ X Y).hom ≫ (colourυ B he c h _).hom =
      (colourProd B b).map h (colourυ B he a h X).hom (𝟙 Y) := by
  cases a
  cases b <;> cases c
  · exact triangle_assoc _ X Y (unitIso_tensorCopower X)
  · exact triangle_comm _ _ Y X

end BraidedDualizability.TensModel.UnitVect

end
