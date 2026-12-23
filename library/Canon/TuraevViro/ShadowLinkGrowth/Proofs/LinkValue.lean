/-
The value of two linked theta graphs in a ribbon category.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.VertexTwist

/-!
# The value of two linked theta graphs

A morphism `X : A ⟶ B ⊗ Z` with a morphism back, and a strand `g` that circles `A` against the
orientation and splits into `al` and `be`, of which `al` circles `Z`: the trace of this picture is
natural in `A`, `B` and `Z`.  A strand added to the pair along a face of one graph is unlinked
but for one edge of the other, so it multiplies the value by the scalar of a Hopf link.

## Main definitions and results

* `TuraevViro.ShadowLink.encircle`, `TuraevViro.ShadowLink.linkValue`.
* `TuraevViro.ShadowLink.linkValue_comp_whiskerRight`, `linkValue_comp_whiskerLeft`,
  `linkValue_comp`: naturality.
* `TuraevViro.ShadowLink.linkValue_whiskerLeft`, `linkValue_whiskerRight`, `linkValue_insert`:
  the three faces.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory
open Canon Canon.StateSum

namespace TuraevViro.ShadowLink

universe v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {g al be : C} (xi : g ⟶ al ⊗ be) (yi : al ⊗ be ⟶ g)

/-- The strand `g` splits, its part `al` circles `Z`, and the parts merge. -/
def encircle (Z : C) : Z ⊗ g ⟶ Z ⊗ g :=
  Z ◁ xi ≫ (α_ Z al be).inv ≫ ((β_ Z al).hom ≫ (β_ al Z).hom) ▷ be ≫ (α_ Z al be).hom ≫ Z ◁ yi

/-- The encircling is natural. -/
theorem encircle_naturality {Z Z' : C} (f : Z ⟶ Z') :
    f ▷ g ≫ encircle xi yi Z' = encircle xi yi Z ≫ f ▷ g := by
  have hd : f ▷ al ≫ (β_ Z' al).hom ≫ (β_ al Z').hom =
      ((β_ Z al).hom ≫ (β_ al Z).hom) ≫ f ▷ al := by
    rw [braiding_naturality_left_assoc, braiding_naturality_right, Category.assoc]
  simp only [encircle, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    hd, comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange]

/-- A strand crossing `g` below a splitting. -/
theorem braiding_comp_split (p : C) :
    p ◁ xi ≫ (α_ p al be).inv ≫ (β_ p al).hom ▷ be ≫ (α_ al p be).hom =
      (β_ p g).hom ≫ xi ▷ p ≫ (α_ al be p).hom ≫ al ◁ (β_ p be).inv := by
  rw [← braiding_naturality_right_assoc p xi, braiding_tensor_right_hom]
  simp

/-- A strand crossing `g` above a merging. -/
theorem merge_comp_braiding (p : C) :
    (α_ al p be).inv ≫ (β_ al p).hom ▷ be ≫ (α_ p al be).hom ≫ p ◁ yi =
      al ◁ (β_ be p).inv ≫ (α_ al be p).inv ≫ yi ▷ p ≫ (β_ g p).hom := by
  rw [braiding_naturality_left yi p, braiding_tensor_left_hom]
  simp

/-- Encircling a pair of strands: the new one is unlinked but for a circle about `be`. -/
theorem encircle_tensor (Z p : C) :
    encircle xi yi (Z ⊗ p) =
      (α_ Z p g).hom ≫ Z ◁ (β_ p g).hom ≫ (α_ Z g p).inv ≫
        (Z ◁ xi ≫ (α_ Z al be).inv ≫ ((β_ Z al).hom ≫ (β_ al Z).hom) ▷ be) ▷ p ≫
          (α_ (Z ⊗ al) be p).hom ≫ (Z ⊗ al) ◁ monodromyInv be p ≫ (α_ (Z ⊗ al) be p).inv ≫
            ((α_ Z al be).hom ≫ Z ◁ yi) ▷ p ≫
              (α_ Z g p).hom ≫ Z ◁ (β_ g p).hom ≫ (α_ Z p g).inv := by
  calc encircle xi yi (Z ⊗ p)
      = 𝟙 _ ⊗≫ Z ◁ (p ◁ xi ≫ (α_ p al be).inv ≫ (β_ p al).hom ▷ be ≫ (α_ al p be).hom) ⊗≫
          ((β_ Z al).hom ≫ (β_ al Z).hom) ▷ (p ⊗ be) ⊗≫
            Z ◁ ((α_ al p be).inv ≫ (β_ al p).hom ▷ be ≫ (α_ p al be).hom ≫ p ◁ yi) ⊗≫ 𝟙 _ := by
        rw [encircle, braiding_tensor_left_hom, braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ ((β_ p g).hom ≫ xi ▷ p) ⊗≫
          ((Z ⊗ al) ◁ (β_ p be).inv ≫ ((β_ Z al).hom ≫ (β_ al Z).hom) ▷ (p ⊗ be)) ⊗≫
            Z ◁ (al ◁ (β_ be p).inv ≫ (α_ al be p).inv ≫ yi ▷ p ≫ (β_ g p).hom) ⊗≫ 𝟙 _ := by
        rw [braiding_comp_split, merge_comp_braiding]
        monoidal
    _ = _ := by
        rw [whisker_exchange, monodromyInv]
        monoidal

/-- The inverse double braiding with a pair, the first strand outside. -/
theorem monodromyInv_tensor_left (p A : C) :
    monodromyInv (p ⊗ A) g =
      (α_ p A g).hom ≫ p ◁ (β_ g A).inv ≫ (α_ p g A).inv ≫ monodromyInv p g ▷ A ≫
        (α_ p g A).hom ≫ p ◁ (β_ A g).inv ≫ (α_ p A g).inv := by
  simp [monodromyInv]

/-- The inverse double braiding with a pair, the second strand outside. -/
theorem monodromyInv_tensor_right (A p : C) :
    monodromyInv (A ⊗ p) g =
      (α_ A p g).hom ≫ A ◁ (β_ g p).inv ≫ (α_ A g p).inv ≫ monodromyInv A g ▷ p ≫
        (α_ A g p).hom ≫ A ◁ (β_ p g).inv ≫ (α_ A p g).inv := by
  simp [monodromyInv]

/-- The inverse double braiding is natural. -/
theorem monodromyInv_naturality {A A' : C} (f : A ⟶ A') :
    f ▷ g ≫ monodromyInv A' g = monodromyInv A g ≫ f ▷ g := by
  simp [monodromyInv]

end Braided

section Ribbon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFiniteSemisimpleSpherical ℂ C]

/-- The scalar trace on a product is that of the left partial trace. -/
theorem traceScalar_tensor_left {W X : C} (F : W ⊗ X ⟶ W ⊗ X) :
    traceScalar ℂ (W ⊗ X) F = traceScalar ℂ X (leftPartialTrace W F) := by
  rw [traceScalar_apply, traceScalar_apply, IsSpherical.trace_eq, IsSpherical.trace_eq,
    rightCatTrace_tensor_eq]

/-- The scalar trace on a product is that of the right partial trace. -/
theorem traceScalar_tensor_right {X W : C} (F : X ⊗ W ⟶ X ⊗ W) :
    traceScalar ℂ (X ⊗ W) F = traceScalar ℂ X (rightPartialTrace W F) := by
  rw [traceScalar_apply, traceScalar_apply, catTrace_tensor_eq]

variable {g al be : C} (xi : g ⟶ al ⊗ be) (yi : al ⊗ be ⟶ g)

/-- The value of the pair of graphs with the vertices `X`, `Y` and `xi`, `yi`. -/
def linkValue {A B Z : C} (X : A ⟶ B ⊗ Z) (Y : B ⊗ Z ⟶ A) : ℂ :=
  traceScalar ℂ (A ⊗ g) (X ▷ g ≫ (α_ B Z g).hom ≫ B ◁ encircle xi yi Z ≫ (α_ B Z g).inv ≫
    Y ▷ g ≫ monodromyInv A g)

variable {A A' B B' Z Z' : C}

theorem linkValue_smul_left (c : ℂ) (X : A ⟶ B ⊗ Z) (Y : B ⊗ Z ⟶ A) :
    linkValue xi yi (c • X) Y = c * linkValue xi yi X Y := by
  simp only [linkValue, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, map_smul, smul_eq_mul]

theorem linkValue_smul_right (c : ℂ) (X : A ⟶ B ⊗ Z) (Y : B ⊗ Z ⟶ A) :
    linkValue xi yi X (c • Y) = c * linkValue xi yi X Y := by
  simp only [linkValue, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    map_smul, smul_eq_mul]

theorem linkValue_sum_left {ι : Type*} (s : Finset ι) (X : ι → (A ⟶ B ⊗ Z)) (Y : B ⊗ Z ⟶ A) :
    linkValue xi yi (∑ n ∈ s, X n) Y = ∑ n ∈ s, linkValue xi yi (X n) Y := by
  simp only [linkValue, sum_whiskerRight, Preadditive.sum_comp, map_sum]

/-- Naturality in the left edge. -/
theorem linkValue_comp_whiskerRight (X : A ⟶ B ⊗ Z) (f : B ⟶ B') (Y : B' ⊗ Z ⟶ A) :
    linkValue xi yi (X ≫ f ▷ Z) Y = linkValue xi yi X (f ▷ Z ≫ Y) := by
  simp only [linkValue, comp_whiskerRight, Category.assoc]
  refine congrArg (fun m => traceScalar ℂ _ (X ▷ g ≫ m)) ?_
  calc _ = 𝟙 _ ⊗≫ (f ▷ (Z ⊗ g) ≫ B' ◁ encircle xi yi Z) ⊗≫ (Y ▷ g ≫ monodromyInv A g) := by
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- Naturality in the right edge. -/
theorem linkValue_comp_whiskerLeft (X : A ⟶ B ⊗ Z) (f : Z ⟶ Z') (Y : B ⊗ Z' ⟶ A) :
    linkValue xi yi (X ≫ B ◁ f) Y = linkValue xi yi X (B ◁ f ≫ Y) := by
  simp only [linkValue, comp_whiskerRight, Category.assoc]
  refine congrArg (traceScalar ℂ _) ?_
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    encircle_naturality, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc]

/-- Naturality in the lower edge. -/
theorem linkValue_comp (a : A ⟶ A') (X : A' ⟶ B ⊗ Z) (Y : B ⊗ Z ⟶ A) :
    linkValue xi yi (a ≫ X) Y = linkValue xi yi X (Y ≫ a) := by
  simp only [linkValue, comp_whiskerRight, Category.assoc]
  rw [traceScalar_comp_comm]
  simp only [Category.assoc]
  rw [← monodromyInv_naturality]

/-- A face on the left: the added strand circles `g` alone. -/
theorem linkValue_whiskerLeft (p : C) {c : ℂ}
    (hc : leftPartialTrace p (monodromyInv p g) = c • 𝟙 g) (X : A ⟶ B ⊗ Z) (Y : B ⊗ Z ⟶ A) :
    linkValue xi yi (p ◁ X ≫ (α_ p B Z).inv) ((α_ p B Z).hom ≫ p ◁ Y) =
      c * linkValue xi yi X Y := by
  set R := X ▷ g ≫ (α_ B Z g).hom ≫ B ◁ encircle xi yi Z ≫ (α_ B Z g).inv ≫ Y ▷ g with hR
  have e : linkValue xi yi X Y = traceScalar ℂ (A ⊗ g) (R ≫ monodromyInv A g) := by
    simp only [linkValue, hR, Category.assoc]
  calc linkValue xi yi (p ◁ X ≫ (α_ p B Z).inv) ((α_ p B Z).hom ≫ p ◁ Y)
      = traceScalar ℂ _ (((α_ p A g).hom ≫ p ◁ (R ≫ (β_ g A).inv)) ≫
          ((α_ p g A).inv ≫ monodromyInv p g ▷ A ≫ (α_ p g A).hom) ≫
            p ◁ (β_ A g).inv ≫ (α_ p A g).inv) := by
        rw [linkValue, monodromyInv_tensor_left, hR]
        refine congrArg (traceScalar ℂ _) ?_
        monoidal
    _ = traceScalar ℂ (p ⊗ g ⊗ A) (p ◁ 𝟙 _ ≫
          ((α_ p g A).inv ≫ monodromyInv p g ▷ A ≫ (α_ p g A).hom) ≫
            p ◁ ((β_ A g).inv ≫ R ≫ (β_ g A).inv)) := by
        rw [traceScalar_comp_comm]
        simp
    _ = c * linkValue xi yi X Y := by
        rw [traceScalar_tensor_left, leftPartialTrace_naturality, leftPartialTrace_whiskerRight,
          hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Category.id_comp,
          Linear.smul_comp, Category.id_comp, map_smul, smul_eq_mul, traceScalar_comp_comm,
          Category.assoc, e]
        rfl

/-- A face on the right: the added strand circles `be` alone. -/
theorem linkValue_whiskerRight (p : C) {c : ℂ}
    (hc : rightPartialTrace p (monodromyInv be p) = c • 𝟙 be) (X : A ⟶ B ⊗ Z) (Y : B ⊗ Z ⟶ A) :
    linkValue xi yi (X ▷ p ≫ (α_ B Z p).hom) ((α_ B Z p).inv ≫ Y ▷ p) =
      c * linkValue xi yi X Y := by
  set P₁ := X ▷ g ≫ (α_ B Z g).hom ≫
    B ◁ (Z ◁ xi ≫ (α_ Z al be).inv ≫ ((β_ Z al).hom ≫ (β_ al Z).hom) ▷ be) ≫
      (α_ B (Z ⊗ al) be).inv with hP₁
  set Q₁ := (α_ B (Z ⊗ al) be).hom ≫ B ◁ ((α_ Z al be).hom ≫ Z ◁ yi) ≫ (α_ B Z g).inv ≫
    Y ▷ g with hQ₁
  set M := P₁ ▷ p ≫ ((α_ (B ⊗ Z ⊗ al) be p).hom ≫ (B ⊗ Z ⊗ al) ◁ monodromyInv be p ≫
    (α_ (B ⊗ Z ⊗ al) be p).inv) ≫ Q₁ ▷ p with hM
  calc linkValue xi yi (X ▷ p ≫ (α_ B Z p).hom) ((α_ B Z p).inv ≫ Y ▷ p)
      = traceScalar ℂ _ ((𝟙 _ ⊗≫ (X ▷ (p ⊗ g) ≫ (B ⊗ Z) ◁ (β_ p g).hom) ⊗≫
          (B ◁ (Z ◁ xi ≫ (α_ Z al be).inv ≫ ((β_ Z al).hom ≫ (β_ al Z).hom) ▷ be)) ▷ p ⊗≫
          (B ⊗ Z ⊗ al) ◁ monodromyInv be p ⊗≫
          (B ◁ ((α_ Z al be).hom ≫ Z ◁ yi)) ▷ p ⊗≫
          ((B ⊗ Z) ◁ (β_ g p).hom ≫ Y ▷ (p ⊗ g)) ⊗≫ 𝟙 _) ≫ monodromyInv (A ⊗ p) g) := by
        rw [linkValue, encircle_tensor]
        refine congrArg (traceScalar ℂ _) ?_
        monoidal
    _ = traceScalar ℂ _ ((((α_ A p g).hom ≫ A ◁ (β_ p g).hom ≫ (α_ A g p).inv) ≫ M ≫
          ((α_ A g p).hom ≫ A ◁ (β_ g p).hom ≫ (α_ A p g).inv)) ≫ monodromyInv (A ⊗ p) g) := by
        refine congrArg (traceScalar ℂ _) ?_
        rw [← whisker_exchange X, whisker_exchange Y, hM, hP₁, hQ₁]
        monoidal
    _ = traceScalar ℂ _ ((A ⊗ g) ◁ 𝟙 p ≫ M ≫ monodromyInv A g ▷ p) := by
        rw [monodromyInv_tensor_right]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc,
          Iso.hom_inv_id_assoc]
        rw [← Category.assoc (α_ A p g).hom, ← Category.assoc ((α_ A p g).hom ≫ _),
          traceScalar_comp_comm]
        simp
    _ = traceScalar ℂ _ (rightPartialTrace p M ≫ monodromyInv A g) := by
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, traceScalar_tensor_right,
          ← Category.id_comp M, ← id_whiskerRight, Category.assoc, rightPartialTrace_naturality,
          Category.id_comp]
        simp
    _ = c * linkValue xi yi X Y := by
        rw [hM, rightPartialTrace_naturality, rightPartialTrace_whiskerLeft, hc,
          MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
          Category.id_comp, Linear.comp_smul, Linear.smul_comp, map_smul, smul_eq_mul, linkValue,
          hP₁, hQ₁, encircle]
        refine congrArg (c * ·) ?_
        refine congrArg (traceScalar ℂ (A ⊗ g)) ?_
        monoidal

/-- The middle face: a strand inserted between the edges circles `al` alone. -/
theorem linkValue_insert {P Q : C} (κ : 𝟙_ C ⟶ P ⊗ Q) (κ' : P ⊗ Q ⟶ 𝟙_ C) {c : ℂ}
    (hc : (λ_ al).inv ≫ κ ▷ al ≫ (α_ P Q al).hom ≫ P ◁ ((β_ Q al).hom ≫ (β_ al Q).hom) ≫
      (α_ P Q al).inv ≫ κ' ▷ al ≫ (λ_ al).hom = c • 𝟙 al)
    (X : A ⟶ B ⊗ Z) (Y : B ⊗ Z ⟶ A) :
    linkValue xi yi
        (X ≫ B ◁ ((λ_ Z).inv ≫ κ ▷ Z ≫ (α_ P Q Z).hom) ≫ (α_ B P (Q ⊗ Z)).inv)
        ((α_ B P (Q ⊗ Z)).hom ≫ B ◁ ((α_ P Q Z).inv ≫ κ' ▷ Z ≫ (λ_ Z).hom) ≫ Y) =
      c * linkValue xi yi X Y := by
  set ins := (λ_ Z).inv ≫ κ ▷ Z ≫ (α_ P Q Z).hom with hins
  set outs := (α_ P Q Z).inv ≫ κ' ▷ Z ≫ (λ_ Z).hom with houts
  have hcore : ins ▷ g ≫ (α_ P (Q ⊗ Z) g).hom ≫ P ◁ encircle xi yi (Q ⊗ Z) ≫
      (α_ P (Q ⊗ Z) g).inv ≫ outs ▷ g = c • encircle xi yi Z := by
    set pre := Z ◁ xi ≫ (α_ Z al be).inv ≫ (β_ Z al).hom ▷ be ≫ (α_ al Z be).hom with hpre
    set post := (α_ al Z be).inv ≫ (β_ al Z).hom ▷ be ≫ (α_ Z al be).hom ≫ Z ◁ yi with hpost
    have he : encircle xi yi Z = pre ≫ post := by
      simp [encircle, hpre, hpost]
    calc _ = 𝟙 _ ⊗≫ (κ ▷ (Z ⊗ g) ≫ (P ⊗ Q) ◁ pre) ⊗≫
          P ◁ ((β_ Q al).hom ≫ (β_ al Q).hom) ▷ (Z ⊗ be) ⊗≫
          ((P ⊗ Q) ◁ post ≫ κ' ▷ (Z ⊗ g)) ⊗≫ 𝟙 _ := by
          rw [encircle, braiding_tensor_left_hom, braiding_tensor_right_hom, hins, houts, hpre,
            hpost]
          monoidal
      _ = pre ≫ ((λ_ al).inv ≫ κ ▷ al ≫ (α_ P Q al).hom ≫
            P ◁ ((β_ Q al).hom ≫ (β_ al Q).hom) ≫ (α_ P Q al).inv ≫ κ' ▷ al ≫ (λ_ al).hom) ▷
              (Z ⊗ be) ≫ post := by
          rw [← whisker_exchange κ pre, whisker_exchange κ' post]
          monoidal
      _ = _ := by
          rw [hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
            Category.id_comp, Linear.comp_smul, he]
  calc linkValue xi yi _ _
      = traceScalar ℂ _ (X ▷ g ≫ (α_ B Z g).hom ≫ B ◁ (ins ▷ g ≫ (α_ P (Q ⊗ Z) g).hom ≫
          P ◁ encircle xi yi (Q ⊗ Z) ≫ (α_ P (Q ⊗ Z) g).inv ≫ outs ▷ g) ≫
            (α_ B Z g).inv ≫ Y ▷ g ≫ monodromyInv A g) := by
        rw [linkValue]
        refine congrArg (traceScalar ℂ _) ?_
        monoidal
    _ = _ := by
        rw [hcore]
        simp only [linkValue, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
          map_smul, smul_eq_mul]

end Ribbon

end TuraevViro.ShadowLink

end
