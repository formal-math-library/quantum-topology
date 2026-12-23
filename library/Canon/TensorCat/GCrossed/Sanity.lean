/-
Tests for braided G-crossed categories and their equivalence.
-/
import Canon.TensorCat.GCrossed
import Canon.Lemmas.TensorCat.PointedSkelCrossed
import Canon.TensorCat.GroupAction.Examples
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.GroupAction
import Canon.Lemmas.TensorCat.GCrossed.OfBraided
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.GradedFamilyExamples
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.RepParity
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.VecG.Conjugation
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Fusion
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

namespace TensorCat

namespace BraidedGCrossed

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' v'' u u' u''

section Model

variable {k : Type w} [Field k] {A : Type u} [Monoid A] {G : Type w'} [Group G]

/-- The braided `G`-crossed structure on the skeletal pointed category of `A` given by a
crossed module `d : A →* G`, `Φ : G →* MulAut A` and scalars `c a b` for the braiding. -/
def pointed (d : A →* G) (Φ : G →* MulAut A) (c : A → A → kˣ)
    (hd : ∀ (g : G) (a : A), d (Φ g a) = g * d a * g⁻¹)
    (hP : ∀ a b : A, Φ (d a) b * a = a * b)
    (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
    (hc₂ : ∀ a a' b : A, c (a * a') b = c a (Φ (d a') b) * c a' b)
    (hc₃ : ∀ (g : G) (a b : A), c (Φ g a) (Φ g b) = c a b) :
    BraidedGCrossed k G (PointedSkel k A) where
  grading := PointedSkel.grading k d
  action := PointedSkel.action k Φ
  braiding := PointedSkel.braidIso d Φ hP c
  map_add := PointedSkel.action_map_add Φ
  map_smul := PointedSkel.action_map_smul Φ
  map_component := PointedSkel.action_map_component d Φ hd
  braiding_naturality_left := PointedSkel.braidIso_naturality_left d Φ hP c
  braiding_naturality_right := PointedSkel.braidIso_naturality_right d Φ hP c
  hexagon_forward := PointedSkel.braidIso_hexagon_forward d Φ hP c hc₁
  hexagon_reverse := PointedSkel.braidIso_hexagon_reverse d Φ hP c hc₂
  braiding_action g h X hX Y := PointedSkel.braidIso_action d Φ hP c hc₃ g h X hX _ Y

/-- The conjugation structure on the skeletal pointed category of a group `G`: the object of
label `a` has degree `a`, the element `g` relabels by conjugation, and every braiding
isomorphism `X_a ⊗ X_b ≅ X_{a b a⁻¹} ⊗ X_a` has scalar `1`. -/
def conj (k : Type w) [Field k] (G : Type u) [Group G] :
    BraidedGCrossed k G (PointedSkel k G) :=
  pointed (MonoidHom.id G) MulAut.conj (fun _ _ => 1)
    (fun g a => by simp [MulAut.conj_apply])
    (fun a b => by simp [MulAut.conj_apply])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => rfl)

/-- A pointed category with group of simple objects `G`, graded by `G` itself and with `G`
acting by conjugation, has a braided `G`-crossed structure. -/
theorem exists_grading_id_action_conj (k : Type w) [Field k] (G : Type u) [Group G] :
    ∃ S : BraidedGCrossed k G (PointedSkel k G),
      S.grading = PointedSkel.grading k (MonoidHom.id G) ∧
        S.action = PointedSkel.action k MulAut.conj :=
  ⟨conj k G, rfl, rfl⟩

/-- The skeletal pointed category of a non-commutative group has a braided `G`-crossed
structure although it has no braiding. -/
theorem nonempty_and_isEmpty_braidedCategory (k : Type w) [Field k] (G : Type u) [Group G]
    (a b : G) (hab : a * b ≠ b * a) :
    Nonempty (BraidedGCrossed k G (PointedSkel k G)) ∧
      IsEmpty (BraidedCategory (PointedSkel k G)) :=
  ⟨⟨conj k G⟩, ⟨fun _ => hab (PointedSkel.as_eq_of_iso (β_ (⟨a⟩ : PointedSkel k G) ⟨b⟩))⟩⟩

/-- In every braided `G`-crossed structure on the skeletal pointed category of `G` graded by
itself, the action is conjugation on labels: `T_a` sends the object of label `b` to the object
of label `a * b * a⁻¹`. -/
theorem action_obj_as_of_grading_id (k : Type w) [Field k] (G : Type u) [Group G]
    (S : BraidedGCrossed k G (PointedSkel k G))
    (hgr : S.grading = PointedSkel.grading k (MonoidHom.id G)) (a b : G) :
    ((S.action.F a).obj ⟨b⟩).as = a * b * a⁻¹ := by
  have hX : S.grading.component a (⟨a⟩ : PointedSkel k G) := by rw [hgr]; rfl
  have h : a * b = ((S.action.F a).obj ⟨b⟩).as * a :=
    PointedSkel.as_eq_of_iso (S.braiding a ⟨a⟩ hX ⟨b⟩)
  exact eq_mul_inv_of_mul_eq h.symm

/-- With the trivial action in place of conjugation there is no braided `G`-crossed structure
on the skeletal pointed category of a non-commutative group graded by itself. -/
theorem not_exists_grading_id_action_trivial (k : Type w) [Field k] (G : Type u) [Group G]
    (a b : G) (hab : a * b ≠ b * a) :
    ¬ ∃ S : BraidedGCrossed k G (PointedSkel k G),
      S.grading = PointedSkel.grading k (MonoidHom.id G) ∧
        S.action = GroupAction.trivial G (PointedSkel k G) := by
  rintro ⟨S, hgr, hact⟩
  have hX : S.grading.component a (⟨a⟩ : PointedSkel k G) := by rw [hgr]; rfl
  have h := PointedSkel.as_eq_of_iso (S.braiding a ⟨a⟩ hX ⟨b⟩)
  rw [hact] at h
  exact hab h

end Model

section Scalars

variable {k : Type w} [Field k] {A : Type u} [Monoid A] {G : Type w'} [Group G]

/-- On the skeletal pointed category with a relabelling action, the first hexagon says that
the scalar of `c_{X, Y ⊗ Z}` is the product of the scalars of `c_{X,Y}` and `c_{X,Z}`. -/
theorem braiding_val_tensor_right (S : BraidedGCrossed k G (PointedSkel k A))
    (Φ : G →* MulAut A) (hact : S.action = PointedSkel.action k Φ) (g : G)
    (X : PointedSkel k A) (hX : S.grading.component g X) (Y Z : PointedSkel k A) :
    (S.braiding g X hX (Y ⊗ Z)).hom.1 =
      (S.braiding g X hX Y).hom.1 * (S.braiding g X hX Z).hom.1 := by
  obtain ⟨gr, act, br, _, _, _, _, _, hf, _, _⟩ := S
  dsimp only at hact
  subst hact
  simpa using congrArg Subtype.val (hf g X hX Y Z)

/-- On the skeletal pointed category with a relabelling action, the second hexagon says that
the scalar of `c_{X ⊗ Y, Z}` is the product of the scalars of `c_{Y,Z}` and
`c_{X, T_h(Z)}`, for `Y` of degree `h`. -/
theorem braiding_val_tensor_left (S : BraidedGCrossed k G (PointedSkel k A))
    (Φ : G →* MulAut A) (hact : S.action = PointedSkel.action k Φ) (g h : G)
    (X Y : PointedSkel k A) (hX : S.grading.component g X) (hY : S.grading.component h Y)
    (Z : PointedSkel k A) :
    (S.braiding (g * h) (X ⊗ Y) (S.grading.tensor_mem hX hY) Z).hom.1 =
      (S.braiding h Y hY Z).hom.1 * (S.braiding g X hX ((S.action.F h).obj Z)).hom.1 := by
  obtain ⟨gr, act, br, _, _, _, _, _, _, hr, _⟩ := S
  dsimp only at hact
  subst hact
  simpa using congrArg Subtype.val (hr g h X Y hX hY Z)

/-- On the skeletal pointed category with a relabelling action, the compatibility of the
braiding with the action says that `c_{T_g(X), T_g(Y)}` and `c_{X,Y}` have the same scalar. -/
theorem braiding_val_action (S : BraidedGCrossed k G (PointedSkel k A))
    (Φ : G →* MulAut A) (hact : S.action = PointedSkel.action k Φ) (g h : G)
    (X : PointedSkel k A) (hX : S.grading.component h X) (Y : PointedSkel k A) :
    (S.braiding (g * h * g⁻¹) ((S.action.F g).obj X) (S.map_component g h X hX)
        ((S.action.F g).obj Y)).hom.1 = (S.braiding h X hX Y).hom.1 := by
  obtain ⟨gr, act, br, _, _, _, _, _, _, _, ha⟩ := S
  dsimp only at hact
  subst hact
  simpa using (congrArg Subtype.val (ha g h X hX Y)).symm

/-- On the skeletal pointed category with a relabelling action, the braiding of any
homogeneous object with the unit object has scalar `1`. -/
theorem braiding_val_unit_right (S : BraidedGCrossed k G (PointedSkel k A))
    (Φ : G →* MulAut A) (hact : S.action = PointedSkel.action k Φ) (g : G)
    (X : PointedSkel k A) (hX : S.grading.component g X) :
    (S.braiding g X hX (𝟙_ (PointedSkel k A))).hom.1 = 1 := by
  have h₁ := braiding_val_tensor_right S Φ hact g X hX (𝟙_ _) (𝟙_ _)
  have h₂ := congrArg Subtype.val
    (S.braiding_naturality_right g X hX (λ_ (𝟙_ (PointedSkel k A))).hom)
  have h₃ : (((S.action.F g).map (λ_ (𝟙_ (PointedSkel k A))).hom) ▷ X).1 = 1 := by
    rw [hact]; simp
  simp only [PointedSkel.comp_val, PointedSkel.whiskerLeft_val,
    PointedSkel.leftUnitor_hom_val, one_mul, h₃, mul_one] at h₂
  rw [← h₂] at h₁
  have h₀ := PointedSkel.iso_hom_val_ne_zero (S.braiding g X hX (𝟙_ (PointedSkel k A)))
  exact mul_right_cancel₀ h₀ (by rw [one_mul]; exact h₁.symm)

end Scalars

section Braided

variable (k : Type w) [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The crossed braiding of the structure made from a braided category is its braiding. -/
theorem ofBraided_braiding (γ : Grading G C)
    (hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X) (g : G) (X : C)
    (hX : γ.component g X) (Y : C) : (ofBraided k γ hγ).braiding g X hX Y = β_ X Y :=
  rfl

end Braided

section TrivialComponent

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The crossed braidings at two equal degrees agree, up to the identification of the
functors of the two degrees. -/
theorem braiding_congr (S : BraidedGCrossed k G C) {g g' : G} (h : g = g') (X : C)
    (hX : S.grading.component g X) (hX' : S.grading.component g' X) (Y : C) :
    (S.braiding g X hX Y).hom ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj Y) h) ▷ X =
      (S.braiding g' X hX' Y).hom := by
  subst h
  simp

/-- The braiding of an object `X` of degree `1` with any object: the crossed braiding
followed by the unit isomorphism of the action. -/
noncomputable def unitBraiding (S : BraidedGCrossed k G C) (X : C)
    (hX : S.grading.component 1 X) (Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  S.braiding 1 X hX Y ≪≫ whiskerRightIso (S.action.unitIso.app Y) X

/-- The braiding of an object of degree `1`, written out. -/
theorem unitBraiding_hom (S : BraidedGCrossed k G C) (X : C)
    (hX : S.grading.component 1 X) (Y : C) :
    (S.unitBraiding X hX Y).hom =
      (S.braiding 1 X hX Y).hom ≫ S.action.unitIso.hom.app Y ▷ X := rfl

/-- The braiding of the objects of degree `1` is natural in its first argument. -/
theorem unitBraiding_naturality_left (S : BraidedGCrossed k G C) {X X' : C}
    (hX : S.grading.component 1 X) (hX' : S.grading.component 1 X') (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (S.unitBraiding X' hX' Y).hom = (S.unitBraiding X hX Y).hom ≫ Y ◁ f := by
  rw [unitBraiding_hom, unitBraiding_hom, reassoc_of% S.braiding_naturality_left 1 hX hX' f Y,
    Category.assoc, whisker_exchange]
  rfl

/-- The braiding of an object of degree `1` is natural in its second argument. -/
theorem unitBraiding_naturality_right (S : BraidedGCrossed k G C) (X : C)
    (hX : S.grading.component 1 X) {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ f ≫ (S.unitBraiding X hX Y').hom = (S.unitBraiding X hX Y).hom ≫ f ▷ X := by
  have h := S.action.unitIso.hom.naturality f
  rw [Functor.id_map] at h
  rw [unitBraiding_hom, unitBraiding_hom, reassoc_of% S.braiding_naturality_right 1 X hX f,
    Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, h]

/-- The unit isomorphism of the action at a tensor product. -/
theorem unitIso_hom_app_tensor (S : BraidedGCrossed k G C) (Y Z : C) :
    S.action.unitIso.hom.app (Y ⊗ Z) =
      δ (S.action.F 1) Y Z ≫ (S.action.unitIso.hom.app Y ⊗ₘ S.action.unitIso.hom.app Z) := by
  have h := NatTrans.IsMonoidal.tensor (τ := S.action.unitIso.hom) Y Z
  rw [← cancel_epi (μ (S.action.F 1) Y Z), h, Functor.Monoidal.μ_δ_assoc]
  simp

/-- The first hexagon identity for the braiding of an object of degree `1`. -/
theorem unitBraiding_hexagon_forward (S : BraidedGCrossed k G C) (X : C)
    (hX : S.grading.component 1 X) (Y Z : C) :
    (α_ X Y Z).hom ≫ (S.unitBraiding X hX (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (S.unitBraiding X hX Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (S.unitBraiding X hX Z).hom := by
  have hf := S.hexagon_forward 1 X hX Y Z
  have e1 : (S.action.unitIso.hom.app Y ⊗ₘ S.action.unitIso.hom.app Z) ▷ X ≫ (α_ Y Z X).hom =
      (α_ ((S.action.F 1).obj Y) ((S.action.F 1).obj Z) X).hom ≫
        S.action.unitIso.hom.app Y ▷ ((S.action.F 1).obj Z ⊗ X) ≫
          Y ◁ S.action.unitIso.hom.app Z ▷ X := by
    simp [tensorHom_def]
  rw [unitBraiding_hom, unitBraiding_hom, unitBraiding_hom, unitIso_hom_app_tensor]
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [e1, reassoc_of% hf, whisker_exchange_assoc, ← associator_naturality_left_assoc]
  rfl

/-- The second hexagon identity for the braiding of objects of degree `1`. -/
theorem unitBraiding_hexagon_reverse (S : BraidedGCrossed k G C) (X Y : C)
    (hX : S.grading.component 1 X) (hY : S.grading.component 1 Y)
    (hXY : S.grading.component 1 (X ⊗ Y)) (Z : C) :
    (α_ X Y Z).inv ≫ (S.unitBraiding (X ⊗ Y) hXY Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (S.unitBraiding Y hY Z).hom ≫ (α_ X Z Y).inv ≫ (S.unitBraiding X hX Z).hom ▷ Y := by
  have hr := S.hexagon_reverse 1 1 X Y hX hY Z
  have hc := S.braiding_congr (one_mul 1) (X ⊗ Y) (S.grading.tensor_mem hX hY) hXY Z
  have hu := S.action.unitIso_hom_app_F 1 Z
  have hn := S.unitBraiding_naturality_right X hX (S.action.unitIso.hom.app Z)
  have key : eqToHom (congrArg (fun m => (S.action.F m).obj Z) (one_mul 1)) =
      (S.action.γ 1 1).inv.app Z ≫ S.action.unitIso.hom.app ((S.action.F 1).obj Z) := by
    rw [hu, Iso.inv_hom_id_app_assoc]
  rw [key] at hc
  dsimp only [Functor.id_obj, Functor.comp_obj] at hc hn hr ⊢
  rw [unitBraiding_hom S (X ⊗ Y), ← hc]
  simp only [comp_whiskerRight, Category.assoc]
  have a1 := associator_inv_naturality_left (S.action.unitIso.hom.app Z) X Y
  have a2 := associator_inv_naturality_left
    (S.action.unitIso.hom.app ((S.action.F 1).obj Z)) X Y
  dsimp only [Functor.id_obj] at a1 a2
  have a3 := associator_inv_naturality_middle X (S.action.unitIso.hom.app Z) Y
  dsimp only [Functor.id_obj] at a3
  have hn' : (S.braiding 1 X hX ((S.action.F 1).obj Z)).hom ▷ Y ≫
      S.action.unitIso.hom.app ((S.action.F 1).obj Z) ▷ X ▷ Y ≫
        S.action.unitIso.hom.app Z ▷ X ▷ Y =
      (X ◁ S.action.unitIso.hom.app Z) ▷ Y ≫ (S.unitBraiding X hX Z).hom ▷ Y := by
    rw [← comp_whiskerRight (X ◁ S.action.unitIso.hom.app Z) _ Y, hn, unitBraiding_hom,
      Category.assoc, comp_whiskerRight, comp_whiskerRight]
  rw [a1, reassoc_of% a2, reassoc_of% hr, hn', ← reassoc_of% a3, unitBraiding_hom S Y,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The component of degree `1` of a braided `G`-crossed category is a braided category: its
braiding is the crossed braiding followed by the unit isomorphism of the action. -/
theorem exists_braidedCategory_component_one (S : BraidedGCrossed k G C) :
    ∃ B : BraidedCategory (S.grading.component 1).FullSubcategory,
      ∀ X Y : (S.grading.component 1).FullSubcategory,
        (B.braiding X Y).hom.hom = (S.unitBraiding X.obj X.property Y.obj).hom := by
  refine ⟨{ braiding := fun X Y =>
              (S.grading.component 1).isoMk (S.unitBraiding X.obj X.property Y.obj)
            braiding_naturality_right := fun X {Y Z} f => ?_
            braiding_naturality_left := fun {X Y} f Z => ?_
            hexagon_forward := fun X Y Z => ?_
            hexagon_reverse := fun X Y Z => ?_ }, fun X Y => rfl⟩
  · exact ObjectProperty.hom_ext _ (S.unitBraiding_naturality_right X.obj X.property f.hom)
  · exact ObjectProperty.hom_ext _
      (S.unitBraiding_naturality_left X.property Y.property f.hom Z.obj)
  · exact ObjectProperty.hom_ext _ (S.unitBraiding_hexagon_forward X.obj X.property Y.obj Z.obj)
  · exact ObjectProperty.hom_ext _
      (S.unitBraiding_hexagon_reverse X.obj Y.obj X.property Y.property (X ⊗ Y).property Z.obj)

/-- The functors of the action preserve the component of degree `1`. -/
theorem component_one_map (S : BraidedGCrossed k G C) (g : G) {X : C}
    (hX : S.grading.component 1 X) : S.grading.component 1 ((S.action.F g).obj X) := by
  have h := S.map_component g 1 X hX
  rwa [mul_one, mul_inv_cancel] at h

/-- The group acts on the component of degree `1` by braided functors: the functor of `g`
carries the braiding of `X` and `Y` to the braiding of their images, the tensor structure of
the functor identifying the two sides. -/
theorem map_unitBraiding (S : BraidedGCrossed k G C) (g : G) (X : C)
    (hX : S.grading.component 1 X) (Y : C) :
    (S.action.F g).map (S.unitBraiding X hX Y).hom ≫ δ (S.action.F g) Y X =
      δ (S.action.F g) X Y ≫
        (S.unitBraiding ((S.action.F g).obj X) (S.component_one_map g hX)
          ((S.action.F g).obj Y)).hom := by
  have ha := S.braiding_action g 1 X hX Y
  have hδ := δ_natural_left (S.action.F g) (S.action.unitIso.hom.app Y) X
  have h1 := S.action.γ_app_one g Y
  have h2 := S.action.unitIso_hom_app_F g Y
  have hg : g * 1 * g⁻¹ = 1 := by rw [mul_one, mul_inv_cancel]
  have hc := S.braiding_congr hg ((S.action.F g).obj X) (S.map_component g 1 X hX)
    (S.component_one_map g hX) ((S.action.F g).obj Y)
  have h3 := S.action.γ_congr hg (rfl : g = g) Y
  dsimp only [Functor.id_obj, Functor.comp_obj] at ha hδ h1 h2 hc h3 ⊢
  have h1' : (S.action.F g).map (S.action.unitIso.hom.app Y) =
      (S.action.γ g 1).hom.app Y ≫
        eqToHom (congrArg (fun m => (S.action.F m).obj Y) (mul_one g)) := by
    rw [h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [unitBraiding_hom, unitBraiding_hom, Functor.map_comp, Category.assoc, ← hδ, h1',
    comp_whiskerRight, reassoc_of% ha, ← hc, h2, h3]
  simp

omit [Preadditive C] in
/-- The unit isomorphism of the trivial action is the identity. -/
theorem unitIso_trivial_hom_app (Y : C) :
    (GroupAction.trivial G C).unitIso.hom.app Y = 𝟙 Y := by
  have h := (GroupAction.trivial G C).map_unitIso_hom_app Y
  rw [NatTrans.comp_app, GroupAction.congrIso_hom_app] at h
  simpa [GroupAction.trivial] using h

/-- For the structure made from a braided category, the braiding of the component of degree
`1` is the braiding of the category. -/
theorem unitBraiding_ofBraided [BraidedCategory C] (γ : Grading G C)
    (hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X) (X : C)
    (hX : (ofBraided k γ hγ).grading.component 1 X) (Y : C) :
    ((ofBraided k γ hγ).unitBraiding X hX Y).hom = (β_ X Y).hom := by
  change (β_ X Y).hom ≫ (GroupAction.trivial G C).unitIso.hom.app Y ▷ X = (β_ X Y).hom
  rw [unitIso_trivial_hom_app]
  exact (congrArg (fun t => (β_ X Y).hom ≫ t) (id_whiskerRight Y X)).trans (Category.comp_id _)

end TrivialComponent

section FusionCase

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Each functor of the action of a braided `G`-crossed category is a tensor functor and an
equivalence of categories: the group acts by tensor autoequivalences. -/
theorem isTensorFunctor_action (S : BraidedGCrossed k G C) (g : G) :
    IsTensorFunctor k (S.action.F g) ∧ (S.action.F g).IsEquivalence := by
  have : (S.action.F g).Additive := ⟨fun {_ _ f f'} => S.map_add g f f'⟩
  have : (S.action.F g).Linear k := ⟨fun f a => S.map_smul g a f⟩
  exact ⟨IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- In a braided `G`-crossed fusion category every simple object is homogeneous, of a unique
degree. -/
theorem existsUnique_component_of_simple [IsFusion k C] (S : BraidedGCrossed k G C) (X : C)
    [Simple X] : ∃! g : G, S.grading.component g X := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨g, hg⟩ := S.grading.exists_component_of_simple X
  exact ⟨g, hg, fun h hh => S.grading.eq_of_mem_of_mem (Simple.not_isZero X) hh hg⟩

/-- In a braided `G`-crossed fusion category a simple object `X`, of degree `g`, has a crossed
braiding `X ⊗ Y ≅ T_g(Y) ⊗ X` with every object `Y`. -/
theorem exists_braiding_of_simple [IsFusion k C] (S : BraidedGCrossed k G C) (X : C)
    [Simple X] (Y : C) :
    ∃ g : G, S.grading.component g X ∧ Nonempty (X ⊗ Y ≅ (S.action.F g).obj Y ⊗ X) := by
  obtain ⟨g, hg, -⟩ := S.existsUnique_component_of_simple X
  exact ⟨g, hg, ⟨S.braiding g X hg Y⟩⟩

end FusionCase

section Fusion

/-- Over a field with `2 ≠ 0`, the representations of the group with two elements, graded by
parity, with the trivial action and their symmetric braiding. -/
def parity (k : Type) [Field k] (h2 : (2 : k) ≠ 0) : BraidedGCrossed k ℤˣ (FDRep k ℤˣ) :=
  ofBraided k
    { component := RepParity.parity k
      tensor_mem := RepParity.parity_tensor
      eq_zero_of_ne := RepParity.hom_eq_zero_of_parity_ne h2
      unit_mem := RepParity.parity_unit
      exists_decomposition := RepParity.exists_parity_decomposition h2
      biproduct_mem := fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY
      isClosedUnderIsomorphisms :=
        GradedFamily.isClosedUnderIsomorphisms _
          (fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY)
      isClosedUnderKernels :=
        GradedFamily.isClosedUnderKernels _
          (fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY)
          (RepParity.hom_eq_zero_of_parity_ne h2) (RepParity.exists_parity_decomposition h2)
      isClosedUnderCokernels :=
        GradedFamily.isClosedUnderCokernels _
          (fun _ _ _ b hb hY => RepParity.parity_of_bicone b hb hY)
          (RepParity.hom_eq_zero_of_parity_ne h2) (RepParity.exists_parity_decomposition h2)
      monoidalPreadditive := inferInstance }
    (fun g h X hX => by rwa [mul_comm g h, mul_inv_cancel_right])

/-- The rational representations of the group with two elements, graded by parity, as a
braided crossed category over that group. -/
def parityRat : BraidedGCrossed ℚ ℤˣ (FDRep ℚ ℤˣ) := parity ℚ two_ne_zero

/-- In the parity example a representation has degree `u` exactly when the non-trivial
element `-1` of the group acts on it as the scalar `u`. -/
theorem parity_component_iff (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (u : ℤˣ)
    (V : FDRep k ℤˣ) :
    (parity k h2).grading.component u V ↔ ∀ v : V, V.ρ (-1) v = (((u : ℤ) : k)) • v :=
  Iff.rfl

/-- The parity example lives on a fusion category, and its grading is faithful: both
components contain a non-zero object. -/
theorem parity_isFusion_isFaithful (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    IsFusion k (FDRep k ℤˣ) ∧ (parity k h2).grading.IsFaithful := by
  have : NeZero (Nat.card ℤˣ : k) := ⟨by
    have h : Nat.card ℤˣ = 2 := by simp
    rw [h]
    exact_mod_cast h2⟩
  exact ⟨fdRep_isFusion k ℤˣ, fun u => RepParity.exists_parity_not_isZero k u⟩

/-- The crossed braiding of the parity example is the symmetric braiding of representations. -/
theorem parity_braiding (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (u : ℤˣ) (X : FDRep k ℤˣ)
    (hX : (parity k h2).grading.component u X) (Y : FDRep k ℤˣ) :
    (parity k h2).braiding u X hX Y = β_ X Y :=
  rfl

end Fusion

section VecG

open groupCohomology VecG

/-- Graded vector spaces over a group `G` as a braided `G`-crossed category: the grading
by the degree, the action by conjugation of the degrees, and the exchange of the two factors
as crossed braiding. -/
def vecG (k : Type u) [Field k] (G : Type v) [Group G] :
    BraidedGCrossed k G (VecG k (1 : mulCocycles₃ G kˣ)) where
  grading := gradingOfHom (MonoidHom.id G)
  action := conjAction k G
  braiding := crossedIso
  map_add _ _ _ _ _ := rfl
  map_smul _ _ _ _ _ := rfl
  map_component g _ _ hX := deg_conjObj_eq g hX
  braiding_naturality_left := crossedIso_naturality_left
  braiding_naturality_right := crossedIso_naturality_right
  hexagon_forward := crossedIso_hexagon_forward
  hexagon_reverse := crossedIso_hexagon_reverse
  braiding_action := crossedIso_action

/-- For a finite group `G`, graded vector spaces form a fusion category, and the grading of
their braided `G`-crossed structure is faithful. -/
theorem vecG_isFusion_isFaithful (k : Type u) [Field k] (G : Type v) [Group G] [Finite G] :
    IsFusion k (VecG k (1 : mulCocycles₃ G kˣ)) ∧ (vecG k G).grading.IsFaithful :=
  ⟨inferInstance, (gradingOfHom_isFaithful_iff (MonoidHom.id G)).2 Function.surjective_id⟩

/-- An object of graded vector spaces has degree `g` for the braided `G`-crossed structure
when all its basis vectors have degree `g`. -/
theorem vecG_component_iff (k : Type u) [Field k] (G : Type v) [Group G] (g : G)
    (X : VecG k (1 : mulCocycles₃ G kˣ)) :
    (vecG k G).grading.component g X ↔ ∀ i, X.deg i = g :=
  Iff.rfl

/-- The action of `g` sends the one-dimensional object of degree `h` to the one of degree
`g * h * g⁻¹`. -/
theorem vecG_action_obj_single (k : Type u) [Field k] (G : Type v) [Group G] (g h : G) :
    ((vecG k G).action.F g).obj (single k (1 : mulCocycles₃ G kˣ) h) =
      single k (1 : mulCocycles₃ G kˣ) (g * h * g⁻¹) :=
  rfl

/-- The crossed braiding of the one-dimensional objects of degrees `g` and `h` is the scalar
`1`. -/
theorem vecG_mat_braiding_single (k : Type u) [Field k] (G : Type v) [Group G] (g h : G) :
    mat ((vecG k G).braiding g (single k (1 : mulCocycles₃ G kˣ) g) (fun _ => rfl)
      (single k (1 : mulCocycles₃ G kˣ) h)).hom (PUnit.unit, PUnit.unit)
        (PUnit.unit, PUnit.unit) = 1 := by
  change mat (crossedIso g (single k (1 : mulCocycles₃ G kˣ) g) (fun _ => rfl)
    (single k (1 : mulCocycles₃ G kˣ) h)).hom (PUnit.unit, PUnit.unit)
      (PUnit.unit, PUnit.unit) = 1
  rw [crossedIso_hom, mat_mono_apply]
  exact if_pos rfl

/-- With the trivial action in place of conjugation there is no braided `G`-crossed structure
on the vector spaces graded by a non-commutative group `G`, for the grading by the degree. -/
theorem vecG_not_exists_action_trivial (k : Type u) [Field k] (G : Type v) [Group G]
    (a b : G) (hab : a * b ≠ b * a) :
    ¬ ∃ S : BraidedGCrossed k G (VecG k (1 : mulCocycles₃ G kˣ)),
      S.grading = gradingOfHom (MonoidHom.id G) ∧
        S.action = GroupAction.trivial G (VecG k (1 : mulCocycles₃ G kˣ)) := by
  rintro ⟨S, hgr, hact⟩
  have hX : S.grading.component a (single k (1 : mulCocycles₃ G kˣ) a) := by
    rw [hgr]
    exact fun _ => rfl
  have e := S.braiding a (single k (1 : mulCocycles₃ G kˣ) a) hX
    (single k (1 : mulCocycles₃ G kˣ) b)
  rw [hact] at e
  obtain ⟨i, hi⟩ := exists_deg_eq_of_iso e (PUnit.unit, PUnit.unit)
  exact hab hi

end VecG

section Equivalent

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u''} [Category.{v''} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- Every braided `G`-crossed category is equivalent to itself. -/
theorem IsEquivalent.refl (S : BraidedGCrossed k G C) : S.IsEquivalent S := by
  refine ⟨𝟭 C, inferInstance, fun _ _ h => h,
    fun g => Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm,
    IsTensorFunctor.id k C, inferInstance, ?_, ?_, ?_⟩
  · intro g
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  · intro g h X
    simp
  · intro g X hX Y
    simp

/-- Equivalence of braided `G`-crossed categories is transitive. -/
theorem IsEquivalent.trans {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
    {S'' : BraidedGCrossed k G E} (h : S.IsEquivalent S') (h' : S'.IsEquivalent S'') :
    S.IsEquivalent S'' := by
  obtain ⟨F, hFm, hF, η, hT, hE, hη, hγ, hc⟩ := h
  obtain ⟨F', hFm', hF', η', hT', hE', hη', hγ', hc'⟩ := h'
  have := hT.additive
  have := hT'.additive
  have := hT.linear
  have := hT'.linear
  refine ⟨F ⋙ F', inferInstance, fun g X hX => hF' g _ (hF g X hX),
    fun g => (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (η g) F' ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (η' g) ≪≫
      (Functor.associator _ _ _).symm,
    IsTensorFunctor.of_isEquivalence (F ⋙ F'), inferInstance, fun g => ?_, fun g h X => ?_,
    fun g X hX Y => ?_⟩
  · have := hη g
    have := hη' g
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance
  · have h₁ := hγ g h X
    have h₂ := hγ' g h (F.obj X)
    have h₃ := (η' g).hom.naturality ((η h).hom.app X)
    dsimp at h₃ ⊢
    simp only [Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
    rw [← reassoc_of% h₃, h₂, ← F'.map_comp_assoc, ← F'.map_comp_assoc, Category.assoc, h₁]
    simp
  · have h₁ := hc g X hX Y
    have h₂ := hc' g (F.obj X) (hF g X hX) (F.obj Y)
    dsimp
    simp only [Category.id_comp, Category.comp_id, Category.assoc, comp_whiskerRight]
    rw [δ_natural_left_assoc, ← F'.map_comp_assoc, ← F'.map_comp_assoc, Category.assoc, h₁,
      F'.map_comp, Category.assoc, h₂]

end Equivalent

section Symm

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A faithful additive functor that preserves degrees reflects them: if `F X` has degree `g`
then so has `X`. -/
theorem component_of_component_obj {γ : Grading G C} {γ' : Grading G D} (F : C ⥤ D)
    [F.Additive] [F.Faithful]
    (hF : ∀ (g : G) (X : C), γ.component g X → γ'.component g (F.obj X)) {g : G} {X : C}
    (hX : γ'.component g (F.obj X)) : γ.component g X := by
  obtain ⟨n, gs, Xs, b, hXs, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine γ.of_iso e.symm (γ.biproduct_mem g b hb fun i => ?_)
  by_cases hi : gs i = g
  · exact hi ▸ hXs i
  · have h1 : γ'.component g (F.obj (Xs i)) :=
      γ'.of_retract (F.map (b.ι i ≫ e.inv)) (F.map (e.hom ≫ b.π i))
        (by rw [← F.map_comp]; simp) hX
    have h2 : Limits.IsZero (F.obj (Xs i)) := γ'.isZero_of_mem_of_mem hi (hF _ _ (hXs i)) h1
    refine γ.of_isZero g ?_
    rw [Limits.IsZero.iff_id_eq_zero]
    apply F.map_injective
    rw [F.map_id, F.map_zero]
    exact (Limits.IsZero.iff_id_eq_zero _).1 h2

/-- Equivalence of braided `G`-crossed categories is symmetric. -/
theorem IsEquivalent.symm {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}
    (h : S.IsEquivalent S') : S'.IsEquivalent S := by
  obtain ⟨F, hFm, hF, η, hT, hE, hη, hγ, hc⟩ := h
  obtain ⟨e, rfl⟩ : ∃ e : C ≌ D, e.functor = F := ⟨F.asEquivalence, rfl⟩
  have := hT.additive
  have := hT.linear
  let _ := e.inverseMonoidal
  have := isMonoidal_inverseMonoidal e
  let θ : ∀ g : G, S'.action.F g ⋙ e.inverse ≅ e.inverse ⋙ S.action.F g := fun g =>
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight e.counitIso.symm (S'.action.F g ⋙ e.inverse) ≪≫
      Functor.associator e.inverse e.functor (S'.action.F g ⋙ e.inverse) ≪≫
      Functor.isoWhiskerLeft e.inverse
        ((Functor.associator e.functor (S'.action.F g) e.inverse).symm ≪≫
          Functor.isoWhiskerRight (η g).symm e.inverse ≪≫
          Functor.associator (S.action.F g) e.functor e.inverse) ≪≫
      (Functor.associator e.inverse (S.action.F g) (e.functor ⋙ e.inverse)).symm ≪≫
      Functor.isoWhiskerLeft (e.inverse ⋙ S.action.F g) e.unitIso.symm ≪≫
      Functor.rightUnitor _
  have hθ : ∀ (g : G) (Y : D), (θ g).hom.app Y =
      e.inverse.map ((S'.action.F g).map (e.counitInv.app Y)) ≫
        e.inverse.map ((η g).inv.app (e.inverse.obj Y)) ≫
          e.unitInv.app ((S.action.F g).obj (e.inverse.obj Y)) := by
    intro g Y
    simp [θ]
  have key : ∀ (g : G) (Y : D), e.functor.map ((θ g).hom.app Y) ≫
      (η g).hom.app (e.inverse.obj Y) ≫ (S'.action.F g).map (e.counit.app Y) =
        e.counit.app ((S'.action.F g).obj Y) := by
    intro g Y
    have n₁ := e.counit.naturality ((η g).inv.app (e.inverse.obj Y))
    have n₂ := e.counit.naturality ((S'.action.F g).map (e.counitInv.app Y))
    dsimp at n₁ n₂
    rw [hθ]
    simp only [Functor.map_comp, Category.assoc]
    rw [← e.counit_app_functor, reassoc_of% n₁, reassoc_of% n₂]
    simp [← Functor.map_comp]
  have hdeg : ∀ (g : G) (Y : D), S'.grading.component g Y →
      S.grading.component g (e.inverse.obj Y) := fun g Y hY =>
    component_of_component_obj e.functor hF
      (S'.grading.of_iso (e.counitIso.app Y).symm hY)
  refine ⟨e.inverse, inferInstance, hdeg, θ, IsTensorFunctor.of_isEquivalence e.inverse,
    inferInstance, fun g => ?_, fun g h Y => ?_, fun g Y hY Z => ?_⟩
  · have := hη g
    dsimp only [θ, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance
  · apply e.functor.map_injective
    rw [← cancel_mono ((η (g * h)).hom.app (e.inverse.obj Y) ≫
      (S'.action.F (g * h)).map (e.counit.app Y))]
    simp only [Functor.map_comp, Category.assoc]
    have h₀ := e.counit.naturality ((S'.action.γ g h).hom.app Y)
    dsimp at h₀
    rw [key (g * h) Y, h₀]
    have h₁ := hγ g h (e.inverse.obj Y)
    have h₂ := (η g).hom.naturality ((θ h).hom.app Y)
    have h₃ := (S'.action.γ g h).hom.naturality (e.counit.app Y)
    dsimp at h₂ h₃
    rw [← reassoc_of% h₁, reassoc_of% h₂, ← h₃]
    rw [← (S'.action.F g).map_comp_assoc, ← (S'.action.F g).map_comp_assoc, Category.assoc,
      key h Y, reassoc_of% (key g ((S'.action.F h).obj Y))]
  · have cm : ∀ A B : D, e.functor.map (δ e.inverse A B) ≫
        δ e.functor (e.inverse.obj A) (e.inverse.obj B) ≫
          (e.counit.app A ⊗ₘ e.counit.app B) = e.counit.app (A ⊗ B) := by
      intro A B
      rw [← e.functor_map_μ_inverse_comp_counit_app_tensor, ← Functor.map_comp_assoc,
        Functor.Monoidal.δ_μ, e.functor.map_id, Category.id_comp]
    let W : e.functor.obj ((S.action.F g).obj (e.inverse.obj Z) ⊗ e.inverse.obj Y) ⟶
        (S'.action.F g).obj Z ⊗ Y :=
      δ e.functor _ _ ≫ (η g).hom.app (e.inverse.obj Z) ▷ e.functor.obj (e.inverse.obj Y) ≫
        (S'.action.F g).map (e.counit.app Z) ▷ e.functor.obj (e.inverse.obj Y) ≫
        (S'.action.F g).obj Z ◁ e.counit.app Y
    have hW : IsIso W := by
      dsimp only [W]
      infer_instance
    have hL : e.functor.map (e.inverse.map (S'.braiding g Y hY Z).hom ≫
        δ e.inverse ((S'.action.F g).obj Z) Y ≫ (θ g).hom.app Z ▷ e.inverse.obj Y) ≫ W =
          e.counit.app (Y ⊗ Z) ≫ (S'.braiding g Y hY Z).hom := by
      have n := e.counit.naturality (S'.braiding g Y hY Z).hom
      have n' := δ_natural_left (F := e.functor) ((θ g).hom.app Z) (e.inverse.obj Y)
      have t := tensorHom_def (e.counit.app ((S'.action.F g).obj Z)) (e.counit.app Y)
      have c := cm ((S'.action.F g).obj Z) Y
      dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at n n' t c
      dsimp only [W]
      simp only [Functor.map_comp, Category.assoc]
      rw [← reassoc_of% n', ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        Category.assoc, key g Z, ← t, c, n]
    have hR : e.functor.map (δ e.inverse Y Z ≫
        (S.braiding g (e.inverse.obj Y) (hdeg g Y hY) (e.inverse.obj Z)).hom) ≫ W =
          e.counit.app (Y ⊗ Z) ≫ (S'.braiding g Y hY Z).hom := by
      have h₁ := hc g (e.inverse.obj Y) (hdeg g Y hY) (e.inverse.obj Z)
      have h₂ := S'.braiding_naturality_right g (e.functor.obj (e.inverse.obj Y))
        (hF g _ (hdeg g Y hY)) (e.counit.app Z)
      have h₃ := S'.braiding_naturality_left g (hF g _ (hdeg g Y hY)) hY (e.counit.app Y) Z
      have t := tensorHom_def' (e.counit.app Y) (e.counit.app Z)
      have c := cm Y Z
      dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map]
        at h₂ h₃ t c
      dsimp only [W]
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% h₁, ← reassoc_of% h₂, ← h₃, ← reassoc_of% t, reassoc_of% c]
    exact e.functor.map_injective ((cancel_mono W).1 (hL.trans hR.symm))

end Symm

section Concentrated

variable (k : Type w) [Field k] (G : Type w') [Group G]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]
  (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [BraidedCategory D]

/-- A braided category with additive tensor product as a braided `G`-crossed category
concentrated in degree `1`: every object has degree `1`, only the zero objects have another
degree, and the action is trivial. -/
def concentrated : BraidedGCrossed k G C :=
  ofBraided k
    { component := GradedFamily.trivialFamily G C
      tensor_mem := GradedFamily.trivialFamily_tensor_mem
      eq_zero_of_ne := GradedFamily.trivialFamily_eq_zero_of_ne
      unit_mem := GradedFamily.trivialFamily_unit_mem
      exists_decomposition := GradedFamily.trivialFamily_exists_decomposition
      biproduct_mem := GradedFamily.trivialFamily_biproduct_mem
      isClosedUnderIsomorphisms :=
        GradedFamily.isClosedUnderIsomorphisms _ GradedFamily.trivialFamily_biproduct_mem
      isClosedUnderKernels :=
        GradedFamily.isClosedUnderKernels _ GradedFamily.trivialFamily_biproduct_mem
          GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
      isClosedUnderCokernels :=
        GradedFamily.isClosedUnderCokernels _ GradedFamily.trivialFamily_biproduct_mem
          GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
      monoidalPreadditive := inferInstance }
    (fun g h X hX => hX.imp (fun h1 => by rw [h1, mul_one, mul_inv_cancel]) id)

/-- Two braided categories are equivalent as braided `G`-crossed categories concentrated in
degree `1` exactly when they are braided equivalent. -/
theorem isEquivalent_concentrated_iff :
    (concentrated k G C).IsEquivalent (concentrated k G D) ↔ IsBraidedEquivalent k C D := by
  constructor
  · rintro ⟨F, hFm, hF, η, hT, hE, hη, hγ, hc⟩
    let e : ∀ Y : C, F.obj Y ⟶ F.obj Y := fun Y => (η 1).hom.app Y
    have he : ∀ Y : C, e Y = 𝟙 (F.obj Y) := by
      intro Y
      have h₁ : ∀ g : G, g = 1 → (η g).hom.app Y = e Y := by
        rintro g rfl
        rfl
      have h₂ : e Y ≫ e Y ≫ 𝟙 (F.obj Y) = F.map (𝟙 Y) ≫ e Y :=
        (hγ 1 1 Y).trans (congrArg (fun f => F.map (𝟙 Y) ≫ f) (h₁ (1 * 1) (mul_one 1)))
      have h₃ : IsIso (e Y) := inferInstanceAs (IsIso ((η 1).hom.app Y))
      rw [F.map_id, Category.id_comp, Category.comp_id] at h₂
      exact (cancel_epi (e Y)).1 (h₂.trans (Category.comp_id _).symm)
    refine ⟨F, { toMonoidal := hFm, braided := fun X Y => ?_ }, hT, hE⟩
    have h : F.map (β_ X Y).hom ≫ δ F Y X ≫ e Y ▷ F.obj X =
        δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom := hc 1 X (Or.inl rfl) Y
    rw [he Y, id_whiskerRight, Category.comp_id] at h
    rw [← cancel_mono (δ F Y X), Category.assoc, h]
    simp
  · rintro ⟨F, hB, hT, hE⟩
    have := hT.additive
    refine ⟨F, inferInstance, fun g X hX => hX.imp id (fun h0 => F.map_isZero h0),
      fun g => F.leftUnitor ≪≫ F.rightUnitor.symm, hT, hE, fun g => ?_, fun g h X => ?_,
      fun g X hX Y => ?_⟩
    · have h : NatTrans.IsMonoidal (F.leftUnitor ≪≫ F.rightUnitor.symm).hom := by
        dsimp only [Iso.trans_hom, Iso.symm_hom]
        infer_instance
      exact h
    · change (𝟙 (F.obj X) ≫ 𝟙 (F.obj X)) ≫ (𝟙 (F.obj X) ≫ 𝟙 (F.obj X)) ≫ 𝟙 (F.obj X) =
        F.map (𝟙 X) ≫ 𝟙 (F.obj X) ≫ 𝟙 (F.obj X)
      simp
    · change F.map (β_ X Y).hom ≫ δ F Y X ≫ (𝟙 (F.obj Y) ≫ 𝟙 (F.obj Y)) ▷ F.obj X =
        δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom
      simp

end Concentrated

section Bicharacter

/-- The braided category of `ℤ`-graded lines with braiding `c_{a,b} = ε ^ (a * b)`, as a
braided `G`-crossed category concentrated in degree `1` with trivial action. -/
def bichar (k : Type w) [Field k] (G : Type w') [Group G] (ε : kˣ) :
    BraidedGCrossed k G (PointedSkel k (Multiplicative ℤ)) :=
  pointed (1 : Multiplicative ℤ →* G) (1 : G →* MulAut (Multiplicative ℤ))
    (fun a b => ε ^ (a.toAdd * b.toAdd))
    (fun g a => by simp) (fun a b => by simp [mul_comm])
    (fun a b b' => by simp [mul_add, zpow_add]) (fun a a' b => by simp [add_mul, zpow_add])
    (fun _ _ _ => rfl)

/-- The braidings `(-1) ^ (a * b)` and `1` on `ℤ`-graded lines are not equivalent, as braided
`G`-crossed categories concentrated in degree `1` with trivial action, when `2 ≠ 0`. -/
theorem not_isEquivalent_bichar_neg_one (k : Type w) [Field k] (G : Type w') [Group G]
    (h2 : (2 : k) ≠ 0) : ¬ (bichar k G (-1)).IsEquivalent (bichar k G 1) := by
  rintro ⟨F, hFm, hF, η, hT, -, -, hγ, hc⟩
  have := hT.additive
  have := hT.linear
  let X : PointedSkel k (Multiplicative ℤ) := ⟨Multiplicative.ofAdd 1⟩
  have hX : (bichar k G (-1)).grading.component 1 X := rfl
  -- the scalar of `η 1` at `X` is `1`
  have he : ((η 1).hom.app X).1 = 1 := by
    have h := congrArg Subtype.val (hγ 1 1 X)
    have h₁ : (F.map (((bichar k G (-1)).action.γ 1 1).hom.app X)).1 = 1 :=
      PointedSkel.map_val_of_eq F rfl _
    have h₂ : ∀ g : G, g = 1 → ((η g).hom.app X).1 = ((η 1).hom.app X).1 := by
      rintro g rfl
      rfl
    have h₃ : (((bichar k G 1).action.γ 1 1).hom.app (F.obj X)).1 = 1 := rfl
    have h₄ : (((bichar k G 1).action.F 1).map ((η 1).hom.app X)).1 = ((η 1).hom.app X).1 := rfl
    have h₅ : ((η 1).hom.app (((bichar k G (-1)).action.F 1).obj X)).1 = ((η 1).hom.app X).1 :=
      rfl
    simp only [PointedSkel.comp_val, h₁, h₂ (1 * 1) (mul_one 1), h₃, h₄, h₅, mul_one,
      one_mul] at h
    have h₀ := PointedSkel.iso_hom_val_ne_zero ((η 1).app X)
    exact mul_right_cancel₀ h₀ (by rw [one_mul]; exact h)
  have h := congrArg Subtype.val (hc 1 X hX X)
  have h₁ : (F.map ((bichar k G (-1)).braiding 1 X hX X).hom).1 = -1 :=
    (PointedSkel.map_val_of_eq F rfl ((bichar k G (-1)).braiding 1 X hX X).hom).trans (by
      change (((-1 : kˣ) ^ ((1 : ℤ) * 1) : kˣ) : k) = -1
      simp)
  have h₂ : (δ F (((bichar k G (-1)).action.F 1).obj X) X).1 = (δ F X X).1 := rfl
  have h₃ : (((η 1).hom.app X) ▷ F.obj X).1 = 1 := he
  have h₄ : ((bichar k G 1).braiding 1 (F.obj X) (hF 1 X hX) (F.obj X)).hom.1 = 1 := by
    change (((1 : kˣ) ^ ((F.obj X).as.toAdd * (F.obj X).as.toAdd) : kˣ) : k) = 1
    simp
  have h₅ : (δ F X X).1 ≠ 0 := fun h0 => by
    have h1 := congrArg Subtype.val (Functor.Monoidal.δ_μ F X X)
    rw [PointedSkel.comp_val, h0, zero_mul] at h1
    exact zero_ne_one h1
  simp only [PointedSkel.comp_val, h₁, h₂, h₃, h₄, mul_one] at h
  have h₆ : (2 : k) * (δ F X X).1 = 0 := by
    rw [two_mul]
    calc (δ F X X).1 + (δ F X X).1 = -1 * (δ F X X).1 + (δ F X X).1 := by rw [h]
      _ = 0 := by rw [neg_one_mul, neg_add_cancel]
  exact h₅ ((mul_eq_zero.mp h₆).resolve_left h2)

end Bicharacter

section Doubled

/-- The lines graded by `ℤ`, with the line of label `a` in degree `2 a`, the trivial action and
the braiding `c_{a,b} = ε ^ (a * b)`, as a braided crossed category over `ℤ`. -/
def doubled (k : Type w) [Field k] (ε : kˣ) :
    BraidedGCrossed k (Multiplicative ℤ) (PointedSkel k (Multiplicative ℤ)) :=
  pointed (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ)
    (1 : Multiplicative ℤ →* MulAut (Multiplicative ℤ))
    (fun a b => ε ^ (a.toAdd * b.toAdd))
    (fun g a => by simp) (fun a b => by simp [mul_comm])
    (fun a b b' => by simp [mul_add, zpow_add]) (fun a a' b => by simp [add_mul, zpow_add])
    (fun _ _ _ => rfl)

/-- If the braidings `(-1) ^ (a * b)` and `1` on the lines with doubled degrees are equivalent,
then `-1` is a square in the field: the isomorphisms `η_g` of an equivalence are
multiplicative in `g`, and `η_2` is `-1` on the line of label `1`. -/
theorem exists_mul_self_eq_neg_one_of_isEquivalent_doubled (k : Type w) [Field k]
    (h : (doubled k (-1)).IsEquivalent (doubled k 1)) : ∃ x : k, x * x = -1 := by
  obtain ⟨F, hFm, hF, η, hT, -, -, hγ, hc⟩ := h
  have := hT.additive
  have := hT.linear
  let X : PointedSkel k (Multiplicative ℤ) := ⟨Multiplicative.ofAdd 1⟩
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hX : (doubled k (-1)).grading.component (g * g) X := rfl
  refine ⟨((η g).hom.app X).1, ?_⟩
  -- multiplicativity of `η` in the group element
  have h₁ := congrArg Subtype.val (hγ g g X)
  have e₁ : (F.map (((doubled k (-1)).action.γ g g).hom.app X)).1 = 1 :=
    PointedSkel.map_val_of_eq F rfl _
  have e₂ : (((doubled k 1).action.γ g g).hom.app (F.obj X)).1 = 1 := rfl
  have e₃ : (((doubled k 1).action.F g).map ((η g).hom.app X)).1 = ((η g).hom.app X).1 := rfl
  have e₄ : ((η g).hom.app (((doubled k (-1)).action.F g).obj X)).1 = ((η g).hom.app X).1 := rfl
  simp only [PointedSkel.comp_val, e₁, e₂, e₃, e₄, mul_one, one_mul] at h₁
  -- the braiding of the line of label `1` with itself
  have h₂ := congrArg Subtype.val (hc (g * g) X hX X)
  have f₁ : (F.map ((doubled k (-1)).braiding (g * g) X hX X).hom).1 = -1 :=
    (PointedSkel.map_val_of_eq F rfl ((doubled k (-1)).braiding (g * g) X hX X).hom).trans (by
      change (((-1 : kˣ) ^ ((1 : ℤ) * 1) : kˣ) : k) = -1
      simp)
  have f₂ : (δ F (((doubled k (-1)).action.F (g * g)).obj X) X).1 = (δ F X X).1 := rfl
  have f₃ : (((η (g * g)).hom.app X) ▷ F.obj X).1 = ((η (g * g)).hom.app X).1 := rfl
  have f₄ : ((doubled k 1).braiding (g * g) (F.obj X) (hF (g * g) X hX) (F.obj X)).hom.1 = 1 := by
    change (((1 : kˣ) ^ ((F.obj X).as.toAdd * (F.obj X).as.toAdd) : kˣ) : k) = 1
    simp
  have f₅ : (δ F X X).1 ≠ 0 := fun h0 => by
    have h1 := congrArg Subtype.val (Functor.Monoidal.δ_μ F X X)
    rw [PointedSkel.comp_val, h0, zero_mul] at h1
    exact zero_ne_one h1
  simp only [PointedSkel.comp_val, f₁, f₂, f₃, f₄, mul_one] at h₂
  rw [h₁]
  have h₃ : (δ F X X).1 * (((η (g * g)).hom.app X).1 + 1) = 0 := by
    calc (δ F X X).1 * (((η (g * g)).hom.app X).1 + 1)
        = (δ F X X).1 * ((η (g * g)).hom.app X).1 + (δ F X X).1 := by rw [mul_add, mul_one]
      _ = (δ F X X).1 * ((η (g * g)).hom.app X).1 +
          -1 * ((δ F X X).1 * ((η (g * g)).hom.app X).1) := by rw [h₂]
      _ = 0 := by rw [neg_one_mul, add_neg_cancel]
  have h₄ := (mul_eq_zero.mp h₃).resolve_left f₅
  exact eq_neg_of_add_eq_zero_left h₄

/-- If `-1` is a square in the field, the braidings `(-1) ^ (a * b)` and `1` on the lines with
doubled degrees give equivalent braided crossed categories: the identity functor, with
`η_g = x ^ (g * b)` on the line of label `b`, where `x * x = -1`. -/
theorem isEquivalent_doubled_of_mul_self_eq_neg_one (k : Type w) [Field k] (x : k)
    (hx : x * x = -1) : (doubled k (-1)).IsEquivalent (doubled k 1) := by
  have hx0 : x ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  let u : kˣ := Units.mk0 x hx0
  have hu : u * u = -1 := Units.ext hx
  let η : ∀ g : Multiplicative ℤ, (doubled k (-1)).action.F g ⋙ 𝟭 _ ≅
      𝟭 _ ⋙ (doubled k 1).action.F g := fun g =>
    PointedSkel.natIsoOfScalars (fun X => rfl) (fun X => u ^ (g.toAdd * X.as.toAdd))
      (fun {X Y} f => by
        by_cases h : X.as = Y.as
        · rw [h]
          exact mul_comm _ _
        · have h0 : f.1 = 0 := PointedSkel.val_eq_zero f h
          change f.1 * _ = _ * f.1
          rw [h0, zero_mul, mul_zero])
  refine ⟨𝟭 _, inferInstance, fun _ _ h => h, η, IsTensorFunctor.id k _, inferInstance,
    fun g => ?_, fun g h X => ?_, fun g X hX Y => ?_⟩
  · refine { unit := PointedSkel.hom_ext ?_, tensor := fun X Y => PointedSkel.hom_ext ?_ }
    · have h : (1 : kˣ) * u ^ (g.toAdd * (0 : ℤ)) = 1 := by simp
      simp only [Functor.comp_obj, Functor.id_obj, comp_ε, id_ε, Functor.id_map,
        Category.id_comp, PointedSkel.comp_val, CategoryTheory.Functor.map_id, Category.comp_id, η]
      exact congrArg Units.val h
    · have h : (1 : kˣ) * u ^ (g.toAdd * (X.as.toAdd + Y.as.toAdd)) =
          u ^ (g.toAdd * X.as.toAdd) * u ^ (g.toAdd * Y.as.toAdd) * 1 := by
        rw [one_mul, mul_one, mul_add, zpow_add]
      simp only [Functor.comp_obj, Functor.id_obj, comp_μ, id_μ, Functor.id_map,
        Category.id_comp, PointedSkel.comp_val, CategoryTheory.Functor.map_id, Category.comp_id,
        PointedSkel.tensorHom_val, η]
      exact congrArg Units.val h
  · have h : u ^ (g.toAdd * X.as.toAdd) * (u ^ (h.toAdd * X.as.toAdd) * 1) =
        1 * u ^ ((g.toAdd + h.toAdd) * X.as.toAdd) := by
      rw [one_mul, mul_one, add_mul, zpow_add]
    exact PointedSkel.hom_ext (congrArg Units.val h)
  · have hX' : (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ) X.as = g := hX
    obtain rfl : X.as ^ 2 = g := hX'
    have h : (-1 : kˣ) ^ (X.as.toAdd * Y.as.toAdd) *
        (1 * u ^ ((2 : ℕ) • X.as.toAdd * Y.as.toAdd)) =
          1 * (1 : kˣ) ^ (X.as.toAdd * Y.as.toAdd) := by
      have h2 : u ^ ((2 : ℤ) * (X.as.toAdd * Y.as.toAdd)) =
          (-1 : kˣ) ^ (X.as.toAdd * Y.as.toAdd) := by
        rw [zpow_mul, zpow_ofNat, pow_two, hu]
      rw [one_mul, one_mul, one_zpow, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc, h2, ← mul_zpow,
        neg_mul_neg, one_mul, one_zpow]
    exact PointedSkel.hom_ext (congrArg Units.val h)

/-- Over the rational numbers, where `-1` is not a square, the braidings `(-1) ^ (a * b)` and
`1` on the lines with doubled degrees are not equivalent. -/
theorem not_isEquivalent_doubled_rat : ¬ (doubled ℚ (-1)).IsEquivalent (doubled ℚ 1) := fun h => by
  obtain ⟨x, hx⟩ := exists_mul_self_eq_neg_one_of_isEquivalent_doubled ℚ h
  have h0 := mul_self_nonneg x
  rw [hx] at h0
  exact not_le.mpr neg_one_lt_zero h0

/-- The lines with doubled degrees and the lines concentrated in degree `1`, with the same
trivial action and the same braiding of scalar `1`, are not equivalent: an equivalence keeps
the degrees, the line of label `1` has degree `2` in the first structure, and no line has
degree `2` in the second. -/
theorem not_isEquivalent_doubled_bichar (k : Type w) [Field k] :
    ¬ (doubled k 1).IsEquivalent (bichar k (Multiplicative ℤ) 1) := by
  rintro ⟨F, -, hF, -⟩
  have h : (1 : Multiplicative ℤ) = Multiplicative.ofAdd 2 :=
    hF (Multiplicative.ofAdd 2) ⟨Multiplicative.ofAdd 1⟩ rfl
  exact absurd h (by decide)

end Doubled

section Twisted

variable {k : Type w} [Field k] {A : Type u} [CommMonoid A] {G : Type w'} [Group G]

/-- The skeletal pointed category of a commutative monoid `A`, with every object in degree `1`
and the braiding of scalar `1`, on which `G` acts by identity functors: the tensor structure
of `T_g` has scalar `m g a b` on the objects of labels `a` and `b`, for symmetric
bimultiplicative maps `m g` on `A` that are multiplicative in `g`. -/
def twisted (m : G → A → A → kˣ)
    (hm₁ : ∀ g a b b', m g a (b * b') = m g a b * m g a b')
    (hm₂ : ∀ g a a' b, m g (a * a') b = m g a b * m g a' b)
    (hm₃ : ∀ g h a b, m (g * h) a b = m g a b * m h a b)
    (hm₄ : ∀ g a b, m g a b = m g b a) : BraidedGCrossed k G (PointedSkel k A) where
  grading := PointedSkel.grading k (1 : A →* G)
  action := PointedSkel.twistAction k m hm₁ hm₂ hm₃
  braiding := PointedSkel.twistBraidIso m hm₁ hm₂ hm₃
  map_add := PointedSkel.twistAction_map_add m hm₁ hm₂ hm₃
  map_smul := PointedSkel.twistAction_map_smul m hm₁ hm₂ hm₃
  map_component := PointedSkel.twistAction_map_component m hm₁ hm₂ hm₃
  braiding_naturality_left := PointedSkel.twistBraidIso_naturality_left m hm₁ hm₂ hm₃
  braiding_naturality_right := PointedSkel.twistBraidIso_naturality_right m hm₁ hm₂ hm₃
  hexagon_forward := PointedSkel.twistBraidIso_hexagon_forward m hm₁ hm₂ hm₃
  hexagon_reverse := PointedSkel.twistBraidIso_hexagon_reverse m hm₁ hm₂ hm₃
  braiding_action g h X hX Y :=
    PointedSkel.twistBraidIso_action m hm₁ hm₂ hm₃ hm₄ g h X hX _ Y

variable (k A G) in
/-- The skeletal pointed category of a commutative monoid, with every object in degree `1` and
the braiding of scalar `1`, on which `G` acts by identity functors with trivial tensor
structures. -/
def untwisted : BraidedGCrossed k G (PointedSkel k A) :=
  twisted (fun _ _ _ => 1) (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ _ _ => (mul_one 1).symm)
    (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ _ => rfl)

/-- In the twisted example the functor of `g` is the identity on morphisms and its tensor
structure has the scalar `m g a b` on the objects of labels `a` and `b`. -/
theorem twisted_μ_val (m : G → A → A → kˣ)
    (hm₁ : ∀ g a b b', m g a (b * b') = m g a b * m g a b')
    (hm₂ : ∀ g a a' b, m g (a * a') b = m g a b * m g a' b)
    (hm₃ : ∀ g h a b, m (g * h) a b = m g a b * m h a b)
    (hm₄ : ∀ g a b, m g a b = m g b a) (g : G) (X Y : PointedSkel k A) :
    (μ ((twisted m hm₁ hm₂ hm₃ hm₄).action.F g) X Y).1 = m g X.as Y.as :=
  rfl

/-- A twisted example is equivalent to the untwisted one when the tensor structures are
trivialised compatibly: `m g a b * θ g (a * b) = θ g a * θ g b` for scalars `θ g a` that are
multiplicative in `g`. The equivalence is the identity functor with `η_g = θ g`. -/
theorem isEquivalent_twisted_untwisted (m : G → A → A → kˣ)
    (hm₁ : ∀ g a b b', m g a (b * b') = m g a b * m g a b')
    (hm₂ : ∀ g a a' b, m g (a * a') b = m g a b * m g a' b)
    (hm₃ : ∀ g h a b, m (g * h) a b = m g a b * m h a b)
    (hm₄ : ∀ g a b, m g a b = m g b a) (θ : G → A → kˣ)
    (hθ₁ : ∀ g h a, θ (g * h) a = θ g a * θ h a)
    (hθ₂ : ∀ g a b, m g a b * θ g (a * b) = θ g a * θ g b) :
    (twisted m hm₁ hm₂ hm₃ hm₄).IsEquivalent (untwisted k A G) := by
  have hθ1 : ∀ a, θ 1 a = 1 := fun a => by
    have h := hθ₁ 1 1 a
    rw [mul_one] at h
    exact mul_eq_left.mp h.symm
  have hθu : ∀ g, θ g 1 = 1 := fun g => by
    have h := hθ₂ g 1 1
    rw [mul_one, PointedSkel.bichar_one_left (m g) (hm₂ g), one_mul] at h
    exact mul_eq_left.mp h.symm
  let η : ∀ g : G, (twisted m hm₁ hm₂ hm₃ hm₄).action.F g ⋙ 𝟭 _ ≅
      𝟭 _ ⋙ (untwisted k A G).action.F g := fun g =>
    PointedSkel.natIsoOfScalars (fun X => rfl) (fun X => θ g X.as)
      (fun {X Y} f => by
        by_cases h : X.as = Y.as
        · rw [h]
          exact mul_comm _ _
        · have h0 : f.1 = 0 := PointedSkel.val_eq_zero f h
          change f.1 * _ = _ * f.1
          rw [h0, zero_mul, mul_zero])
  refine ⟨𝟭 _, inferInstance, fun _ _ h => h, η, IsTensorFunctor.id k _, inferInstance,
    fun g => ?_, fun g h X => ?_, fun g X hX Y => ?_⟩
  · refine { unit := PointedSkel.hom_ext ?_, tensor := fun X Y => PointedSkel.hom_ext ?_ }
    · have h : (1 : kˣ) * θ g 1 = 1 := by rw [hθu, one_mul]
      simp only [Functor.comp_obj, Functor.id_obj, comp_ε, id_ε, Functor.id_map,
        Category.id_comp, PointedSkel.comp_val, CategoryTheory.Functor.map_id, Category.comp_id, η]
      exact congrArg Units.val h
    · have h : m g X.as Y.as * θ g (X.as * Y.as) = θ g X.as * θ g Y.as * 1 := by
        rw [mul_one, hθ₂]
      simp only [Functor.comp_obj, Functor.id_obj, comp_μ, id_μ, Functor.id_map,
        Category.id_comp, PointedSkel.comp_val, CategoryTheory.Functor.map_id, Category.comp_id,
        PointedSkel.tensorHom_val, η]
      exact congrArg Units.val h
  · have h : θ g X.as * (θ h X.as * 1) = 1 * θ (g * h) X.as := by
      rw [one_mul, mul_one, hθ₁]
    exact PointedSkel.hom_ext (congrArg Units.val h)
  · obtain rfl : (1 : G) = g := hX
    have h : (1 : kˣ) * (1 * θ 1 Y.as) = 1 * 1 := by rw [hθ1, mul_one, mul_one]
    exact PointedSkel.hom_ext (congrArg Units.val h)

/-- The lines graded by the group with two elements, all in degree `1` and with the braiding
of scalar `1`, on which the group with two elements acts by identity functors: the tensor
structure of the functor of `-1` has scalar `-1` on the pair of non-trivial lines, and all
other tensor structures are trivial. -/
def signTwisted (k : Type w) [Field k] : BraidedGCrossed k ℤˣ (PointedSkel k ℤˣ) :=
  twisted (PointedSkel.signTwist k) (PointedSkel.signTwist_mul_right k)
    (PointedSkel.signTwist_mul_left k) (PointedSkel.signTwist_mul_group k)
    (PointedSkel.signTwist_symm k)

/-- The sign-twisted action of the group with two elements is not equivalent to the untwisted
one when `2 ≠ 0`, although both act by identity functors on the same braided category: the
isomorphisms `η_g` of an equivalence are monoidal, so the square of `η_{-1}` on the
non-trivial line is `-1`; they are multiplicative in `g`, so this square is `1`. -/
theorem not_isEquivalent_signTwisted (k : Type w) [Field k] (h2 : (2 : k) ≠ 0) :
    ¬ (signTwisted k).IsEquivalent (untwisted k ℤˣ ℤˣ) := by
  rintro ⟨F, hFm, hF, η, hT, -, hη, hγ, -⟩
  have := hT.additive
  have := hT.linear
  let g : ℤˣ := -1
  let X : PointedSkel k ℤˣ := ⟨-1⟩
  have a₂ : ∀ u v : ℤˣ, u = v → ((η u).hom.app X).1 = ((η v).hom.app X).1 := by
    rintro u v rfl
    rfl
  -- multiplicativity of `η` in the group element
  have hmul : ∀ u v : ℤˣ,
      ((η u).hom.app X).1 * ((η v).hom.app X).1 = ((η (u * v)).hom.app X).1 := by
    intro u v
    have h := congrArg Subtype.val (hγ u v X)
    have a₁ : (F.map (((signTwisted k).action.γ u v).hom.app X)).1 = 1 :=
      PointedSkel.map_val_of_eq F rfl _
    have a₃ : (((untwisted k ℤˣ ℤˣ).action.γ u v).hom.app (F.obj X)).1 = 1 := rfl
    have a₄ : (((untwisted k ℤˣ ℤˣ).action.F u).map ((η v).hom.app X)).1 =
        ((η v).hom.app X).1 := rfl
    have a₅ : ((η u).hom.app (((signTwisted k).action.F v).obj X)).1 =
        ((η u).hom.app X).1 := rfl
    simp only [PointedSkel.comp_val, a₁, a₃, a₄, a₅, mul_one, one_mul] at h
    exact h
  have e₁ : ((η 1).hom.app X).1 = 1 := by
    have h := hmul 1 1
    rw [a₂ (1 * 1) 1 (mul_one 1)] at h
    have h₀ := PointedSkel.iso_hom_val_ne_zero ((η 1).app X)
    exact mul_right_cancel₀ h₀ (by rw [one_mul]; exact h)
  have e₂ : ((η g).hom.app X).1 * ((η g).hom.app X).1 = 1 := by
    rw [hmul g g, a₂ (g * g) 1 (by decide), e₁]
  -- the unit constraint of `η g`
  have e₃ : ((η g).hom.app (𝟙_ (PointedSkel k ℤˣ))).1 = 1 := by
    have h := congrArg Subtype.val (hη g).unit
    have c₁ : (F.map (ε ((signTwisted k).action.F g))).1 = 1 :=
      PointedSkel.map_val_of_eq F rfl _
    have c₂ : (ε ((untwisted k ℤˣ ℤˣ).action.F g)).1 = 1 := rfl
    have c₃ : (((untwisted k ℤˣ ℤˣ).action.F g).map (ε F)).1 = (ε F).1 := rfl
    have c₄ : (ε F).1 ≠ 0 := fun h0 => by
      have h1 := congrArg Subtype.val (Functor.Monoidal.ε_η F)
      rw [PointedSkel.comp_val, h0, zero_mul] at h1
      exact zero_ne_one h1
    simp only [comp_ε, PointedSkel.comp_val, c₁, c₂, c₃, mul_one, one_mul] at h
    exact mul_left_cancel₀ c₄ (by rw [mul_one]; exact h)
  -- the tensor constraint of `η g` on the pair of non-trivial lines
  have h := congrArg Subtype.val ((hη g).tensor X X)
  have b₁ : (F.map (μ ((signTwisted k).action.F g) X X)).1 = -1 :=
    (PointedSkel.map_val_of_eq F rfl _).trans (PointedSkel.signTwist_neg_one k)
  have b₂ : (μ F (((signTwisted k).action.F g).obj X) (((signTwisted k).action.F g).obj X)).1 =
      (μ F X X).1 := rfl
  have b₃ : ((η g).hom.app (X ⊗ X)).1 = 1 := by
    have a : ∀ Y Z : PointedSkel k ℤˣ, Y = Z →
        ((η g).hom.app Y).1 = ((η g).hom.app Z).1 := by
      rintro Y Z rfl
      rfl
    have hXX : X ⊗ X = 𝟙_ (PointedSkel k ℤˣ) :=
      congrArg PointedSkel.mk (show (-1 : ℤˣ) * -1 = 1 by decide)
    rw [a _ _ hXX, e₃]
  have b₄ : (μ ((untwisted k ℤˣ ℤˣ).action.F g) (F.obj X) (F.obj X)).1 = 1 := rfl
  have b₅ : (((untwisted k ℤˣ ℤˣ).action.F g).map (μ F X X)).1 = (μ F X X).1 := rfl
  have b₆ : (μ F X X).1 ≠ 0 := fun h0 => by
    have h1 := congrArg Subtype.val (Functor.Monoidal.μ_δ F X X)
    rw [PointedSkel.comp_val, h0, zero_mul] at h1
    exact zero_ne_one h1
  simp only [comp_μ, PointedSkel.comp_val, PointedSkel.tensorHom_val, b₁, b₂, b₃, b₄, b₅, e₂,
    mul_one, one_mul] at h
  have h₆ : (2 : k) * (μ F X X).1 = 0 := by
    rw [two_mul]
    calc (μ F X X).1 + (μ F X X).1 = (μ F X X).1 + (μ F X X).1 * -1 := by rw [h]
      _ = 0 := by rw [mul_neg_one, add_neg_cancel]
  exact b₆ ((mul_eq_zero.mp h₆).resolve_left h2)

/-- Over the rational numbers the sign-twisted action of the group with two elements is not
equivalent to the untwisted one. -/
theorem not_isEquivalent_signTwisted_rat :
    ¬ (signTwisted ℚ).IsEquivalent (untwisted ℚ ℤˣ ℤˣ) :=
  not_isEquivalent_signTwisted ℚ two_ne_zero

/-- The `ℤ`-graded lines, all in degree `1` and with the braiding of scalar `1`, on which `ℤ`
acts by identity functors, the tensor structure of the functor of `g` having scalar
`ε ^ (2 * g * a * b)` on the lines of labels `a` and `b`. -/
def zpowTwisted (k : Type w) [Field k] (ε : kˣ) :
    BraidedGCrossed k (Multiplicative ℤ) (PointedSkel k (Multiplicative ℤ)) :=
  twisted (fun g a b => ε ^ (2 * g.toAdd * a.toAdd * b.toAdd))
    (fun g a b b' => by simp [mul_add, zpow_add])
    (fun g a a' b => by simp [mul_add, add_mul, zpow_add])
    (fun g h a b => by simp [mul_add, add_mul, zpow_add])
    (fun g a b => by rw [mul_assoc, mul_assoc, mul_comm a.toAdd, ← mul_assoc, ← mul_assoc])

/-- The action of `ℤ` with tensor structures `ε ^ (2 * g * a * b)` is equivalent to the
untwisted one: take the identity functor with `η_g = ε ^ (-(g * a * a))` on the line of label
`a`, which is monoidal and multiplicative in `g`. -/
theorem isEquivalent_zpowTwisted (k : Type w) [Field k] (ε : kˣ) :
    (zpowTwisted k ε).IsEquivalent (untwisted k (Multiplicative ℤ) (Multiplicative ℤ)) :=
  isEquivalent_twisted_untwisted _ _ _ _ _ (fun g a => ε ^ (-(g.toAdd * a.toAdd * a.toAdd)))
    (fun g h a => by
      rw [← zpow_add]
      congr 1
      simp only [toAdd_mul]
      ring)
    (fun g a b => by
      rw [← zpow_add, ← zpow_add]
      congr 1
      simp only [toAdd_mul]
      ring)

end Twisted

end BraidedGCrossed

end TensorCat
