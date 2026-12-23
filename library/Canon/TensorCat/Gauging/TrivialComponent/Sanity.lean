/-
Tests for the braiding of the trivial component.
-/
import Canon.TensorCat.Gauging.TrivialComponent
import Canon.TensorCat.GCrossed.Sanity
import Canon.Lemmas.TensorCat.GCrossed.Bicharacter
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum

/-!
# Tests for the braiding of the trivial component

* The braiding is the crossed braiding followed by the identification of `T_1` with the
  identity, and `T_1` sends that identification to `γ_{1,1}`.
* For a braided category with the trivial action it is the braiding of the category.
* On a pointed category with the trivial grading the scalars of the crossed braiding are the
  scalars of the braiding, so the braiding need not be symmetric.
* The action on the component of degree `1` is that of the category on objects, morphisms,
  tensor maps and composition isomorphisms; the group with two elements can exchange the labels
  `1` and `-1` of a component with a non-symmetric braiding.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v u

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Composing the braiding of the component of degree `1` with the inverse of the crossed
braiding gives an identification of `T_1 Y` with `Y` whose image under `T_1` is `γ_{1,1}`. -/
theorem trivialComponentBraided_spec (S : BraidedGCrossed k G C)
    (X Y : (S.grading.component 1).FullSubcategory) :
    ∃ υ : (S.action.F 1).obj Y.obj ⟶ Y.obj,
      (S.action.F 1).map υ = (S.action.γ 1 1).hom.app Y.obj ≫
          eqToHom (congrArg (fun m => (S.action.F m).obj Y.obj) (one_mul 1)) ∧
        (S.trivialComponentBraided.braiding X Y).hom.hom =
          (S.braiding 1 X.obj X.property Y.obj).hom ≫ υ ▷ X.obj := by
  refine ⟨S.action.unitIso.hom.app Y.obj, ?_, rfl⟩
  rw [GroupAction.map_unitIso_hom_app, NatTrans.comp_app, GroupAction.congrIso_hom_app]

/-- For a braided category with the trivial action the braiding of the component of degree `1`
is the braiding of the category. -/
theorem trivialComponentBraided_ofBraided [BraidedCategory C] (γ : Grading G C)
    (hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X)
    (X Y : ((ofBraided k γ hγ).grading.component 1).FullSubcategory) :
    ((ofBraided k γ hγ).trivialComponentBraided.braiding X Y).hom.hom =
      (β_ X.obj Y.obj).hom := by
  have hu : (ofBraided k γ hγ).action.unitIso.hom.app Y.obj = 𝟙 Y.obj := by
    refine ((ofBraided k γ hγ).action.F 1).map_injective ?_
    rw [GroupAction.map_unitIso_hom_app, NatTrans.comp_app, GroupAction.congrIso_hom_app]
    simp [ofBraided, GroupAction.trivial]
  change (β_ X.obj Y.obj).hom ≫
    (ofBraided k γ hγ).action.unitIso.hom.app Y.obj ▷ X.obj = _
  rw [hu]
  change (β_ X.obj Y.obj).hom ≫ 𝟙 Y.obj ▷ X.obj = _
  simp

section Pointed

variable {A : Type u} [CommMonoid A]

/-- For a bicharacter with the trivial grading and action the braiding of the component of
degree `1` has the scalars of the bicharacter. -/
theorem trivialComponentBraided_bichar (c : A → A → kˣ)
    (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
    (hc₂ : ∀ a a' b : A, c (a * a') b = c a b * c a' b)
    (X Y : ((bicharCrossed k G c hc₁ hc₂).grading.component 1).FullSubcategory) :
    ((bicharCrossed k G c hc₁ hc₂).trivialComponentBraided.braiding X Y).hom.hom.1 =
      c X.obj.as Y.obj.as := by
  obtain ⟨υ, h₁, h₂⟩ := trivialComponentBraided_spec _ X Y
  have hu : υ.1 = 1 := by
    have := congrArg Subtype.val h₁
    change υ.1 = (1 : k) * _ at this
    rw [this, PointedSkel.eqToHom_val, one_mul]
  rw [h₂]
  change (c X.obj.as Y.obj.as : k) * υ.1 = _
  rw [hu, mul_one]

/-- Two of these braidings need not be mutually inverse: with the sign bicharacter on the two
labels the double braiding of the non-trivial label with itself is the identity, and with a
bicharacter taking a value other than `±1` it is not. -/
theorem trivialComponentBraided_not_symmetric (c : A → A → kˣ)
    (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
    (hc₂ : ∀ a a' b : A, c (a * a') b = c a b * c a' b) (a : A) (ha : c a a * c a a ≠ 1) :
    ¬ ∀ X Y : ((bicharCrossed k G c hc₁ hc₂).grading.component 1).FullSubcategory,
      ((bicharCrossed k G c hc₁ hc₂).trivialComponentBraided.braiding X Y).hom ≫
        ((bicharCrossed k G c hc₁ hc₂).trivialComponentBraided.braiding Y X).hom = 𝟙 _ := by
  intro h
  let X : ((bicharCrossed k G c hc₁ hc₂).grading.component 1).FullSubcategory := ⟨⟨a⟩, rfl⟩
  have h' : _ = (1 : k) := congrArg (fun f => (f.hom).1) (h X X)
  refine ha (Units.ext ?_)
  simp only [ObjectProperty.FullSubcategory.comp_hom, PointedSkel.comp_val,
    trivialComponentBraided_bichar] at h'
  exact h'

end Pointed

/-- Over the rationals the bicharacter `2 ^ (m * n)` of the natural numbers gives a component of
degree `1` whose braiding is not symmetric. -/
theorem exists_trivialComponentBraided_not_symmetric :
    ∃ S : BraidedGCrossed ℚ G (PointedSkel ℚ (Multiplicative ℕ)),
      ¬ ∀ X Y : (S.grading.component 1).FullSubcategory,
        (S.trivialComponentBraided.braiding X Y).hom ≫
          (S.trivialComponentBraided.braiding Y X).hom = 𝟙 _ := by
  refine ⟨_, trivialComponentBraided_not_symmetric (G := G)
    (fun a b : Multiplicative ℕ => (Units.mk0 (2 : ℚ) two_ne_zero) ^ (a.toAdd * b.toAdd))
    (fun a b b' => ?_) (fun a a' b => ?_) (Multiplicative.ofAdd 1) ?_⟩
  · rw [← pow_add, toAdd_mul, mul_add]
  · rw [← pow_add, toAdd_mul, add_mul]
  · intro h
    have := congrArg Units.val h
    norm_num at this

section Action

open Functor.LaxMonoidal

/-- The action on the component of degree `1` is the restriction of the action. -/
theorem trivialComponentAction_values (S : BraidedGCrossed k G C) (g h : G)
    {X Y : (S.grading.component 1).FullSubcategory} (f : X ⟶ Y) :
    ((S.trivialComponentAction.1.F g).obj X).obj = (S.action.F g).obj X.obj ∧
      ((S.trivialComponentAction.1.F g).map f).hom = (S.action.F g).map f.hom ∧
      (μ (S.trivialComponentAction.1.F g) X Y).hom = μ (S.action.F g) X.obj Y.obj ∧
      ((S.trivialComponentAction.1.γ g h).hom.app X).hom = (S.action.γ g h).hom.app X.obj :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A translation sends the double braiding of two objects of degree `1` to that of their
translates. -/
theorem trivialComponentAction_monodromy (S : BraidedGCrossed k G C) (g : G)
    (X Y : (S.grading.component 1).FullSubcategory) :
    letI := S.trivialComponentBraided
    μ (S.trivialComponentAction.1.F g) X Y ≫
        (S.trivialComponentAction.1.F g).map ((β_ X Y).hom ≫ (β_ Y X).hom) =
      ((β_ ((S.trivialComponentAction.1.F g).obj X) ((S.trivialComponentAction.1.F g).obj Y)).hom ≫
          (β_ ((S.trivialComponentAction.1.F g).obj Y)
            ((S.trivialComponentAction.1.F g).obj X)).hom) ≫
        μ (S.trivialComponentAction.1.F g) X Y := by
  let _ := S.trivialComponentBraided
  rw [Functor.map_comp, ← Category.assoc, S.trivialComponentAction.2 g X Y, Category.assoc,
    S.trivialComponentAction.2 g Y X, Category.assoc]

/-- The group with two elements acts on the lines of labels in the integers, with a braiding that
is not symmetric, exchanging the labels `1` and `-1`. -/
theorem exists_trivialComponentAction_moves :
    ∃ S : BraidedGCrossed ℚ ℤˣ (PointedSkel ℚ (Multiplicative ℤ)),
      ∃ X : (S.grading.component 1).FullSubcategory,
        ((S.trivialComponentAction.1.F (-1)).obj X).obj ≠ X.obj ∧
          (S.trivialComponentBraided.braiding X X).hom ≫
            (S.trivialComponentBraided.braiding X X).hom ≠ 𝟙 _ := by
  let Φ : ℤˣ →* MulAut (Multiplicative ℤ) :=
    { toFun := fun u =>
        { toFun := fun a => Multiplicative.ofAdd ((u : ℤ) * a.toAdd)
          invFun := fun a => Multiplicative.ofAdd ((u : ℤ) * a.toAdd)
          left_inv := fun a => by simp [← mul_assoc]
          right_inv := fun a => by simp [← mul_assoc]
          map_mul' := fun a b => by simp [mul_add] }
      map_one' := by ext a; simp
      map_mul' := fun u v => by ext a; simp [mul_assoc] }
  let c : Multiplicative ℤ → Multiplicative ℤ → ℚˣ :=
    fun a b => Units.mk0 (2 : ℚ) two_ne_zero ^ (a.toAdd * b.toAdd)
  let S := PointedSkel.crossed (k := ℚ) (1 : Multiplicative ℤ →* ℤˣ) Φ c
    (fun g a => by simp) (fun a b => by simp [mul_comm])
    (fun a b b' => by simp [c, mul_add, zpow_add])
    (fun a a' b => by simp [c, add_mul, zpow_add])
    (fun g a b => by
      simp only [c, Φ, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
        toAdd_ofAdd]
      rw [mul_mul_mul_comm, Int.units_coe_mul_self, one_mul])
  let X : (S.grading.component 1).FullSubcategory := ⟨⟨Multiplicative.ofAdd 1⟩, rfl⟩
  refine ⟨S, X, fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (fun A : PointedSkel ℚ (Multiplicative ℤ) => A.as.toAdd) h
    change ((-1 : ℤˣ) : ℤ) * 1 = 1 at h'
    simp at h'
  · obtain ⟨υ, h₁, h₂⟩ := trivialComponentBraided_spec S X X
    have hu : υ.1 = 1 := by
      have := congrArg Subtype.val h₁
      change υ.1 = (1 : ℚ) * _ at this
      rw [this, PointedSkel.eqToHom_val, one_mul]
    have h' : _ = (1 : ℚ) := congrArg (fun f => (f.hom).1) h
    simp only [ObjectProperty.FullSubcategory.comp_hom, PointedSkel.comp_val, h₂] at h'
    change ((c (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℚ) * υ.1) *
      ((c (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℚ) * υ.1) = 1 at h'
    rw [hu] at h'
    norm_num [c] at h'

end Action

end BraidedGCrossed

end TensorCat
