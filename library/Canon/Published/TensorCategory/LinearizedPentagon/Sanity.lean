import Canon.Published.TensorCategory.LinearizedPentagon
import Canon.TensorCat.DavydovYetter
import Canon.TensorCat.Deformation
import Canon.Lemmas.TensorCat.GradedPoint
import Canon.Lemmas.TensorCat.GradedPointSeries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.Module

/-!
# Tests for the linearised pentagon

* It is the linear term of the difference of the two sides of the pentagon for `α + t a`, and it
  vanishes on the linear term of the associator of every formal deformation.
* Coboundaries are cocycles, and the rescaling of the associator is no first order deformation.
* For one-dimensional spaces graded by a monoid it is the coboundary of group cohomology, with a
  cocycle and a function that is none for the integers.
* It is the Davydov-Yetter differential in degree three of the identity functor.
-/

namespace Published.TensorCategory

universe w v u

open CategoryTheory MonoidalCategory

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The change `α` of the associator, that is, its rescaling, is no first order deformation: its
coboundary is the composite of two sides of the pentagon, an isomorphism. -/
theorem pentagonCoboundary_associator (W X Y Z : C) :
    pentagonCoboundary (fun X Y Z => (α_ X Y Z).hom) W X Y Z =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  unfold pentagonCoboundary
  rw [MonoidalCategory.pentagon]
  abel

variable [MonoidalPreadditive C]

/-- The linearised pentagon is the linear term in `t` of the difference of the two sides of the
pentagon for `α + t a`. -/
theorem pentagon_sub_pentagon {k : Type w} [CommRing k] [Linear k C] [MonoidalLinear k C]
    (a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) (W X Y Z : C) (t : k) :
    ((α_ W X Y).hom + t • a W X Y) ▷ Z ≫ ((α_ W (X ⊗ Y) Z).hom + t • a W (X ⊗ Y) Z) ≫
        W ◁ ((α_ X Y Z).hom + t • a X Y Z) -
      ((α_ (W ⊗ X) Y Z).hom + t • a (W ⊗ X) Y Z) ≫
        ((α_ W X (Y ⊗ Z)).hom + t • a W X (Y ⊗ Z)) =
    t • pentagonCoboundary a W X Y Z +
      t ^ 2 • (a W X Y ▷ Z ≫ a W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom +
        a W X Y ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ a X Y Z +
        (α_ W X Y).hom ▷ Z ≫ a W (X ⊗ Y) Z ≫ W ◁ a X Y Z -
        a (W ⊗ X) Y Z ≫ a W X (Y ⊗ Z)) +
      t ^ 3 • (a W X Y ▷ Z ≫ a W (X ⊗ Y) Z ≫ W ◁ a X Y Z) := by
  have hp := MonoidalCategory.pentagon W X Y Z
  simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Preadditive.add_comp,
    Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, pentagonCoboundary, hp]
  module

/-- The linear term of the associator of a formal deformation satisfies the linearised
pentagon. -/
theorem pentagonCoboundary_formalDeformation (D : TensorCat.FormalDeformation C) (W X Y Z : C) :
    pentagonCoboundary (fun X Y Z => (D.assoc X Y Z).hom 1) W X Y Z = 0 := by
  have h := congrFun (D.pentagon W X Y Z) 1
  rw [TensorCat.FormalExt.comp_apply_one, TensorCat.FormalExt.comp_apply_one,
    TensorCat.FormalExt.comp_apply_one, TensorCat.FormalExt.comp_apply_zero] at h
  simp only [TensorCat.FormalExt.whiskerRight, TensorCat.FormalExt.whiskerLeft, D.assoc_zero,
    Preadditive.comp_add] at h
  rw [← sub_eq_zero] at h
  rw [← h, pentagonCoboundary]
  abel

/-- Coboundaries are cocycles: the change of the associator that comes from a first order change `φ`
of the identity of the tensor product satisfies the linearised pentagon. -/
theorem pentagonCoboundary_coboundary (φ : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    (hφ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'), (f ⊗ₘ g) ≫ φ X' Y' = φ X Y ≫ (f ⊗ₘ g))
    (W X Y Z : C) :
    pentagonCoboundary (fun X Y Z => (α_ X Y Z).hom ≫ X ◁ φ Y Z - φ (X ⊗ Y) Z ≫ (α_ X Y Z).hom +
      (α_ X Y Z).hom ≫ φ X (Y ⊗ Z) - φ X Y ▷ Z ≫ (α_ X Y Z).hom) W X Y Z = 0 := by
  have n1 : (α_ W X Y).hom ▷ Z ≫ φ (W ⊗ (X ⊗ Y)) Z = φ ((W ⊗ X) ⊗ Y) Z ≫ (α_ W X Y).hom ▷ Z := by
    simpa using hφ (α_ W X Y).hom (𝟙 Z)
  have n2 : φ W ((X ⊗ Y) ⊗ Z) ≫ W ◁ (α_ X Y Z).hom = W ◁ (α_ X Y Z).hom ≫ φ W (X ⊗ (Y ⊗ Z)) := by
    simpa using (hφ (𝟙 W) (α_ X Y Z).hom).symm
  have hp := MonoidalCategory.pentagon W X Y Z
  have hp' : ∀ {V : C} (f : W ⊗ (X ⊗ (Y ⊗ Z)) ⟶ V), (α_ W X Y).hom ▷ Z ≫
      (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom ≫ f =
        (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom ≫ f := fun f => by simp
  have hl : ∀ {A B : C} (f g : A ⟶ B), W ◁ (f - g) = W ◁ f - W ◁ g := fun f g =>
    (tensorLeft W).map_sub
  have hr : ∀ {A B : C} (f g : A ⟶ B), (f - g) ▷ Z = f ▷ Z - g ▷ Z := fun f g =>
    (tensorRight Z).map_sub
  simp only [pentagonCoboundary, hl, hr, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, Preadditive.comp_add, Preadditive.add_comp,
    Preadditive.comp_sub, Preadditive.sub_comp, MonoidalPreadditive.whiskerLeft_add,
    MonoidalPreadditive.add_whiskerRight, Category.assoc, n2, hp', hp, reassoc_of% n1,
    associator_naturality_right, associator_naturality_left_assoc,
    associator_naturality_middle_assoc]
  abel

end General

section Graded

open TensorCat GradedPt

variable {k : Type w} [CommRing k] {M : Type v} [Monoid M]

/-- The change of the associator of the category of one-dimensional `M`-graded spaces given by a
function `f` of three elements of `M`. -/
def gradedChange (f : M → M → M → k) (x y z : GradedPt k (MonoidHom.id M)) :
    (x ⊗ y) ⊗ z ⟶ x ⊗ (y ⊗ z) :=
  scalarHom (congrArg degree (mulObj_assoc x y z)) (f x.degree y.degree z.degree)

/-- For one-dimensional graded spaces the coboundary is that of group cohomology. -/
theorem val_pentagonCoboundary_gradedChange (f : M → M → M → k)
    (w x y z : GradedPt k (MonoidHom.id M)) :
    val (pentagonCoboundary (gradedChange f) w x y z) =
      f x.degree y.degree z.degree - f (w.degree * x.degree) y.degree z.degree +
        f w.degree (x.degree * y.degree) z.degree - f w.degree x.degree (y.degree * z.degree) +
          f w.degree x.degree y.degree := by
  have ha : ∀ x y z : GradedPt k (MonoidHom.id M),
      val (gradedChange f x y z) = f x.degree y.degree z.degree := fun _ _ _ => rfl
  simp only [pentagonCoboundary, sub_eq_add_neg, val_add, val_neg, val_comp, val_whiskerLeft,
    val_whiskerRight, val_associator_hom, ha, degree_tensorObj, one_mul, mul_one]

/-- The product `(a, b, c) ↦ a b c` is a first order deformation of the associator of
one-dimensional `ℤ`-graded spaces. -/
theorem pentagonCoboundary_mul (w x y z : GradedPt ℚ (MonoidHom.id (Multiplicative ℤ))) :
    pentagonCoboundary (gradedChange fun a b c => (a.toAdd * b.toAdd * c.toAdd : ℚ)) w x y z =
      0 := by
  apply hom_ext
  rw [val_pentagonCoboundary_gradedChange, val_zero]
  simp only [toAdd_mul]
  push_cast
  ring

/-- The function `(a, b, c) ↦ a ^ 2` is no first order deformation of it. -/
theorem pentagonCoboundary_sq_ne_zero :
    ∃ w x y z : GradedPt ℚ (MonoidHom.id (Multiplicative ℤ)),
      pentagonCoboundary (gradedChange fun a _ _ => (a.toAdd : ℚ) ^ 2) w x y z ≠ 0 := by
  let g : GradedPt ℚ (MonoidHom.id (Multiplicative ℤ)) := Multiplicative.ofAdd (1 : ℤ)
  refine ⟨g, g, g, g, fun h => ?_⟩
  have h1 := congrArg val h
  rw [val_pentagonCoboundary_gradedChange, val_zero] at h1
  have hg : g.degree.toAdd = 1 := rfl
  simp only [toAdd_mul, hg] at h1
  norm_num at h1

end Graded

section DavydovYetter

open TensorCat.DavydovYetterCohomology

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The cochain of degree three of the Davydov-Yetter complex of the identity functor given by a
change of the associator. -/
def changeFamily (a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) : Family (𝟭 C) 3 := fun X =>
  (X 0 ◁ X 1 ◁ (ρ_ (X 2)).hom) ≫ (α_ (X 0) (X 1) (X 2)).inv ≫ a (X 0) (X 1) (X 2) ≫
    (X 0 ◁ X 1 ◁ (ρ_ (X 2)).inv)

variable (k : Type w) [CommRing k] [Linear k C]

/-- The second term of the Davydov-Yetter differential, which merges the first two objects. -/
theorem mergeFace_zero_changeFamily (a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
    (X : Fin 4 → C) :
    mergeFace k (𝟭 C) 2 0 (changeFamily a) X =
      (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).hom) ≫ (α_ (X 0) (X 1) (X 2 ⊗ X 3)).inv ≫
        (α_ (X 0 ⊗ X 1) (X 2) (X 3)).inv ≫
        (a (X 0 ⊗ X 1) (X 2) (X 3) ≫ (α_ (X 0) (X 1) (X 2 ⊗ X 3)).hom) ≫
        (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).inv) := by
  change ((α_ (X 0) (X 1) (X 2 ⊗ (X 3 ⊗ 𝟙_ C))).inv ≫ (𝟙 (X 0 ⊗ X 1)) ▷ (X 2 ⊗ (X 3 ⊗ 𝟙_ C))) ≫
    (((X 0 ⊗ X 1) ◁ X 2 ◁ (ρ_ (X 3)).hom) ≫ (α_ (X 0 ⊗ X 1) (X 2) (X 3)).inv ≫
      a (X 0 ⊗ X 1) (X 2) (X 3) ≫ ((X 0 ⊗ X 1) ◁ X 2 ◁ (ρ_ (X 3)).inv)) ≫
    ((𝟙 (X 0 ⊗ X 1)) ▷ (X 2 ⊗ (X 3 ⊗ 𝟙_ C)) ≫ (α_ (X 0) (X 1) (X 2 ⊗ (X 3 ⊗ 𝟙_ C))).hom) = _
  monoidal

/-- The third term of the Davydov-Yetter differential, which merges the middle objects. -/
theorem mergeFace_one_changeFamily (a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
    (X : Fin 4 → C) :
    mergeFace k (𝟭 C) 2 1 (changeFamily a) X =
      (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).hom) ≫ (α_ (X 0) (X 1) (X 2 ⊗ X 3)).inv ≫
        (α_ (X 0 ⊗ X 1) (X 2) (X 3)).inv ≫
        ((α_ (X 0) (X 1) (X 2)).hom ▷ X 3 ≫ a (X 0) (X 1 ⊗ X 2) (X 3) ≫
          X 0 ◁ (α_ (X 1) (X 2) (X 3)).hom) ≫
        (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).inv) := by
  change (X 0 ◁ ((α_ (X 1) (X 2) (X 3 ⊗ 𝟙_ C)).inv ≫ (𝟙 (X 1 ⊗ X 2)) ▷ (X 3 ⊗ 𝟙_ C))) ≫
    ((X 0 ◁ (X 1 ⊗ X 2) ◁ (ρ_ (X 3)).hom) ≫ (α_ (X 0) (X 1 ⊗ X 2) (X 3)).inv ≫
      a (X 0) (X 1 ⊗ X 2) (X 3) ≫ (X 0 ◁ (X 1 ⊗ X 2) ◁ (ρ_ (X 3)).inv)) ≫
    (X 0 ◁ ((𝟙 (X 1 ⊗ X 2)) ▷ (X 3 ⊗ 𝟙_ C) ≫ (α_ (X 1) (X 2) (X 3 ⊗ 𝟙_ C)).hom)) = _
  monoidal

/-- The fourth term of the Davydov-Yetter differential, which merges the last two objects. -/
theorem mergeFace_two_changeFamily (a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
    (X : Fin 4 → C) :
    mergeFace k (𝟭 C) 2 2 (changeFamily a) X =
      (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).hom) ≫ (α_ (X 0) (X 1) (X 2 ⊗ X 3)).inv ≫
        (α_ (X 0 ⊗ X 1) (X 2) (X 3)).inv ≫
        ((α_ (X 0 ⊗ X 1) (X 2) (X 3)).hom ≫ a (X 0) (X 1) (X 2 ⊗ X 3)) ≫
        (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).inv) := by
  change (X 0 ◁ X 1 ◁ ((α_ (X 2) (X 3) (𝟙_ C)).inv ≫ (𝟙 (X 2 ⊗ X 3)) ▷ (𝟙_ C))) ≫
    ((X 0 ◁ X 1 ◁ (ρ_ (X 2 ⊗ X 3)).hom) ≫ (α_ (X 0) (X 1) (X 2 ⊗ X 3)).inv ≫
      a (X 0) (X 1) (X 2 ⊗ X 3) ≫ (X 0 ◁ X 1 ◁ (ρ_ (X 2 ⊗ X 3)).inv)) ≫
    (X 0 ◁ X 1 ◁ ((𝟙 (X 2 ⊗ X 3)) ▷ (𝟙_ C) ≫ (α_ (X 2) (X 3) (𝟙_ C)).hom)) = _
  monoidal

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The first term of the Davydov-Yetter differential, which adds an object on the left. -/
theorem consFace_changeFamily (a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) (X : Fin 4 → C) :
    consFace k (𝟭 C) 3 (changeFamily a) X =
      (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).hom) ≫ (α_ (X 0) (X 1) (X 2 ⊗ X 3)).inv ≫
        (α_ (X 0 ⊗ X 1) (X 2) (X 3)).inv ≫
        ((α_ (X 0) (X 1) (X 2)).hom ▷ X 3 ≫ (α_ (X 0) (X 1 ⊗ X 2) (X 3)).hom ≫
          X 0 ◁ a (X 1) (X 2) (X 3)) ≫
        (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).inv) := by
  change X 0 ◁ ((X 1 ◁ X 2 ◁ (ρ_ (X 3)).hom) ≫ (α_ (X 1) (X 2) (X 3)).inv ≫
    a (X 1) (X 2) (X 3) ≫ (X 1 ◁ X 2 ◁ (ρ_ (X 3)).inv)) = _
  monoidal

/-- The last term of the Davydov-Yetter differential, which adds an object on the right. -/
theorem snocFace_changeFamily (a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) (X : Fin 4 → C) :
    snocFace k (𝟭 C) 3 (changeFamily a) X =
      (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).hom) ≫ (α_ (X 0) (X 1) (X 2 ⊗ X 3)).inv ≫
        (α_ (X 0 ⊗ X 1) (X 2) (X 3)).inv ≫
        (a (X 0) (X 1) (X 2) ▷ X 3 ≫ (α_ (X 0) (X 1 ⊗ X 2) (X 3)).hom ≫
          X 0 ◁ (α_ (X 1) (X 2) (X 3)).hom) ≫
        (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).inv) := by
  let e3 : X 3 ⊗ 𝟙_ C ≅ 𝟙_ C ⊗ X 3 := ρ_ (X 3) ≪≫ (λ_ (X 3)).symm
  let e2 : X 2 ⊗ (X 3 ⊗ 𝟙_ C) ≅ (X 2 ⊗ 𝟙_ C) ⊗ X 3 := whiskerLeftIso (X 2) e3 ≪≫ (α_ _ _ _).symm
  let e1 : X 1 ⊗ (X 2 ⊗ (X 3 ⊗ 𝟙_ C)) ≅ (X 1 ⊗ (X 2 ⊗ 𝟙_ C)) ⊗ X 3 :=
    whiskerLeftIso (X 1) e2 ≪≫ (α_ _ _ _).symm
  let e0 : X 0 ⊗ (X 1 ⊗ (X 2 ⊗ (X 3 ⊗ 𝟙_ C))) ≅ (X 0 ⊗ (X 1 ⊗ (X 2 ⊗ 𝟙_ C))) ⊗ X 3 :=
    whiskerLeftIso (X 0) e1 ≪≫ (α_ _ _ _).symm
  change e0.hom ≫ ((X 0 ◁ X 1 ◁ (ρ_ (X 2)).hom) ≫ (α_ (X 0) (X 1) (X 2)).inv ≫
    a (X 0) (X 1) (X 2) ≫ (X 0 ◁ X 1 ◁ (ρ_ (X 2)).inv)) ▷ X 3 ≫ e0.inv = _
  simp only [e0, e1, e2, e3, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Iso.symm_hom, Iso.symm_inv]
  monoidal

/-- The linearised pentagon is the Davydov-Yetter differential in degree three, up to the
constraints that identify the bracketings. -/
theorem differential_changeFamily (a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
    (X : Fin 4 → C) :
    differential k (𝟭 C) 3 (changeFamily a) X =
      (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).hom) ≫ (α_ (X 0) (X 1) (X 2 ⊗ X 3)).inv ≫
        (α_ (X 0 ⊗ X 1) (X 2) (X 3)).inv ≫ pentagonCoboundary a (X 0) (X 1) (X 2) (X 3) ≫
        (X 0 ◁ X 1 ◁ X 2 ◁ (ρ_ (X 3)).inv) := by
  have h : differential k (𝟭 C) 3 = consFace k (𝟭 C) 3 - mergeFace k (𝟭 C) 2 0 +
      mergeFace k (𝟭 C) 2 1 - mergeFace k (𝟭 C) 2 2 + snocFace k (𝟭 C) 3 := by
    change consFace k (𝟭 C) 3 + ∑ i : Fin 3, (-1 : k) ^ (i.val + 1) • mergeFace k (𝟭 C) 2 i +
      (-1 : k) ^ (3 + 1) • snocFace k (𝟭 C) 3 = _
    rw [Fin.sum_univ_three]
    change consFace k (𝟭 C) 3 + ((-1 : k) ^ 1 • mergeFace k (𝟭 C) 2 0 +
      (-1 : k) ^ 2 • mergeFace k (𝟭 C) 2 1 + (-1 : k) ^ 3 • mergeFace k (𝟭 C) 2 2) +
        (-1 : k) ^ 4 • snocFace k (𝟭 C) 3 = _
    module
  rw [h]
  change consFace k (𝟭 C) 3 (changeFamily a) X - mergeFace k (𝟭 C) 2 0 (changeFamily a) X +
      mergeFace k (𝟭 C) 2 1 (changeFamily a) X - mergeFace k (𝟭 C) 2 2 (changeFamily a) X +
        snocFace k (𝟭 C) 3 (changeFamily a) X = _
  rw [consFace_changeFamily, mergeFace_zero_changeFamily, mergeFace_one_changeFamily,
    mergeFace_two_changeFamily, snocFace_changeFamily, pentagonCoboundary]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sub,
    Preadditive.sub_comp]
  rfl

end DavydovYetter

end Published.TensorCategory
