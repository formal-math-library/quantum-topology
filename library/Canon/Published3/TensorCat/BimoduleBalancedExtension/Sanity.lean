/-
Tests for the extensions of balanced functors of bimodule categories.
-/
import Canon.Lemmas.DefectTQFT.ZeroModuleCategory
import Canon.Lemmas.TensorCat.PointModule
import Canon.Published3.TensorCat.BimoduleBalancedComposition.Sanity
import Canon.Published3.TensorCat.BimoduleBalancedExtension

/-!
# Tests for the extensions of balanced functors of bimodule categories

* Along a universal balanced functor of finite bimodule categories every other one has an extension,
  and its underlying functor is unique up to isomorphism.
* A bimodule functor `H` extends the composition of `U` with `H` along `U`.
* On the pointed category of the group `{1, -1}` over `ℚ` the extensions of the right action,
  twisted by a character, commute with the left action by isomorphisms with the values of this
  character.
* Nothing but a constant functor extends along the functor to the category with one object.
-/

namespace Published3.BimoduleBalancedExtensionSanity

open CategoryTheory MonoidalCategory TensorCat BimoduleBalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe w v u

section Universal

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P P' : FinBimodCat k A C}
  {U : BimoduleBalancedFunctor k A.carrier B.carrier C.carrier M.carrier N.carrier P.carrier}

/-- Every balanced functor has an extension along a universal one. -/
theorem nonempty_extension (hU : IsRelativeDeligneProduct k U.toBalancedFunctor)
    (F : BimoduleBalancedFunctor k A.carrier B.carrier C.carrier M.carrier N.carrier P'.carrier) :
    Nonempty (U.Extension F) :=
  let ⟨H, e, hl, hr⟩ := BimoduleBalancedCompositionSanity.exists_postcomp_iso U hU F
  ⟨⟨H, e, hl, hr⟩⟩

end Universal

section General

variable {k : Type w} [Field k] {A B C : Type u} [Category.{v} A] [MonoidalCategory A]
  [Category.{v} B] [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [BimoduleCategory A B M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  [MonoidalRightAction C N] [BimoduleCategory B C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction A P]
  [MonoidalRightAction C P] [BimoduleCategory A C P]

/-- The functor of an extension along a universal balanced functor is unique up to isomorphism. -/
theorem nonempty_iso {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear k Q]
    [MonoidalLeftAction A Q] [MonoidalRightAction C Q] [BimoduleCategory A C Q]
    {U : BimoduleBalancedFunctor k A B C M N P} {F : BimoduleBalancedFunctor k A B C M N Q}
    (hU : IsRelativeDeligneProduct k U.toBalancedFunctor) (E E' : U.Extension F) :
    Nonempty (E.functor.toFunctor ≅ E'.functor.toFunctor) := by
  have := hU.isEquivalence Q
  let e : (U.toBalancedFunctor.postcompFunctor Q).obj
      ⟨E.functor.toFunctor, E.functor.isRightExactLinear⟩ ≅
      (U.toBalancedFunctor.postcompFunctor Q).obj
        ⟨E'.functor.toFunctor, E'.functor.isRightExactLinear⟩ := E.iso ≪≫ E'.iso.symm
  exact ⟨(ObjectProperty.ι _).mapIso ((U.toBalancedFunctor.postcompFunctor Q).preimageIso e)⟩

/-- A bimodule functor extends its composition with `U`. -/
noncomputable def ofPostcomp {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
    [MonoidalLeftAction A Q] [MonoidalRightAction C Q] [BimoduleCategory A C Q]
    (U : BimoduleBalancedFunctor k A B C M N P) (H : BimoduleFunctor k A C P Q) :
    U.Extension (U.postcomp H) where
  functor := H
  iso := Iso.refl _
  iso_leftAction a m n := by
    change _ ≫ a ⊴ₗ 𝟙 _ = 𝟙 _ ≫ _
    simp
  iso_rightAction m n c := by
    change _ ≫ 𝟙 _ ⊵ᵣ c = 𝟙 _ ≫ _
    simp

end General

section Pointed

open PointedSkel

/-- An extension of the right action, twisted by a character `χ`, commutes with the left action by
isomorphisms of scalar `χ g`, up to the scalars for the right action. -/
theorem leftAction_val (χ : ℤˣ →* ℚˣ)
    (E : (bimoduleBalancedRightAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
      (isRightExactBilinear_rightAction ℚ ℤˣ)).Extension
        ((bimoduleBalancedRightAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
          (isRightExactBilinear_rightAction ℚ ℤˣ)).postcomp (twistedId χ))) (g : ℤˣ) :
    (E.functor.leftLinear.δₗ ⟨g⟩ ⟨1⟩).1 = χ g * (E.functor.rightLinear.δᵣ ⟨1⟩ ⟨g⟩).1 := by
  have := E.functor.isRightExactLinear.1
  have := E.functor.isRightExactLinear.2.1
  let G := E.functor.toFunctor
  let ε : ℤˣ → ℤˣ → ℚ := fun m n => ((E.iso.hom.natTrans.app ⟨m⟩).app ⟨n⟩).1
  have h1 : (G.map (BimoduleCategory.middleAssocIso (⟨g⟩ : PointedSkel ℚ ℤˣ)
      (⟨1⟩ : PointedSkel ℚ ℤˣ) (⟨1⟩ : PointedSkel ℚ ℤˣ)).hom).1 *
        (δₗ G (⟨g⟩ : PointedSkel ℚ ℤˣ) ⟨1 * 1⟩).1 * ε 1 1 =
      ε (g * 1) 1 * (1 * (χ g : ℚ)) := congrArg Subtype.val (E.iso_leftAction ⟨g⟩ ⟨1⟩ ⟨1⟩)
  have h2 : (G.map (αᵣ (⟨1⟩ : PointedSkel ℚ ℤˣ) (⟨1⟩ : PointedSkel ℚ ℤˣ)
      (⟨g⟩ : PointedSkel ℚ ℤˣ)).hom).1 * (δᵣ G ⟨1 * 1⟩ (⟨g⟩ : PointedSkel ℚ ℤˣ)).1 * ε 1 1 =
      ε 1 (1 * g) * (1 * 1) := congrArg Subtype.val (E.iso_rightAction ⟨1⟩ ⟨1⟩ ⟨g⟩)
  have h3 : (G.map (αᵣ (⟨1⟩ : PointedSkel ℚ ℤˣ) (⟨g⟩ : PointedSkel ℚ ℤˣ)
      (⟨1⟩ : PointedSkel ℚ ℤˣ)).inv).1 * ε 1 (g * 1) = ε (1 * g) 1 * 1 :=
    congrArg Subtype.val (E.iso.hom.comm ⟨1⟩ ⟨g⟩ ⟨1⟩)
  have h0 : ε 1 1 ≠ 0 := fun h => by
    have h4 := congrArg (fun t => ((t.natTrans.app (⟨1⟩ : PointedSkel ℚ ℤˣ)).app
      (⟨1⟩ : PointedSkel ℚ ℤˣ)).1) E.iso.hom_inv_id
    change ε 1 1 * _ = (1 : ℚ) at h4
    rw [h, zero_mul] at h4
    exact zero_ne_one h4
  rw [map_val_of_eq G (congrArg PointedSkel.mk (mul_assoc g 1 1))] at h1
  rw [map_val_of_eq G (congrArg PointedSkel.mk (mul_assoc 1 1 g).symm)] at h2
  rw [map_val_of_eq G (congrArg PointedSkel.mk (mul_assoc 1 g 1))] at h3
  change 1 * (δₗ G (⟨g⟩ : PointedSkel ℚ ℤˣ) ⟨1⟩).1 * ε 1 1 = _ at h1
  change 1 * (δᵣ G ⟨1⟩ (⟨g⟩ : PointedSkel ℚ ℤˣ)).1 * ε 1 1 = _ at h2
  change 1 * ε 1 (g * 1) = _ at h3
  simp only [mul_one, one_mul] at h1 h2 h3
  change (δₗ G (⟨g⟩ : PointedSkel ℚ ℤˣ) ⟨1⟩).1 = χ g * (δᵣ G ⟨1⟩ (⟨g⟩ : PointedSkel ℚ ℤˣ)).1
  refine mul_right_cancel₀ h0 ?_
  rw [h1, mul_assoc, h2, h3, mul_comm]

/-! The category with one morphism is a bimodule category with the trivial actions. -/

/-- The action on the left. -/
@[reducible]
def pointAction : MonoidalLeftAction (PointedSkel ℚ ℤˣ) (Discrete PUnit.{1}) :=
  DefectTQFT.ZeroModuleCategory.trivialAction _ _

attribute [local instance] DefectTQFT.PointCategory.unique DefectTQFT.PointCategory.preadditive
  DefectTQFT.ZeroModuleCategory.linear pointAction PointModule.action

/-- The bimodule category with one object. -/
@[instance_reducible]
def pointBimodule :
    BimoduleCategory (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (Discrete PUnit.{1}) where
  middleAssocIso _ m _ := Iso.refl m
  middleAssocIso_hom_naturality _ _ _ := Subsingleton.elim _ _
  pentagon_left _ _ _ _ := Subsingleton.elim _ _
  pentagon_right _ _ _ _ := Subsingleton.elim _ _
  triangle_left _ _ := Subsingleton.elim _ _
  triangle_right _ _ := Subsingleton.elim _ _

attribute [local instance] pointBimodule

/-- The balanced functor to the category with one object. -/
noncomputable def toPoint : BimoduleBalancedFunctor ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
    (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (Discrete PUnit.{1}) where
  functor := (Functor.const _).obj ((Functor.const _).obj ⟨⟨⟩⟩)
  isRightExactBilinear := by
    have h : ∀ F : PointedSkel ℚ ℤˣ ⥤ Discrete PUnit.{1}, IsRightExactLinear ℚ F := fun F =>
      ⟨⟨fun {_ _ _ _} => Subsingleton.elim _ _⟩, ⟨fun _ _ => Subsingleton.elim _ _⟩,
        ⟨fun _ _ _ => ⟨fun {_} => ⟨fun _ => ⟨{ desc := fun _ => default }⟩⟩⟩⟩⟩
    exact ⟨fun _ => h _, fun _ => h _⟩
  balancing _ _ _ := Iso.refl _
  balancing_naturality _ _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _
  leftLinear _ := leftLinearOfLineator _ (fun _ _ => Iso.refl _) (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    fun _ => Subsingleton.elim _ _
  rightLinear _ := rightLinearOfLineator _ (fun _ _ => Iso.refl _)
    (fun _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _) fun _ => Subsingleton.elim _ _
  isBimoduleBalanced := ⟨fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- The right action has no extension along it: its values are not all isomorphic. -/
theorem isEmpty_extension_toPoint : IsEmpty (toPoint.Extension
    (bimoduleBalancedRightAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
      (isRightExactBilinear_rightAction ℚ ℤˣ))) := by
  refine ⟨fun E => ?_⟩
  have e := BalancedFunctor.functorIso E.iso
  have h : (1 * 1 : ℤˣ) = -1 * 1 := as_eq_of_iso
    (((e.app (⟨1⟩ : PointedSkel ℚ ℤˣ)).app (⟨1⟩ : PointedSkel ℚ ℤˣ)).symm ≪≫
      (e.app (⟨-1⟩ : PointedSkel ℚ ℤˣ)).app (⟨1⟩ : PointedSkel ℚ ℤˣ))
  exact absurd h (by decide)

end Pointed

end Published3.BimoduleBalancedExtensionSanity
