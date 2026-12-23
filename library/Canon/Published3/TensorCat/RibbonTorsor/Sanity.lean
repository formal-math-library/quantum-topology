import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Published3.TensorCat.RibbonTorsor

/-!
# Tests for the change of a ribbon structure

* Every ribbon structure arises from a given one, for exactly one automorphism `ψ`; the changes
  compose.
* Example: the two super lines have the trivial twist and the parity twist, and the parity
  automorphism exchanges the two.
* A monoidal automorphism of order three is excluded: composed with a ribbon structure it need not
  give one.
-/

namespace Published3.RibbonTorsorSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat Pointed

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A ribbon structure is determined by its twist. -/
theorem eq_of_twist_eq {r s : RibbonStructure C} (h : r.twist = s.twist) : r = s := by
  cases r
  cases s
  cases h
  rfl

omit [BraidedCategory C] in
/-- A monoidal automorphism of the identity functor that commutes with duals is its own inverse. -/
theorem comp_self_of_rightAdjointMate {ψ : 𝟭 C ≅ 𝟭 C} (h1 : ψ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C))
    (hψ : ∀ X Y : C, ψ.hom.app (X ⊗ Y) = ψ.hom.app X ⊗ₘ ψ.hom.app Y)
    (hd : ∀ X : C, (ψ.hom.app X)ᘁ = ψ.hom.app (Xᘁ : C)) : ψ ≪≫ ψ = Iso.refl (𝟭 C) := by
  have key : ∀ (X : C) (f : X ⟶ X) (g : (Xᘁ : C) ⟶ Xᘁ), fᘁ = g →
      (g ⊗ₘ f) ≫ ε_ X (Xᘁ : C) = ε_ X (Xᘁ : C) → f ≫ f = 𝟙 X := fun X f g hf h => by
    refine Pivotal.eq_of_whiskerLeft_comp_evaluation_eq (X := (Xᘁ : C)) ?_
    rw [tensorHom_def', Category.assoc, ← hf, rightAdjointMate_comp_evaluation] at h
    rw [whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  ext X
  refine key X _ _ (hd X) ?_
  have h := ψ.hom.naturality (ε_ X (Xᘁ : C))
  change ε_ X (Xᘁ : C) ≫ ψ.hom.app (𝟙_ C) = ψ.hom.app ((Xᘁ : C) ⊗ X) ≫ ε_ X (Xᘁ : C) at h
  rw [← hψ, ← h, h1]
  exact Category.comp_id _

/-- Two ribbon structures `r` and `s` differ by exactly one monoidal automorphism of order at most
two. -/
theorem exists_unique_change (r s : RibbonStructure C) :
    ∃! ψ : 𝟭 C ≅ 𝟭 C, ∃ hψ h₂, ribbonStructureMul r ψ hψ h₂ = s := by
  have hr : ∀ ψ : 𝟭 C ≅ 𝟭 C, ψ = s.twist ≪≫ r.twist.symm ↔ ψ ≪≫ r.twist = s.twist := fun ψ => by
    constructor
    · rintro rfl
      rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
    · rintro h
      rw [← h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  set ψ := s.twist ≪≫ r.twist.symm with hψdef
  have e : ∀ X : C,
      (ψ.hom.app X : X ⟶ X) ≫ (r.twist.hom.app X : X ⟶ X) = s.twist.hom.app X := fun X =>
    congrArg (fun φ : 𝟭 C ≅ 𝟭 C => φ.hom.app X) ((hr ψ).1 rfl)
  have hψ : ∀ X Y : C, ψ.hom.app (X ⊗ Y) = ψ.hom.app X ⊗ₘ ψ.hom.app Y := fun X Y => by
    refine (cancel_mono (r.twist.hom.app (X ⊗ Y) : X ⊗ Y ⟶ X ⊗ Y)).1 ((e (X ⊗ Y)).trans ?_)
    have h := s.isRibbon.1 X Y
    rw [h, ← e X, ← e Y]
    refine Eq.trans ?_
      (congrArg (fun t => (ψ.hom.app X ⊗ₘ ψ.hom.app Y) ≫ t) (r.isRibbon.1 X Y)).symm
    rw [← tensorHom_comp_tensorHom]
    have h : ∀ (X Y : C) {Z : C} (g : Y ⊗ X ⟶ Z),
        ((ψ.hom.app X : X ⟶ X) ⊗ₘ (ψ.hom.app Y : Y ⟶ Y)) ≫ (β_ X Y).hom ≫ g =
          (β_ X Y).hom ≫ ((ψ.hom.app Y : Y ⟶ Y) ⊗ₘ (ψ.hom.app X : X ⟶ X)) ≫ g :=
      fun X Y _ g => BraidedCategory.braiding_naturality_assoc _ _ g
    exact ((h X Y _).trans (congrArg _ (h Y X _))).symm
  refine ⟨ψ, ⟨hψ, ?_, eq_of_twist_eq ((hr _).1 rfl)⟩, ?_⟩
  · refine comp_self_of_rightAdjointMate ?_ hψ fun X => ?_
    · have h := e (𝟙_ C)
      rw [r.isRibbon.1.app_unit, s.isRibbon.1.app_unit] at h
      exact (Category.comp_id _).symm.trans h
    · have h := comp_rightAdjointMate (f := (ψ.hom.app X : X ⟶ X))
        (g := (r.twist.hom.app X : X ⟶ X))
      rw [e X] at h
      have h' : r.twist.hom.app (Xᘁ : C) ≫ ψ.hom.app (Xᘁ : C) = s.twist.hom.app (Xᘁ : C) :=
        (ψ.hom.naturality (r.twist.hom.app (Xᘁ : C) : (Xᘁ : C) ⟶ Xᘁ)).trans (e (Xᘁ : C))
      have h1 : r.twist.hom.app (Xᘁ : C) ≫ (ψ.hom.app X : X ⟶ X)ᘁ = s.twist.hom.app (Xᘁ : C) :=
        (congrArg (· ≫ (ψ.hom.app X : X ⟶ X)ᘁ) (r.isRibbon.2 X)).symm.trans
          (h.symm.trans (s.isRibbon.2 X))
      exact (cancel_epi (r.twist.hom.app (Xᘁ : C) : (Xᘁ : C) ⟶ Xᘁ)).1 (h1.trans h'.symm)
  · rintro ψ ⟨_, _, h⟩
    exact (hr ψ).2 (congrArg RibbonStructure.twist h)

/-- The change by the identity automorphism changes nothing. -/
theorem change_refl (r : RibbonStructure C)
    (hψ : ∀ X Y : C, (Iso.refl (𝟭 C)).hom.app (X ⊗ Y) =
      (Iso.refl (𝟭 C)).hom.app X ⊗ₘ (Iso.refl (𝟭 C)).hom.app Y)
    (h₂ : Iso.refl (𝟭 C) ≪≫ Iso.refl (𝟭 C) = Iso.refl (𝟭 C)) :
    ribbonStructureMul r (Iso.refl (𝟭 C)) hψ h₂ = r :=
  eq_of_twist_eq (Iso.refl_trans _)

/-- The changes by `ψ` and then by `φ` are the change by `ψ ∘ φ`. -/
theorem change_change (r : RibbonStructure C) {ψ φ : 𝟭 C ≅ 𝟭 C}
    (hψ : ∀ X Y : C, ψ.hom.app (X ⊗ Y) = ψ.hom.app X ⊗ₘ ψ.hom.app Y)
    (h₂ : ψ ≪≫ ψ = Iso.refl (𝟭 C))
    (hφ : ∀ X Y : C, φ.hom.app (X ⊗ Y) = φ.hom.app X ⊗ₘ φ.hom.app Y)
    (h₂' : φ ≪≫ φ = Iso.refl (𝟭 C)) :
    ∃ h h', ribbonStructureMul (ribbonStructureMul r ψ hψ h₂) φ hφ h₂' =
      ribbonStructureMul r (φ ≪≫ ψ) h h' := by
  have hc : φ ≪≫ ψ = ψ ≪≫ φ := by
    ext X
    exact (φ.hom.naturality (ψ.hom.app X : X ⟶ X)).symm
  refine ⟨fun X Y => ?_, ?_, eq_of_twist_eq (Iso.trans_assoc _ _ _).symm⟩
  · refine (congr (congrArg (· ≫ ·) (hφ X Y)) (hψ X Y)).trans ?_
    exact tensorHom_comp_tensorHom _ _ _ _
  · rw [Iso.trans_assoc, ← Iso.trans_assoc ψ, ← hc, Iso.trans_assoc φ ψ, h₂, Iso.trans_refl, h₂']

end General

section SuperLines

/-- The parity automorphism of the two super lines, `1` on the even line and `-1` on the odd one,
exchanges the ribbon structure with the parity twist and the one with the trivial twist. -/
theorem change_superLines (k : Type) [Field k] :
    ∃ hψ h₂, ∀ r : RibbonStructure (Pointed (superBicharacter k)),
      r.twist = quadraticTwist (superBicharacter k) →
        (ribbonStructureMul r (quadraticTwist (superBicharacter k)) hψ h₂).twist = Iso.refl _ ∧
        scalar (r.twist.hom.app ⟨1⟩) = -1 := by
  have h₂ : quadraticTwist (superBicharacter k) ≪≫ quadraticTwist (superBicharacter k) =
      Iso.refl (𝟭 (Pointed (superBicharacter k))) := by
    refine Iso.ext (NatTrans.ext (funext fun X => hom_ext (x := X) (y := X) ?_))
    have h : ∀ x : ZMod 2, superSign x x * superSign x x = 1 := by decide
    have h' := congrArg (fun u : ℤˣ => ((u : ℤ) : k)) (h X.deg)
    simp only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] at h'
    exact h'
  refine ⟨fun X Y => ?_, h₂, fun r h => ⟨?_, ?_⟩⟩
  · refine hom_ext (x := X ⊗ Y) (y := X ⊗ Y) ?_
    have h : ∀ x y : ZMod 2, superSign (x + y) (x + y) = superSign x x * superSign y y := by decide
    have h' := congrArg (fun u : ℤˣ => ((u : ℤ) : k)) (h X.deg Y.deg)
    simp only [Units.val_mul, Int.cast_mul] at h'
    exact h'
  · exact (congrArg (quadraticTwist (superBicharacter k) ≪≫ ·) h).trans h₂
  · rw [h]
    exact (congrArg (fun u : ℤˣ => ((u : ℤ) : k)) (by decide : superSign 1 1 = -1)).trans (by simp)

/-- The order of `ψ` matters: a ribbon structure composed with a monoidal automorphism of order
three need not be a ribbon structure. -/
theorem not_isRibbon_of_order_three :
    ∃ (r : RibbonStructure (Pointed bicharThree))
      (ψ : 𝟭 (Pointed bicharThree) ≅ 𝟭 (Pointed bicharThree)),
      (∀ X Y, ψ.hom.app (X ⊗ Y) = ψ.hom.app X ⊗ₘ ψ.hom.app Y) ∧
        ψ ≪≫ ψ ≪≫ ψ = Iso.refl _ ∧ ¬ IsRibbon (ψ ≪≫ r.twist) := by
  refine ⟨⟨quadraticTwist bicharThree, isRibbon_quadraticTwist bicharThree⟩,
    autOfUnits fun x => cubeRootSeven ^ x.val, ?_, ?_, ?_⟩
  · rintro ⟨x⟩ ⟨y⟩
    exact hom_ext (x := ⟨x + y⟩) (y := ⟨x + y⟩) (by revert x y; decide)
  · refine Iso.ext (NatTrans.ext (funext fun ⟨x⟩ => hom_ext (x := ⟨x⟩) (y := ⟨x⟩) ?_))
    revert x
    decide
  · intro h
    have h' := congrArg scalar (h.2 ⟨1⟩)
    revert h'
    decide

end SuperLines

end Published3.RibbonTorsorSanity
