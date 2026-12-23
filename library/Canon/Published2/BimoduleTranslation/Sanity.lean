import Canon.Published2.BimoduleTranslation
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for right translations of a bimodule category
-/

namespace Published2.BimoduleTranslation.Tests

open CategoryTheory MonoidalCategory Functor.OplaxLeftLinear

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] moduleStructure

section General

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [TensorCat.BimoduleCategory C D M]

/-- A morphism `h : d ⟶ d'` gives a morphism of module functors from the translation by `d` to the
translation by `d'`. -/
theorem δₗ_naturality {d d' : D} (h : d ⟶ d') (c : C) (m : M) :
    δₗ (MonoidalRightAction.actionRight M d) c m ≫ c ⊴ₗ (m ⊴ᵣ h) =
      (c ⊙ₗ m) ⊴ᵣ h ≫ δₗ (MonoidalRightAction.actionRight M d') c m :=
  (by simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h :
    (c ⊙ₗ m) ⊴ᵣ h ≫ (TensorCat.BimoduleCategory.middleAssocIso c m d').hom =
      (TensorCat.BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (m ⊴ᵣ h)).symm

/-- The isomorphisms `m ⊙ᵣ 𝟙 ≅ m` are an isomorphism of module functors from the translation by
the unit object to the identity functor. -/
theorem δₗ_unit (c : C) (m : M) :
    δₗ (MonoidalRightAction.actionRight M (𝟙_ D)) c m ≫ c ⊴ₗ (ρᵣ m).hom = (ρᵣ (c ⊙ₗ m)).hom :=
  TensorCat.BimoduleCategory.triangle_right c m

/-- The isomorphisms `m ⊙ᵣ (d ⊗ d') ≅ (m ⊙ᵣ d) ⊙ᵣ d'` are an isomorphism of module functors from the
translation by `d ⊗ d'` to the translation by `d` followed by the translation by `d'`. -/
theorem δₗ_tensor (c : C) (m : M) (d d' : D) :
    δₗ (MonoidalRightAction.actionRight M (d ⊗ d')) c m ≫ c ⊴ₗ (αᵣ m d d').hom =
      (αᵣ (c ⊙ₗ m) d d').hom ≫ δₗ (MonoidalRightAction.actionRight M d) c m ⊵ᵣ d' ≫
        δₗ (MonoidalRightAction.actionRight M d') c (m ⊙ᵣ d) :=
  TensorCat.BimoduleCategory.pentagon_right c m d d'

/-- On a monoidal category that acts on itself from both sides, the module structure of the
functor `x ↦ x ⊗ d` is given by the associator. -/
theorem δₗ_regular (c x d : C) :
    δₗ (MonoidalRightAction.actionRight C d) c x = (α_ c x d).hom :=
  rfl

end General

section Bicharacter

/-- The trivial action of a monoidal category from the left. -/
@[instance_reducible]
def trivialLeft (C M : Type) [SmallCategory C] [MonoidalCategory C] [SmallCategory M] :
    MonoidalLeftAction C M where
  actionObj _ m := m
  actionHomLeft _ m := 𝟙 m
  actionHomRight _ _ _ g := g
  actionAssocIso _ _ m := Iso.refl m
  actionUnitIso m := Iso.refl m

/-- The trivial action of a monoidal category from the right. -/
@[instance_reducible]
def trivialRight (D M : Type) [SmallCategory D] [MonoidalCategory D] [SmallCategory M] :
    MonoidalRightAction D M where
  actionObj m _ := m
  actionHomLeft g _ := g
  actionHomRight m _ _ _ := 𝟙 m
  actionAssocIso m _ _ := Iso.refl m
  actionUnitIso m := Iso.refl m

attribute [local instance] trivialLeft trivialRight

variable {G H A : Type} [Monoid G] [Monoid H] [CommGroup A] (χ : G →* H →* A)

/-- A bicharacter `χ : G × H → A` makes the category with one object and the automorphism group `A`
a bimodule category over the discrete monoidal categories `G` and `H`: both actions are trivial, and
the middle associativity constraint is `χ`. -/
@[instance_reducible]
def bicharacter : TensorCat.BimoduleCategory (Discrete G) (Discrete H) (SingleObj A) where
  middleAssocIso c m d :=
    { hom := (χ c.as d.as : A)
      inv := ((χ c.as d.as)⁻¹ : A)
      hom_inv_id := inv_mul_cancel (χ c.as d.as)
      inv_hom_id := mul_inv_cancel (χ c.as d.as) }
  middleAssocIso_hom_naturality {c c' m m' d d'} f g h := by
    obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
    obtain rfl := Discrete.ext (Discrete.eq_of_hom h)
    have h₁ : (f ⊙ₗₘ g) ⊙ᵣₘ h = g := (Category.comp_id _).trans (Category.id_comp g)
    have h₂ : f ⊙ₗₘ (g ⊙ᵣₘ h) = g := (Category.id_comp _).trans (Category.comp_id g)
    exact (congrArg (· ≫ _) h₁).trans ((mul_comm (χ c.as d.as) g).trans (congrArg (_ ≫ ·) h₂).symm)
  pentagon_left c c' m d := by
    change χ c'.as d.as * χ c.as d.as * 1 = 1 * χ (c.as * c'.as) d.as
    simp [mul_comm]
  pentagon_right c m d d' := by
    change 1 * χ c.as (d.as * d'.as) = χ c.as d'.as * χ c.as d.as * 1
    simp [mul_comm]
  triangle_left m d := by
    change 1 * χ 1 d.as = 1
    simp
  triangle_right c m := by
    change 1 * χ c.as 1 = 1
    simp

/-- For a bicharacter `χ`, the translation by `h` is the identity functor, with the module
structure `χ(-, h)`. It is isomorphic to the identity functor with its identity module structure
only if `χ(-, h)` is trivial. -/
theorem exists_iso_id_iff (h : H) :
    letI := bicharacter χ
    (∃ η : MonoidalRightAction.actionRight (SingleObj A) (Discrete.mk h) ≅ 𝟭 (SingleObj A),
      ∀ (g : Discrete G) (m : SingleObj A),
        δₗ (MonoidalRightAction.actionRight (SingleObj A) (Discrete.mk h)) g m ≫ g ⊴ₗ η.hom.app m =
          η.hom.app (g ⊙ₗ m)) ↔ ∀ g : G, χ g h = 1 := by
  refine ⟨fun ⟨η, hη⟩ g => ?_, fun hχ => ⟨NatIso.ofComponents (fun m => Iso.refl m) fun f => ?_,
    fun g m => ?_⟩⟩
  · exact mul_eq_left.1 (hη (Discrete.mk g) (SingleObj.star A))
  · exact (Category.comp_id f).trans (Category.id_comp f).symm
  · exact (one_mul (χ g.as h)).trans (hχ g.as)

end Bicharacter

end Published2.BimoduleTranslation.Tests
