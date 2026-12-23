import Canon.CategoryTheory.Monoidal.Center.Modularization
import Canon.CategoryTheory.Monoidal.Center.Modularization.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RepresentationTheory.FDRep

noncomputable section

open CategoryTheory MonoidalCategory Limits Multiplicative

namespace QT.Witnesses.CategoryTheory.Monoidal.Center.Modularization

/-- Left duals of `Rep_ℚ(ℤ/2)` through the symmetric braiding: `ᘁX = Xᘁ` (the library's
convention for `FDRep`, `BraidedCategory.leftRigidCategoryOfRightRigidCategory`). -/
@[instance_reducible]
def leftRigidRepZModTwo : LeftRigidCategory (FDRep ℚ (Multiplicative (ZMod 2))) :=
  BraidedCategory.leftRigidCategoryOfRightRigidCategory

attribute [local instance] leftRigidRepZModTwo

/-- The *trivial-isotypic* objects of `Rep_ℚ(ℤ/2)`: the representations on which every group
element acts as the identity — the full subcategory `Vec_ℚ ⊂ Rep_ℚ(ℤ/2)` of multiples of the
trivial line, Müger's `Γ' = {𝟙} ⊂ Γ = {𝟙, ℚ_-}`. -/
def trivialIsotypic : ObjectProperty (FDRep ℚ (Multiplicative (ZMod 2))) :=
  fun X => ∀ g : Multiplicative (ZMod 2), Action.ρ X g = 𝟙 X.V

/-- A retract of a trivial representation is trivial, `ρ_X(g) = r ∘ ρ_Y(g) ∘ i`. -/
theorem trivialIsotypic_of_retract {X Y : FDRep ℚ (Multiplicative (ZMod 2))} (r : Retract X Y)
    (hY : trivialIsotypic Y) : trivialIsotypic X := fun g =>
  calc Action.ρ X g = Action.ρ X g ≫ (r.i ≫ r.r).hom := by
        rw [r.retract, Action.id_hom, Category.comp_id]
    _ = (Action.ρ X g ≫ r.i.hom) ≫ r.r.hom := by rw [Action.comp_hom, Category.assoc]
    _ = (r.i.hom ≫ Action.ρ Y g) ≫ r.r.hom := by rw [r.i.comm]
    _ = r.i.hom ≫ r.r.hom := by rw [hY g, Category.comp_id]
    _ = 𝟙 X.V := by rw [← Action.comp_hom, r.retract, Action.id_hom]

/-- The direct sum of two trivial representations is trivial (`biprod.total`: the action
of `g` on `X ⊞ Y` is `inl ∘ ρ_X(g) ∘ fst + inr ∘ ρ_Y(g) ∘ snd`). -/
theorem trivialIsotypic_biprod {X Y : FDRep ℚ (Multiplicative (ZMod 2))}
    [HasBinaryBiproduct X Y] (hX : trivialIsotypic X) (hY : trivialIsotypic Y) :
    trivialIsotypic (X ⊞ Y) := fun g =>
  calc Action.ρ (X ⊞ Y) g
      = Action.ρ (X ⊞ Y) g ≫ ((biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.inl +
          (biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.inr).hom := by
        rw [biprod.total, Action.id_hom, Category.comp_id]
    _ = (Action.ρ (X ⊞ Y) g ≫ (biprod.fst : X ⊞ Y ⟶ X).hom) ≫ (biprod.inl : X ⟶ X ⊞ Y).hom +
          (Action.ρ (X ⊞ Y) g ≫ (biprod.snd : X ⊞ Y ⟶ Y).hom) ≫ (biprod.inr : Y ⟶ X ⊞ Y).hom := by
        simp only [Action.add_hom, Action.comp_hom, Preadditive.comp_add, Category.assoc]
    _ = ((biprod.fst : X ⊞ Y ⟶ X).hom ≫ Action.ρ X g) ≫ (biprod.inl : X ⟶ X ⊞ Y).hom +
          ((biprod.snd : X ⊞ Y ⟶ Y).hom ≫ Action.ρ Y g) ≫ (biprod.inr : Y ⟶ X ⊞ Y).hom := by
        rw [(biprod.fst : X ⊞ Y ⟶ X).comm, (biprod.snd : X ⊞ Y ⟶ Y).comm]
    _ = (biprod.fst : X ⊞ Y ⟶ X).hom ≫ (biprod.inl : X ⟶ X ⊞ Y).hom +
          (biprod.snd : X ⊞ Y ⟶ Y).hom ≫ (biprod.inr : Y ⟶ X ⊞ Y).hom := by
        rw [hX g, hY g, Category.comp_id, Category.comp_id]
    _ = (𝟙 (X ⊞ Y) : X ⊞ Y ⟶ X ⊞ Y).hom := by
        rw [← biprod.total, Action.add_hom, Action.comp_hom, Action.comp_hom]
    _ = 𝟙 (X ⊞ Y).V := Action.id_hom _

/-- The tensor product of two trivial representations is trivial,
`ρ_{X ⊗ Y}(g) = ρ_X(g) ⊗ ρ_Y(g) = id ⊗ id`. -/
theorem trivialIsotypic_tensor {X Y : FDRep ℚ (Multiplicative (ZMod 2))}
    (hX : trivialIsotypic X) (hY : trivialIsotypic Y) : trivialIsotypic (X ⊗ Y) := fun g => by
  show Action.ρ X g ⊗ₘ Action.ρ Y g = 𝟙 (X.V ⊗ Y.V)
  rw [hX g, hY g, MonoidalCategory.id_tensorHom_id]

/-- The dual of a trivial representation is trivial, `ρ_{Xᘁ}(g) = ρ_X(g⁻¹)ᘁ = idᘁ = id`. -/
theorem trivialIsotypic_leftDual {X : FDRep ℚ (Multiplicative (ZMod 2))}
    (hX : trivialIsotypic X) : trivialIsotypic (ᘁX : FDRep ℚ (Multiplicative (ZMod 2))) :=
  fun g => by
    show Action.ρ (Xᘁ : FDRep ℚ (Multiplicative (ZMod 2))) g = 𝟙 _
    exact (Action.rightDual_ρ X g).trans (by rw [hX]; exact rightAdjointMate_id)

/-- Every element of `ℤ/2` is `1` or the generator. -/
theorem zmodTwo_cases (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = ofAdd 1 := by
  obtain ⟨b, rfl⟩ : ∃ b : ZMod 2, ofAdd b = a := ⟨toAdd a, rfl⟩
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The generator of `ℤ/2` is not the identity. -/
theorem zmodTwo_gen_ne_one : (ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide

/-- The generator of `ℤ/2` squares to the identity. -/
theorem zmodTwo_gen_mul_gen : (ofAdd 1 : Multiplicative (ZMod 2)) * ofAdd 1 = 1 := by decide

/-- The sign representation of `ℤ/2` on `ℚ`: the generator acts by `-1`. -/
def signRep : Representation ℚ (Multiplicative (ZMod 2)) ℚ where
  toFun a := if a = 1 then LinearMap.id else -LinearMap.id
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
      ext <;> simp [zmodTwo_gen_mul_gen]

/-- The sign line `ℚ_-` of `ℤ/2`, the non-trivial simple object of `Rep_ℚ(ℤ/2)`. -/
abbrev signRepZModTwo : FDRep ℚ (Multiplicative (ZMod 2)) := FDRep.of signRep

/-- The generator acts on the sign line by `-1`. -/
theorem signRep_gen : signRep (ofAdd 1) = -LinearMap.id := by
  simp only [signRep, MonoidHom.coe_mk, OneHom.coe_mk, if_neg zmodTwo_gen_ne_one]

/-- The generator acts on the sign line, as a morphism of `Vec_ℚ`, by `-𝟙`. -/
theorem signRepZModTwo_ρ_gen : Action.ρ signRepZModTwo (ofAdd 1) = -𝟙 signRepZModTwo.V :=
  FGModuleCat.hom_ext signRep_gen

/-- The trivial line `𝟙` is trivial-isotypic — the subcategory is not `⊥`. -/
theorem trivialIsotypic_tensorUnit :
    trivialIsotypic (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))) :=
  fun _ => rfl

/-- Test (proper subcategory): the sign line `ℚ_-` is not trivial-isotypic — its generator
acts by `-1 ≠ 1`. So `trivialIsotypic` omits one of the two simple objects of `Rep_ℚ(ℤ/2)`. -/
theorem not_trivialIsotypic_signRepZModTwo : ¬ trivialIsotypic signRepZModTwo := fun h => by
  have h0 : Action.ρ signRepZModTwo (ofAdd 1) = 𝟙 signRepZModTwo.V := h (ofAdd 1)
  have h1 : -𝟙 signRepZModTwo.V = 𝟙 signRepZModTwo.V := signRepZModTwo_ρ_gen.symm.trans h0
  have h2 : (2 : ℚ) • 𝟙 signRepZModTwo.V = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  have h3 : 𝟙 signRepZModTwo.V = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  exact one_ne_zero (α := ℚ) (congrArg (fun f => f.hom.hom (1 : ℚ)) h3)

/-- The trivial-isotypic objects of the rank-two category `Rep_ℚ(ℤ/2)` form a semisimple tensor
subcategory. They are closed under retracts (`trivialIsotypic_of_retract`), direct sums
(`trivialIsotypic_biprod`), tensor products (`trivialIsotypic_tensor`) and left duals
(`trivialIsotypic_leftDual`). It is a proper, non-zero subcategory: `𝟙 ∈ Γ'` and `ℚ_- ∉ Γ'`.

Compare Müger, On the structure of modular categories, §2.1. There the semisimple tensor
subcategories of `C` are the subsets `Γ' ⊂ Γ` closed under duals and fusion. Here
`Γ' = {𝟙} ⊂ Γ = {𝟙, ℚ_-}`. -/
theorem semisimpleTensor_trivialIsotypic : trivialIsotypic.IsSemisimpleTensorSubcategory where
  isStableUnderRetracts := ⟨fun r hY => trivialIsotypic_of_retract r hY⟩
  prop_biprod hX hY := trivialIsotypic_biprod hX hY
  prop_tensor hX hY := trivialIsotypic_tensor hX hY
  prop_leftDual hX := trivialIsotypic_leftDual hX

/-- Second model: the whole of `Rep_ℚ(ℤ/2)` is a semisimple tensor subcategory of itself
(Müger's `Γ' = Γ = {𝟙, ℚ_-}`, rank two). -/
theorem semisimpleTensor_top :
    (⊤ : ObjectProperty (FDRep ℚ (Multiplicative (ZMod 2)))).IsSemisimpleTensorSubcategory where
  isStableUnderRetracts := inferInstance
  prop_biprod _ _ := trivial
  prop_tensor _ _ := trivial
  prop_leftDual _ := trivial

end QT.Witnesses.CategoryTheory.Monoidal.Center.Modularization
