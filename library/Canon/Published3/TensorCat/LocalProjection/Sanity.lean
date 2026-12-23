/-
Tests for the local projector of a free module.
-/
import Canon.Lemmas.Bimod.FreeRetract
import Canon.Lemmas.Pivotal.FullTwist
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Published3.TensorCat.LocalProjection

/-!
# Tests for `Published3.localProjection`

* The local projector is an idempotent morphism of modules.
* Its image is local, and every morphism of modules to a local module factors through it. So the
  image is the largest local quotient of the free module.
* On an object that centralizes the algebra it is the identity.
* In the toric code, with the algebra `𝟙 ⊕ e`, it is the identity on the electric line and zero on
  the magnetic line.
-/

namespace Published3.LocalProjectionSanity

open CategoryTheory MonoidalCategory MonObj TensorCat Pivotal

universe v u

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]
  {s : A ⟶ A ⊗ A} (X : C)

/-- The free module on an object that centralizes the algebra is local already. -/
theorem localProjection_of_centralize (hs : s ≫ μ[A] = 𝟙 A) (h : Centralize X A) :
    localProjection s X = 𝟙 (X ⊗ A) := by
  have h' : (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A) := h
  rw [localProjection, h', id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp, hs, MonoidalCategory.whiskerLeft_id]

/-- The local projector is a morphism of modules. -/
theorem act_localProjection (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) :
    ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ localProjection s X =
      localProjection s X ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] := by
  obtain ⟨w, hw⟩ : ∃ w : X ⊗ A ⟶ X ⊗ A, w = (β_ X A).hom ≫ (β_ A X).hom := ⟨_, rfl⟩
  rw [localProjection, ← hw]
  calc
    _ = (α_ X A A).hom ≫ X ◁ (μ[A] ≫ s) ≫ (α_ X A A).inv ≫ w ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] := by
      simp
    _ = (X ◁ s ≫ (α_ X A A).inv) ▷ A ≫ (α_ (X ⊗ A) A A).hom ≫ ((X ⊗ A) ◁ μ[A] ≫ w ▷ A) ≫
          (α_ X A A).hom ≫ X ◁ μ[A] := by
      rw [← hr]
      monoidal
    _ = (X ◁ s ≫ (α_ X A A).inv ≫ w ▷ A) ▷ A ≫ (α_ (X ⊗ A) A A).hom ≫ (X ⊗ A) ◁ μ[A] ≫
          (α_ X A A).hom ≫ X ◁ μ[A] := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [LocalMod.free_act_mul]
      simp

/-- A morphism of modules out of the free module that is unchanged when a strand `A` is led around
`X` first factors through the local projector. -/
theorem localProjection_comp_of_monodromy (hs : s ≫ μ[A] = 𝟙 A) {Z : C} (b : Z ⊗ A ⟶ Z)
    (f : X ⊗ A ⟶ Z) (hf : ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f = f ▷ A ≫ b)
    (h : (β_ X A).hom ≫ (β_ A X).hom ≫ f = f) : localProjection s X ≫ f = f := by
  calc
    _ = X ◁ s ≫ (α_ X A A).inv ≫ ((β_ X A).hom ≫ (β_ A X).hom ≫ f) ▷ A ≫ b := by
      rw [localProjection, Category.assoc, Category.assoc, Category.assoc, hf]
      simp
    _ = X ◁ s ≫ (α_ X A A).inv ≫ ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f := by
      rw [h, hf]
    _ = f := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hs,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Defining property of the source. A morphism of modules from the free module to a local module
factors through the local projector. -/
theorem localProjection_comp (hs : s ≫ μ[A] = 𝟙 A) (N : LocalMod A) (f : X ⊗ A ⟶ N.X)
    (hf : ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f = f ▷ A ≫ N.act) : localProjection s X ≫ f = f := by
  refine localProjection_comp_of_monodromy X hs N.act f hf ?_
  rw [LocalMod.eq_unit_comp_whiskerRight_act X N.act f hf,
    ← BraidedCategory.braiding_naturality_right_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc, N.act_local]

variable [IsCommMonObj A]

/-- The double braiding of `X ⊗ A` with `A` followed by the action on the free module. -/
theorem monodromy_act : monodromy (X ⊗ A) A ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
    (α_ X A A).hom ≫ X ◁ (β_ A A).hom ≫ (α_ X A A).inv ≫ monodromy X A ▷ A ≫ (α_ X A A).hom ≫
      X ◁ μ[A] := by
  calc
    _ = (α_ X A A).hom ≫ ((α_ X A A).inv ≫ monodromy (X ⊗ A) A ≫ (α_ X A A).hom) ≫ X ◁ μ[A] := by
      simp
    _ = _ := by
      rw [monodromy_tensor_left]
      simp only [Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp, IsCommMonObj.mul_comm]

/-- Leading two strands `A` around `X` one after the other and multiplying them is the same as
leading their product around `X`. -/
theorem monodromy_monodromy_act : monodromy X A ▷ A ≫ monodromy (X ⊗ A) A ≫ (α_ X A A).hom ≫
    X ◁ μ[A] = (α_ X A A).hom ≫ X ◁ μ[A] ≫ monodromy X A := by
  have h : monodromy A A ≫ μ[A] = μ[A] := by
    rw [monodromy, Category.assoc, IsCommMonObj.mul_comm, IsCommMonObj.mul_comm]
  calc
    _ = (monodromy (X ⊗ A) A ≫ monodromy X A ▷ A) ≫ (α_ X A A).hom ≫ X ◁ μ[A] := by
      rw [← Category.assoc, monodromy_naturality_left]
    _ = (α_ X A A).hom ≫ monodromy X (A ⊗ A) ≫ X ◁ (monodromy A A ≫ μ[A]) := by
      rw [← monodromy_tensor_assoc]
      simp
    _ = _ := by
      rw [h, monodromy_naturality_right]

/-- A section of the multiplication that commutes with the left action takes `a` to `p' a ⊗ p''`,
where `p' ⊗ p''` is the image of the unit and `a` is braided past `p''`. -/
theorem unit_section_braiding (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s) :
    (λ_ A).inv ≫ (η[A] ≫ s) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫
      μ[A] ▷ A = s := by
  calc
    _ = (λ_ A).inv ≫ (η[A] ≫ s) ▷ A ≫ (β_ (A ⊗ A) A).hom ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
      rw [BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight (β_ A A).hom, IsCommMonObj.mul_comm]
    _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ s) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
      rw [BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]
      simp
    _ = s := unit_comp_section_mul_left hl

/-- Leading a strand `A` around `X`, multiplying with a second one and leading a third one around
the result is the same as leading the product of the first and the third around `X` and multiplying
with the second. -/
theorem monodromy_act_monodromy_act : (monodromy X A ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A]) ▷ A ≫
    monodromy (X ⊗ A) A ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
    (α_ (X ⊗ A) A A).hom ≫ (X ⊗ A) ◁ (β_ A A).hom ≫ (α_ (X ⊗ A) A A).inv ≫
      ((α_ X A A).hom ≫ X ◁ μ[A] ≫ monodromy X A) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] := by
  have h : ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ A ≫ monodromy (X ⊗ A) A ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      (α_ (X ⊗ A) A A).hom ≫ (X ⊗ A) ◁ (β_ A A).hom ≫ (α_ (X ⊗ A) A A).inv ≫
        (monodromy (X ⊗ A) A ≫ (α_ X A A).hom ≫ X ◁ μ[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] := by
    have h₁ : ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
        ((α_ (X ⊗ A) A A).hom ≫ (X ⊗ A) ◁ μ[A]) ≫ (α_ X A A).hom ≫ X ◁ μ[A] := by
      rw [Category.assoc, LocalMod.free_act_mul, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, monodromy_naturality_left, Category.assoc, h₁, ← Category.assoc,
      monodromy_act]
    simp only [comp_whiskerRight, Category.assoc] at h₁ ⊢
    rw [h₁]
  calc
    _ = monodromy X A ▷ A ▷ A ≫ ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ A ≫ monodromy (X ⊗ A) A ≫
          (α_ X A A).hom ≫ X ◁ μ[A] := by
      rw [comp_whiskerRight, Category.assoc]
    _ = (α_ (X ⊗ A) A A).hom ≫ (X ⊗ A) ◁ (β_ A A).hom ≫ (α_ (X ⊗ A) A A).inv ≫
          (monodromy X A ▷ A ≫ monodromy (X ⊗ A) A ≫ (α_ X A A).hom ≫ X ◁ μ[A]) ▷ A ≫
            (α_ X A A).hom ≫ X ◁ μ[A] := by
      rw [h, associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc, comp_whiskerRight (monodromy X A ▷ A), Category.assoc]
    _ = _ := by
      rw [monodromy_monodromy_act]

/-- The image of the local projector is local: a strand `A` that has been led around `X` first makes
no difference. -/
theorem monodromy_localProjection (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
    (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) :
    (β_ X A).hom ≫ (β_ A X).hom ≫ localProjection s X = localProjection s X := by
  calc
    _ = monodromy X A ≫ (((ρ_ X).inv ≫ X ◁ η[A]) ≫ localProjection s X) ▷ A ≫
          (α_ X A A).hom ≫ X ◁ μ[A] := by
      rw [← LocalMod.eq_unit_comp_whiskerRight_act X _ _ (act_localProjection X hr), monodromy,
        Category.assoc]
    _ = ((ρ_ X).inv ≫ X ◁ (η[A] ≫ s) ≫ (α_ X A A).inv) ▷ A ≫
          (monodromy X A ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A]) ▷ A ≫ monodromy (X ⊗ A) A ≫
            (α_ X A A).hom ≫ X ◁ μ[A] := by
      rw [← Category.assoc, ← monodromy_naturality_left]
      simp [localProjection, monodromy]
    _ = X ◁ ((λ_ A).inv ≫ (η[A] ≫ s) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫
          μ[A] ▷ A) ≫ (α_ X A A).inv ≫ monodromy X A ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] := by
      rw [monodromy_act_monodromy_act]
      generalize monodromy X A = w
      monoidal
    _ = _ := by
      rw [unit_section_braiding hl]
      rfl

/-- Property of the source. The local projector is idempotent. -/
theorem localProjection_comp_self (hs : s ≫ μ[A] = 𝟙 A)
    (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
    (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) :
    localProjection s X ≫ localProjection s X = localProjection s X :=
  localProjection_comp_of_monodromy X hs _ _ (act_localProjection X hr)
    (monodromy_localProjection X hl hr)

end

section ToricCode

open ToricRep

/-- Value on an example. In the toric code the free module on the electric line over the algebra
`𝟙 ⊕ e` is local. -/
theorem localProjection_e :
    localProjection (permSection (MonoidHom.fst ℤˣ ℤˣ)) e = 𝟙 (e ⊗ chargeAlg) :=
  localProjection_of_centralize e (permSection_comp_mul _) braiding_e_chargeAlg

/-- Value on an example. The free module on the magnetic line has no local part. -/
theorem localProjection_m :
    localProjection (permSection (MonoidHom.fst ℤˣ ℤˣ)) m = 0 := by
  have h : permSection (MonoidHom.fst ℤˣ ℤˣ) ≫ charge chargeAlg ▷ chargeAlg ≫ μ[chargeAlg] = 0 := by
    change permSectionRep (MonoidHom.fst ℤˣ ℤˣ) ≫ Rep.applyAsHom (Rep.of chargeRep) (-1, 1) ▷
      Rep.of chargeRep ≫ repMul chargeRep chargeRep chargeRep chargeRep_mul = 0
    ext : 2
    refine LinearMap.ext fun u => ?_
    change (repMul chargeRep chargeRep chargeRep chargeRep_mul).hom
      (TensorProduct.map (chargeRep (-1, 1)) LinearMap.id (diagLin u)) = 0
    rw [diagLin_apply, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      TensorProduct.map_tmul, TensorProduct.map_tmul, repMul_apply, repMul_apply, chargeRep_apply,
      chargeRep_apply]
    simp
  calc
    _ = m ◁ (permSection (MonoidHom.fst ℤˣ ℤˣ) ≫ charge chargeAlg ▷ chargeAlg ≫ μ[chargeAlg]) := by
      rw [localProjection, braiding_m_chargeAlg]
      simp
    _ = 0 := by
      rw [h, MonoidalPreadditive.whiskerLeft_zero]

end ToricCode

end Published3.LocalProjectionSanity
