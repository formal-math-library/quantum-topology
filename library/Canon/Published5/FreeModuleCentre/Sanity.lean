/-
Tests of the free module functor as a central functor.
-/
import Canon.Published5.FreeModuleCentre
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.TensorCat.ToricRep
import Canon.TensorCat.Condensable

/-!
# Tests of the free module functor as a central functor

Forgetting the half-braidings gives the free module functor, and the half-braidings are induced by
the braiding.  The tensor product used is opposite to the one of `TensorCat.RightMod.monoidal`.  The
connected étale algebras of braided fusion categories are covered (`exists_centralFunctor`).

The example is the toric code with the algebra `A = 𝟙 ⊕ e`: the free modules on `e` and on the unit
object are isomorphic, and their half-braidings differ.
-/

namespace Published5

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj TensorCat TensorCat.RightMod
open scoped TensorProduct

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {A : C} [MonObj A] [IsCommMonObj A]

attribute [local instance] minusMonoidal

variable (A) in
/-- Forgetting the half-braidings gives the free module functor. -/
theorem freeCentralFunctor_comp_forget :
    (freeCentralFunctor A).toCenter ⋙ Center.forget (RightMod A) = freeModule A :=
  rfl

/-- The functor to the right modules is linear, as `C` is. -/
theorem freeCentralFunctor_linear (k : Type*) [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] :
    Functor.Linear k ((freeCentralFunctor A).toCenter ⋙ Center.forget (RightMod A)) where
  map_smul f r := RightMod.hom_ext (MonoidalLinear.smul_whiskerRight r f A)

instance epi_minusπ (M N : RightMod A) : Epi (minusπ M N) :=
  @epi_tensorπ C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M N

/-- In `M ⊗_A N` the algebra acts on `N` from the left through the inverse braiding. -/
theorem minusπ_condition (M N : RightMod A) :
    M.act ▷ N.X ≫ minusπ M N =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ N.X A).inv ≫ N.act) ≫ minusπ M N :=
  @tensorπ_condition C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M N

/-- The algebra acts on a module from the left through the inverse braiding. -/
theorem minusπ_leftUnitor (M : RightMod A) :
    minusπ (𝟙_ (RightMod A)) M ≫ (λ_ M).hom.1 = (β_ M.X A).inv ≫ M.act :=
  @tensorπ_leftUnitor C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M

/-- The algebra acts on `M ⊗_A N` through `N`. -/
@[reassoc]
theorem minusπ_act (M N : RightMod A) :
    minusπ M N ▷ A ≫ (M ⊗ N).act = (α_ M.X N.X A).hom ≫ M.X ◁ N.act ≫ minusπ M N :=
  @tensorπ_act C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M N

/-- The tensor product over `A` of the free module on `X` and a module `M` is `X ⊗ M`. -/
theorem isIso_minusπ_free (X : C) (M : RightMod A) :
    IsIso (((ρ_ X).inv ≫ X ◁ η[A]) ▷ M.X ≫ minusπ (free A X) M) :=
  @isIso_leftGen C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ X M

/-- The tensor product over `A` of a module `M` and the free module on `X` is `M ⊗ X`. -/
theorem isIso_minusπ_free_right (M : RightMod A) (X : C) :
    IsIso (M.X ◁ ((ρ_ X).inv ≫ X ◁ η[A]) ≫ minusπ M (free A X)) :=
  @isIso_rightGen C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M X

/-- The half-braiding of the free module on `X` at a module `M` is the braiding `c_{X,M}`, read on
`X ⊗ M` and `M ⊗ X`. -/
theorem freeCentralFunctor_halfBraiding (X : C) (M : RightMod A) :
    ((ρ_ X).inv ≫ X ◁ η[A]) ▷ M.X ≫ minusπ (free A X) M ≫
        (((freeCentralFunctor A).toCenter.obj X).2.β M).hom.1 =
      (β_ X M.X).hom ≫ M.X ◁ ((ρ_ X).inv ≫ X ◁ η[A]) ≫ minusπ M (free A X) :=
  (Category.assoc _ _ _).symm.trans
    (@leftGen_freeBraiding C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ X M)

/-! ### The opposite tensor product -/

/-- The inverse braiding carries the relations of `M ⊗_A N` to the relations of the tensor product
of `N` and `M` for the other left action. -/
theorem braiding_inv_condition (M N : RightMod A) :
    M.act ▷ N.X ≫ (β_ N.X M.X).inv ≫ tensorπ N M =
      (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ N.X A).inv ≫ N.act) ≫ (β_ N.X M.X).inv ≫ tensorπ N M := by
  rw [BraidedCategory.braiding_inv_naturality_left_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, BraidedCategory.braiding_inv_naturality_right_assoc, tensorπ_condition,
    BraidedCategory.braiding_tensor_right_inv, BraidedCategory.braiding_tensor_left_inv]
  simp

/-- The morphism from `M ⊗_A N` to the tensor product of `N` and `M` for the other left action that
is given by the inverse braiding. -/
noncomputable def minusHom (M N : RightMod A) : (M ⊗ N).X ⟶ (RightMod.tensor N M).X :=
  @tensorDesc C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M N _
    ((β_ N.X M.X).inv ≫ tensorπ N M) (braiding_inv_condition M N)

/-- The morphism `minusHom` on `M ⊗ N`. -/
@[reassoc]
theorem minusπ_minusHom (M N : RightMod A) :
    minusπ M N ≫ minusHom M N = (β_ N.X M.X).inv ≫ tensorπ N M :=
  @tensorπ_desc C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M N _ _
    (braiding_inv_condition M N)

/-- The morphism to `M ⊗_A N` from the tensor product of `N` and `M` for the other left action that
is given by the braiding. -/
noncomputable def minusInv (M N : RightMod A) : (RightMod.tensor N M).X ⟶ (M ⊗ N).X :=
  tensorDesc (M := N) (N := M) ((β_ N.X M.X).hom ≫ minusπ M N)
    (@braiding_inv_condition C _ _ (reverseBraiding C) _ _ _ A _ (isCommMonObj_reverseBraiding A)
      N M)

/-- The morphism `minusInv` on `N ⊗ M`. -/
@[reassoc]
theorem tensorπ_minusInv (M N : RightMod A) :
    tensorπ N M ≫ minusInv M N = (β_ N.X M.X).hom ≫ minusπ M N :=
  tensorπ_desc (M := N) (N := M) _ _

/-- The morphism `minusHom` is a map of modules. -/
theorem minusHom_act (M N : RightMod A) :
    (M ⊗ N).act ≫ minusHom M N = minusHom M N ▷ A ≫ (RightMod.tensor N M).act := by
  have : Epi (minusπ M N ▷ A) :=
    inferInstanceAs (Epi ((tensorRight A).map (coequalizer.π _ _)))
  have h : tensorπ N M ▷ A ≫ (RightMod.tensor N M).act =
      (α_ N.X M.X A).hom ≫ N.X ◁ M.act ≫ tensorπ N M := tensorπ_act N M
  rw [← cancel_epi (minusπ M N ▷ A), ← comp_whiskerRight_assoc, minusπ_minusHom,
    minusπ_act_assoc, minusπ_minusHom, comp_whiskerRight, Category.assoc, h,
    BraidedCategory.braiding_inv_naturality_right_assoc, tensorπ_condition,
    BraidedCategory.braiding_tensor_left_inv]
  simp

/-- The tensor product `M ⊗_A N` is opposite to the one of `TensorCat.RightMod.monoidal`, for which
the algebra acts from the left through the braiding. -/
theorem nonempty_tensor_iso (M N : RightMod A) : Nonempty (M ⊗ N ≅ RightMod.tensor N M) := by
  refine ⟨isoMk ⟨minusHom M N, minusInv M N, ?_, ?_⟩ (minusHom_act M N)⟩
  · rw [← cancel_epi (minusπ M N), minusπ_minusHom_assoc, tensorπ_minusInv]
    simp
  · rw [← cancel_epi (tensorπ N M), tensorπ_minusInv_assoc, minusπ_minusHom,
      Iso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm

end General

section Fusion

attribute [local instance] minusMonoidal

/-- The case of the sources: for a connected étale algebra of a braided fusion category the free
module functor is central. -/
theorem exists_centralFunctor (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] (A : C) [MonObj A]
    (hA : IsCondensable k A) :
    ∃ (_ : IsCommMonObj A) (_ : HasCoequalizers C)
      (_ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X))
      (T : BraidedCategory.CentralFunctor C (RightMod A)),
      T.toCenter ⋙ Center.forget (RightMod A) = freeModule A :=
  have := hA.1
  have := IsMultitensor.hasCoequalizers k C
  have hl := IsMultitensor.preservesColimits_tensorLeft k (C := C)
  have hr := IsMultitensor.preservesColimits_tensorRight k (C := C)
  ⟨hA.1, inferInstance, hl, hr, freeCentralFunctor A, rfl⟩

end Fusion

/-! ### The toric code -/

section Toric

open ToricRep

/-- Changing the sign of the second coordinate. -/
def signEquiv : (ℂ × ℂ) ≃ₗ[ℂ] ℂ × ℂ :=
  LinearEquiv.prodCongr (LinearEquiv.refl ℂ ℂ) (LinearEquiv.neg ℂ)

/-- The value of `signEquiv`. -/
theorem signEquiv_apply (x : ℂ × ℂ) : signEquiv x = (x.1, -x.2) :=
  rfl

/-- The representations `e ⊗ A` and `𝟙 ⊗ A` are isomorphic. -/
noncomputable def signIso :
    (Rep.of (scalarRep chi₁ ℂ) ⊗ Rep.of chargeRep : Rep.{0} ℂ (ℤˣ × ℤˣ)) ≅
      𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) ⊗ Rep.of chargeRep :=
  Rep.mkIso (ρ := (scalarRep chi₁ ℂ).tprod chargeRep)
    (σ := (Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ).tprod chargeRep)
    (Representation.Equiv.mk (TensorProduct.congr (LinearEquiv.refl ℂ ℂ) signEquiv) fun g => by
      refine TensorProduct.ext' fun c x => ?_
      change (chi₁ g • c) ⊗ₜ[ℂ] signEquiv (chargeRep g x) = c ⊗ₜ[ℂ] chargeRep g (signEquiv x)
      rw [chargeRep_apply, chargeRep_apply, signEquiv_apply, signEquiv_apply, chi₁_apply]
      rcases Int.units_eq_one_or g.1 with h | h
      · simp [h]
      · simp [h, TensorProduct.neg_tmul, ← TensorProduct.tmul_neg])

/-- The free modules on the electric line and on the unit object over `A = 𝟙 ⊕ e` are isomorphic. -/
theorem nonempty_free_e_iso :
    Nonempty (free chargeAlg e ≅ free chargeAlg (𝟙_ ToricRep)) := by
  refine ⟨isoMk signIso ?_⟩
  change ((α_ (Rep.of (scalarRep chi₁ ℂ)) (Rep.of chargeRep) (Rep.of chargeRep)).hom ≫
      Rep.of (scalarRep chi₁ ℂ) ◁ repMul chargeRep chargeRep chargeRep chargeRep_mul) ≫
        signIso.hom =
    signIso.hom ▷ Rep.of chargeRep ≫
      (α_ (𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ))) (Rep.of chargeRep) (Rep.of chargeRep)).hom ≫
        𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ)) ◁ repMul chargeRep chargeRep chargeRep chargeRep_mul
  ext : 2
  refine TensorProduct.ext_threefold fun c x y => ?_
  change c ⊗ₜ[ℂ] signEquiv (x * y) = c ⊗ₜ[ℂ] (signEquiv x * y)
  congr 1
  ext <;> simp [signEquiv_apply]

/-- A braided functor that does not distinguish `X` from the unit object sends the double braidings
of `X` to identities. -/
theorem map_braiding_comp_braiding {B Z : Type*} [Category B] [MonoidalCategory B]
    [BraidedCategory B] [Category Z] [MonoidalCategory Z] [BraidedCategory Z] (F : B ⥤ Z)
    [F.Braided] {X : B} (i : F.obj X ≅ F.obj (𝟙_ B)) (Y : B) :
    F.map ((β_ X Y).hom ≫ (β_ Y X).hom) = 𝟙 _ := by
  let j := i ≪≫ (Functor.Monoidal.εIso F).symm
  have h : (β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom = 𝟙 _ := by
    rw [← cancel_mono (j.hom ▷ F.obj Y), Category.assoc,
      ← BraidedCategory.braiding_naturality_right, ← BraidedCategory.braiding_naturality_left_assoc]
    simp
  rw [F.map_comp, Functor.map_braiding, Functor.map_braiding]
  simp [reassoc_of% h]

attribute [local instance] minusMonoidal BraidedCategory.CentralFunctor.braided

/-- In the toric code the algebra `𝟙 ⊕ e` acts from the left through the inverse braiding. -/
theorem toric_leftUnitor (M : RightMod chargeAlg) :
    minusπ (𝟙_ (RightMod chargeAlg)) M ≫ (λ_ M).hom.1 = (β_ M.X chargeAlg).inv ≫ M.act :=
  minusπ_leftUnitor M

/-- The images of the electric line and of the unit object in the Drinfeld centre are not
isomorphic: the free module on the magnetic line tells them apart. -/
theorem isEmpty_center_e_iso :
    IsEmpty ((freeCentralFunctor chargeAlg).toCenter.obj e ≅
      (freeCentralFunctor chargeAlg).toCenter.obj (𝟙_ ToricRep)) := by
  refine ⟨fun i => ?_⟩
  have h := map_braiding_comp_braiding (freeCentralFunctor chargeAlg).toCenter i m
  rw [braiding_e_m_comp_braiding_m_e] at h
  have h1 : (-𝟙 (e ⊗ m)) ▷ chargeAlg = 𝟙 _ := congrArg (fun f => f.f.1) h
  have h2 : (-((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) ⊗ₜ[ℂ] (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) =
      ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ) :=
    congrArg (fun f : ((Rep.of (scalarRep chi₁ ℂ) ⊗ Rep.of (scalarRep chi₂ ℂ)) ⊗ Rep.of chargeRep :
        Rep.{0} ℂ (ℤˣ × ℤˣ)) ⟶ (Rep.of (scalarRep chi₁ ℂ) ⊗ Rep.of (scalarRep chi₂ ℂ)) ⊗
          Rep.of chargeRep =>
      f.hom (((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ))) h1
  have h3 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ
    TensorProduct.map (LinearMap.mul' ℂ ℂ) (LinearMap.fst ℂ ℂ ℂ)) h2
  norm_num at h3

end Toric

end Published5
