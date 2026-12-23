import Canon.AlgebraicTopology.FactorizationHomology.HarishChandra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.FactorizationHomology.HarishChandra

section Lu

open HopfAlgebra Coalgebra TensorProduct MonoidAlgebra

/-- The group algebra `ℚ[S₃]` of the symmetric group on three letters. -/
abbrev QS3 : Type := MonoidAlgebra ℚ (Equiv.Perm (Fin 3))

/-- Conjugation `x ↦ g x g⁻¹` by a group element, as a linear endomorphism of `ℚ[S₃]`. -/
def conjEnd (g : Equiv.Perm (Fin 3)) : Module.End ℚ QS3 :=
  LinearMap.mulLeft ℚ (single g (1 : ℚ)) ∘ₗ LinearMap.mulRight ℚ (single g⁻¹ (1 : ℚ))

theorem conjEnd_apply (g : Equiv.Perm (Fin 3)) (x : QS3) :
    conjEnd g x = single g 1 * x * single g⁻¹ 1 := by
  simp [conjEnd, mul_assoc]

theorem single_inv_mul_single (g : Equiv.Perm (Fin 3)) :
    single g⁻¹ (1 : ℚ) * single g 1 = 1 := by
  simp [single_mul_single, one_def]

/-- The conjugation action of `S₃` on `ℚ[S₃]`. -/
def conjAut : Equiv.Perm (Fin 3) →* Module.End ℚ QS3 where
  toFun := conjEnd
  map_one' := by ext x; simp [conjEnd_apply, ← one_def]
  map_mul' g h := by
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, conjEnd_apply, conjEnd_apply, conjEnd_apply, mul_inv_rev]
    have e : single (g * h) (1 : ℚ) = single g 1 * single h 1 := by
      rw [single_mul_single, one_mul]
    have e' : single (h⁻¹ * g⁻¹) (1 : ℚ) = single h⁻¹ 1 * single g⁻¹ 1 := by
      rw [single_mul_single, one_mul]
    rw [e, e']
    simp only [mul_assoc]

/-- The adjoint action of `ℚ[S₃]` on itself, `ad (c g) . x = c g x g⁻¹`. -/
def adjointAct : QS3 →ₐ[ℚ] Module.End ℚ QS3 :=
  MonoidAlgebra.lift ℚ (Module.End ℚ QS3) (Equiv.Perm (Fin 3)) conjAut

theorem adjointAct_single (g : Equiv.Perm (Fin 3)) (c : ℚ) (x : QS3) :
    adjointAct (single g c) x = c • (single g 1 * x * single g⁻¹ 1) := by
  simp [adjointAct, lift_single, conjAut, conjEnd_apply]

/-- The adjoint action makes `ℚ[S₃]` a `ℚ[S₃]`-module algebra (Lu's case). -/
def adjointModuleAlgebra : Bialgebra.ModuleAlgebra ℚ QS3 QS3 where
  act := adjointAct
  act_mul h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_tmul]
    | single x c =>
      rw [comul_single, CommSemiring.comul_apply]
      simp only [tensorTensorTensorComm_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
        lsingle_apply, AlgHom.toLinearMap_apply, LinearMap.mul'_apply, adjointAct_single,
        one_smul, mul_assoc]
      rw [mul_smul_comm, ← mul_assoc (single x⁻¹ 1) (single x 1), single_inv_mul_single,
        one_mul, mul_smul_comm, mul_smul_comm]
  act_one h := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_smul]
    | single x c =>
      rw [adjointAct_single, mul_one, single_mul_single, mul_inv_cancel, one_mul]
      simp [counit_single, one_def]

/-- Lu's standing setup `(H, H') = (ℚ[S₃], ℚ[S₃])`: `H'` is an `H`-comodule algebra through
the coproduct `Δ` and an `H`-module algebra through the adjoint action (Lu, *Moment maps at
the quantum level*; the case `H' = H` of ganev-jordan-safronov §3.4, p. 23). -/
def luSetup : MomentMapSetup ℚ QS3 QS3 where
  comoduleAlgebra :=
    { coact := Bialgebra.comulAlgHom ℚ QS3
      coassoc := Coalgebra.coassoc
      counit_coact := by ext; simp }
  moduleAlgebra := adjointModuleAlgebra

/-- The coaction of the setup is the coproduct: `g ↦ g ⊗ g`. -/
theorem luSetup_coaction_single (g : Equiv.Perm (Fin 3)) :
    luSetup.coaction.coact (single g 1) = single g 1 ⊗ₜ single g 1 := by
  change Coalgebra.comul (R := ℚ) (single g (1 : ℚ)) = _
  rw [comul_single]
  simp

/-- The action of the setup is non-trivial: the transposition `(0 1)` moves the basis element
`(1 2)` to `(0 2)`. -/
theorem luSetup_action_ne :
    luSetup.action (single (Equiv.swap 0 1) 1) (single (Equiv.swap 1 2) 1) ≠
      single (Equiv.swap 1 2) 1 := by
  rw [show luSetup.action = adjointAct.toLinearMap from rfl, AlgHom.toLinearMap_apply,
    adjointAct_single, single_mul_single, single_mul_single, one_smul, one_mul, one_mul, Ne,
    single_left_inj one_ne_zero]
  decide

end Lu

section Vect

open CategoryTheory MonoidalCategory Limits BraidedCategory

/-- The category `Vect_ℚ = Rep_ℚ(1)` of finite-dimensional rational vector spaces. -/
abbrev Vect : Type 1 := FGModuleCat.{0} ℚ

/-- Maps out of `A ⊗ V` in `Vect` are determined on the maps `A ⊗ 1 → A ⊗ V` given by vectors of
`V`. -/
theorem vect_ext_whiskerLeft {A V M : Vect} (u₁ u₂ : A ⊗ V ⟶ M)
    (h : ∀ f : 𝟙_ Vect ⟶ V, A ◁ f ≫ u₁ = A ◁ f ≫ u₂) : u₁ = u₂ := by
  ext : 1
  apply TensorProduct.ext'
  intro a v
  have h1 := congrArg (fun φ => φ.hom.hom (TensorProduct.tmul ℚ a (1 : ℚ)))
    (h (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V v))))
  simp only [ObjectProperty.homMk, ObjectProperty.FullSubcategory.comp_hom,
    ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply, LinearMap.toSpanSingleton_apply,
    one_smul] at h1
  exact h1

/-- The evaluation of the unit's self-duality is the right unitor. -/
theorem vect_evaluation_unit :
    @ExactPairing.evaluation Vect _ _ (𝟙_ Vect) (𝟙_ Vect) exactPairingUnit =
      (ρ_ (𝟙_ Vect)).hom := rfl

/-- The evaluations `ε_V` satisfy the product formula of the coend with target `1`. -/
theorem vect_evaluation_mul (V W : Vect) [HasRightDual V] [HasRightDual W] :
    (ε_ V (Vᘁ) ⊗ₘ ε_ W (Wᘁ)) ≫ (λ_ (𝟙_ Vect)).hom =
      (α_ ((Vᘁ : Vect) ⊗ V) (Wᘁ : Vect) W).inv ≫ (β_ ((Vᘁ : Vect) ⊗ V) (Wᘁ : Vect)).hom ▷ W ≫
        (α_ (Wᘁ : Vect) ((Vᘁ : Vect) ⊗ V) W).hom ≫ (Wᘁ : Vect) ◁ (α_ (Vᘁ : Vect) V W).hom ≫
        (α_ (Wᘁ : Vect) (Vᘁ : Vect) (V ⊗ W)).inv ≫
        @ExactPairing.evaluation Vect _ _ (V ⊗ W) _
          (@HasRightDual.exact Vect _ _ _ hasRightDualTensor) := by
  calc _ = 𝟙 _ ⊗≫ (ε_ V (Vᘁ) ▷ (Wᘁ : Vect) ≫ (β_ (𝟙_ Vect) (Wᘁ : Vect)).hom) ▷ W ⊗≫
          ε_ W (Wᘁ) := by
          rw [braiding_tensorUnit_left, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ ((Vᘁ : Vect) ⊗ V) (Wᘁ : Vect)).hom ≫ (Wᘁ : Vect) ◁ ε_ V (Vᘁ)) ▷ W ⊗≫
          ε_ W (Wᘁ) := by
          rw [braiding_naturality_left]
    _ = _ := by
          erw [ExactPairing.tensor_evaluation]; monoidal

/-- The coend algebra `F = ∫^V V* ⊗ V` of `Vect_ℚ = Rep(1)`: `F = ℚ = 𝟙` with `ι_V = ev_V`
(`O(G)` for the trivial group), product the unitor and unit the identity. -/
def vectCoend : BraidedCategory.CoendAlgebra Vect where
  X := 𝟙_ _
  ι V _ := ε_ V (Vᘁ)
  dinatural _ _ _ _ f := rightAdjointMate_comp_evaluation f
  universal M g hg := by
    let _ : HasRightDual (𝟙_ Vect) := hasRightDualUnit
    refine ⟨(ρ_ _).inv ≫ g (𝟙_ _), fun V _ => ?_, fun h' hh' => ?_⟩
    · refine vect_ext_whiskerLeft _ _ fun f => ?_
      rw [← hg _ _ f, ← rightAdjointMate_comp_evaluation_assoc f]
      erw [vect_evaluation_unit]
      rw [Iso.hom_inv_id_assoc]
    · have h1 := hh' (𝟙_ _)
      erw [vect_evaluation_unit] at h1
      rw [← h1, Iso.inv_hom_id_assoc]
  mul := (λ_ _).hom
  tensor_ext {M f g} h := by
    let _ : HasRightDual (𝟙_ Vect) := hasRightDualUnit
    have h₁ := h (𝟙_ _) (𝟙_ _)
    erw [vect_evaluation_unit] at h₁
    exact (cancel_epi _).mp h₁
  mul_ι V W _ _ := vect_evaluation_mul V W
  one := (λ_ _).inv ≫ (ρ_ _).hom
  one_eq := rfl
  one_mul := by monoidal
  mul_one := by monoidal
  mul_assoc := by monoidal

open MonObj

/-- The coend maps of `Vect` are the evaluations. -/
theorem vectCoend_ι (X : Vect) [HasRightDual X] : vectCoend.ι X = ε_ X Xᘁ := rfl

/-- The counit `ε : F → 1` of `Vect`'s coend is the identity of `ℚ`. -/
theorem vectCoend_counit : vectCoend.counit = 𝟙 (𝟙_ Vect) := by
  have h := vectCoend.universal (𝟙_ Vect) (fun V _ => ε_ V Vᘁ) fun _ _ _ _ f =>
    rightAdjointMate_comp_evaluation f
  exact h.unique h.exists.choose_spec fun _ _ => Category.comp_id (ε_ _ _)

/-- The unit of `Vect`'s coend is the identity of `ℚ`. -/
theorem vectCoend_one : η[vectCoend.X] = 𝟙 (𝟙_ Vect) := by
  change vectCoend.one = _
  change (λ_ (𝟙_ Vect)).inv ≫ (ρ_ (𝟙_ Vect)).hom = _
  rw [Iso.inv_comp_eq, Category.comp_id, unitors_equal]

/-- The product of `Vect`'s coend is the unitor of `ℚ`. -/
theorem vectCoend_mul : μ[vectCoend.X] = (λ_ (𝟙_ Vect)).hom := rfl

/-- `τ` for `Vect`: the half-braiding of `F = 𝟙` is the braiding,
`τ_V = σ_{V,1} : V ⊗ 1 → 1 ⊗ V` (GJS §1.5: `τ_V = σ_{V,X} ∘ σ⁻¹_{X*,V}` on `X* ⊗ X`; in a
symmetric category this is `σ_{V, X*⊗X}` followed by `ev_X`). -/
def vectTau : vectCoend.TauTransform where
  halfBraiding := (Center.ofBraidedObj vectCoend.X).2
  isTau V X _ := by
    change V ◁ vectCoend.ι X ≫ (β_ vectCoend.X V).inv = _
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding,
      ← SymmetricCategory.braiding_swap_eq_inv_braiding, braiding_naturality_right,
      braiding_tensor_right_hom]
    simp only [Category.assoc]
  one_central V := by
    change η[vectCoend.X] ▷ V ≫ (β_ vectCoend.X V).hom = _
    rw [braiding_naturality_left]
    erw [braiding_tensorUnit_left]
    rw [Category.assoc]
  mul_central V := by
    change μ[vectCoend.X] ▷ V ≫ (β_ vectCoend.X V).hom =
      (α_ _ _ V).hom ≫ _ ◁ (β_ vectCoend.X V).hom ≫ (α_ _ V _).inv ≫
        (β_ vectCoend.X V).hom ▷ _ ≫ (α_ V _ _).hom ≫ V ◁ μ[vectCoend.X]
    rw [braiding_naturality_left, braiding_tensor_left_hom]
    simp only [Category.assoc]

/-- The half-braiding of `vectTau` at `V` is the braiding `σ_{1,V}`. -/
theorem vectTau_β (V : Vect) : vectTau.halfBraiding.β V = β_ vectCoend.X V := rfl

/-- The unit of `Vect`'s coend, whiskered, is an identity. -/
theorem vectCoend_one_whiskerRight (X : Vect) : η[vectCoend.X] ▷ X = 𝟙 (𝟙_ Vect ⊗ X) := by
  change ((λ_ (𝟙_ Vect)).inv ≫ (ρ_ (𝟙_ Vect)).hom) ▷ X = _
  rw [← unitors_equal, Iso.inv_hom_id, id_whiskerRight]

/-- Every `F`-module of `Vect` acts by the left unitor (`F = ℚ`). -/
theorem vect_smul (M : Mod Vect vectCoend.X) : γ[vectCoend.X, M.X] = (λ_ M.X).hom := by
  have h := ModObj.one_smul (M := vectCoend.X) M.X
  simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at h
  rw [← h, vectCoend_one_whiskerRight]
  exact (Category.id_comp _).symm

/-- The right `F`-action through `τ` of an `F`-module of `Vect` is the trivial one `id ⊗ ε`. -/
theorem vect_rightAct_eq (M : Mod Vect vectCoend.X) :
    (vectTau.halfBraiding.β M.X).inv ≫ γ[vectCoend.X, M.X] =
      M.X ◁ vectCoend.counit ≫ (ρ_ M.X).hom := by
  rw [vect_smul, vectCoend_counit]
  change (β_ (𝟙_ Vect) M.X).inv ≫ (λ_ M.X).hom = M.X ◁ 𝟙 (𝟙_ Vect) ≫ (ρ_ M.X).hom
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, braiding_inv_tensorUnit_left,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The left `F`-action of an `F`-module of `Vect` is the trivial one `ε ⊗ id`. -/
theorem vect_leftAct_eq (M : Mod Vect vectCoend.X) :
    vectCoend.counit ▷ M.X ≫ (λ_ M.X).hom = γ[vectCoend.X, M.X] := by
  rw [vect_smul, vectCoend_counit]
  change 𝟙 (𝟙_ Vect) ▷ M.X ≫ (λ_ M.X).hom = (λ_ M.X).hom
  rw [id_whiskerRight, Category.id_comp]

/-- `φ = id : F → F` is a quantum moment map for `A = F` in `Vect`. -/
theorem vect_momentMap : vectCoend.X ◁ 𝟙 vectCoend.X ≫ μ[vectCoend.X] =
    (vectTau.halfBraiding.β vectCoend.X).inv ≫ 𝟙 vectCoend.X ▷ vectCoend.X ≫ μ[vectCoend.X] := by
  change 𝟙_ Vect ◁ 𝟙 (𝟙_ Vect) ≫ (λ_ (𝟙_ Vect)).hom =
    (β_ (𝟙_ Vect) (𝟙_ Vect)).inv ≫ 𝟙 (𝟙_ Vect) ▷ 𝟙_ Vect ≫ (λ_ (𝟙_ Vect)).hom
  rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
    braiding_inv_tensorUnit_left, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    unitors_equal]

/-- A cofork with the identity as projection is a colimit. -/
def idCoforkIsColimit {X Y : Vect} {f g : X ⟶ Y} (w : f ≫ 𝟙 Y = g ≫ 𝟙 Y) :
    IsColimit (Cofork.ofπ (𝟙 Y) w) :=
  Cofork.IsColimit.mk _ (fun s => s.π) (fun s => Category.id_comp s.π)
    (fun _ m hm => (Category.id_comp m).symm.trans hm)

/-- The monad `S` of GJS eq. (1) on `LMod_F(Vect)` for `A = F`, `φ = id`: every module is
strongly equivariant, `S` is the identity monad and its unit the coequalizer of the right
`F`-action and `id ⊗ ε` (which agree). -/
def vectMonad : vectCoend.StrongEquivarianceMonad vectTau (𝟙 vectCoend.X) vect_momentMap where
  toMonad := Monad.id _
  condition V := by
    change ((vectTau.halfBraiding.β V.X).inv ≫ 𝟙 vectCoend.X ▷ V.X ≫ γ[vectCoend.X, V.X]) ≫ _ = _
    rw [id_whiskerRight, Category.id_comp, vect_rightAct_eq]
  isColimit _ := idCoforkIsColimit _

/-- An `F`-module structure on an object of `Vect`: the action is the left unitor. -/
def vMod (X : Vect) : Mod Vect vectCoend.X where
  X := X
  mod :=
    { smul := (λ_ X).hom
      one_smul := by
        change η[vectCoend.X] ▷ X ≫ (λ_ X).hom = (λ_ X).hom
        rw [vectCoend_one_whiskerRight]
        exact Category.id_comp _
      mul_smul := by
        change (λ_ (𝟙_ Vect)).hom ▷ X ≫ (λ_ X).hom =
          (α_ (𝟙_ Vect) (𝟙_ Vect) X).hom ≫ 𝟙_ Vect ◁ (λ_ X).hom ≫ (λ_ X).hom
        monoidal }

/-- Every morphism of `Vect` between `F`-modules is `F`-linear. -/
def vHom {M N : Mod Vect vectCoend.X} (f : M.X ⟶ N.X) : M ⟶ N :=
  Mod.Hom.mk' f (by
    change γ[vectCoend.X, M.X] ≫ f = vectCoend.X ◁ f ≫ γ[vectCoend.X, N.X]
    rw [vect_smul, vect_smul]
    exact (leftUnitor_naturality f).symm)

/-- An isomorphism of `Vect` between `F`-modules, as an isomorphism of `F`-modules. -/
def vIso {M N : Mod Vect vectCoend.X} (e : M.X ≅ N.X) : M ≅ N where
  hom := vHom e.hom
  inv := vHom e.inv
  hom_inv_id := Mod.hom_ext _ _ e.hom_inv_id
  inv_hom_id := Mod.hom_ext _ _ e.inv_hom_id

/-- The monoidal structure of `HC(Vect) = LMod_F(Vect)`: `M ⊗_F N = M ⊗ N` (`F = ℚ`), unit the
regular module `F`. -/
instance vectHCMonoidal : MonoidalCategory (Mod Vect vectCoend.X) where
  tensorObj M N := vMod (M.X ⊗ N.X)
  whiskerLeft M _ _ g := vHom (M.X ◁ g.hom)
  whiskerRight f N := vHom (f.hom ▷ N.X)
  tensorHom f g := vHom (f.hom ⊗ₘ g.hom)
  tensorUnit := Mod.regular vectCoend.X
  associator M N P := vIso (α_ M.X N.X P.X)
  leftUnitor M := vIso (λ_ M.X)
  rightUnitor M := vIso (ρ_ M.X)
  tensorHom_def f g := Mod.hom_ext _ _ (MonoidalCategory.tensorHom_def f.hom g.hom)
  id_tensorHom_id M N := Mod.hom_ext _ _ (MonoidalCategory.id_tensorHom_id M.X N.X)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    Mod.hom_ext _ _ (MonoidalCategory.tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
  whiskerLeft_id M N := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_id M.X N.X)
  id_whiskerRight M N := Mod.hom_ext _ _ (MonoidalCategory.id_whiskerRight M.X N.X)
  associator_naturality f₁ f₂ f₃ :=
    Mod.hom_ext _ _ (MonoidalCategory.associator_naturality f₁.hom f₂.hom f₃.hom)
  leftUnitor_naturality f := Mod.hom_ext _ _ (MonoidalCategory.leftUnitor_naturality f.hom)
  rightUnitor_naturality f := Mod.hom_ext _ _ (MonoidalCategory.rightUnitor_naturality f.hom)
  pentagon M N P Q := Mod.hom_ext _ _ (MonoidalCategory.pentagon M.X N.X P.X Q.X)
  triangle M N := Mod.hom_ext _ _ (MonoidalCategory.triangle M.X N.X)

/-- The relative tensor product `⊗_F` of `HC(Vect)`: `F = ℚ` acts on both sides by unitors, so
`M ⊗ F ⊗ N ⇉ M ⊗ N` agree and the projection `M ⊗ N → M ⊗_F N` is the identity. -/
def vectRelativeTensor : vectCoend.RelativeTensor vectTau where
  π M N := 𝟙 (M.X ⊗ N.X)
  condition M N := by
    change ((α_ M.X vectCoend.X N.X).inv ≫ ((vectTau.halfBraiding.β M.X).inv ≫
      γ[vectCoend.X, M.X]) ▷ N.X) ≫ 𝟙 (M.X ⊗ N.X) = M.X ◁ γ[vectCoend.X, N.X] ≫ 𝟙 (M.X ⊗ N.X)
    rw [Category.comp_id, Category.comp_id, vect_rightAct_eq, vectCoend_counit, vect_smul]
    change (α_ M.X (𝟙_ Vect) N.X).inv ≫ (M.X ◁ 𝟙 (𝟙_ Vect) ≫ (ρ_ M.X).hom) ▷ N.X =
      M.X ◁ (λ_ N.X).hom
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact triangle_assoc_comp_right M.X N.X
  isColimit _ _ := idCoforkIsColimit _
  π_smul M N := by
    rw [vect_smul M]
    change (α_ (𝟙_ Vect) M.X N.X).inv ≫ (λ_ M.X).hom ▷ N.X ≫ 𝟙 _ =
      𝟙_ Vect ◁ 𝟙 _ ≫ (λ_ (M.X ⊗ N.X)).hom
    rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      leftUnitor_tensor_hom]
  π_tensorHom f g := (Category.id_comp _).trans (Category.comp_id _).symm
  unitIso := Iso.refl _
  π_leftUnitor N := by
    rw [vect_smul]
    change 𝟙 _ ≫ (λ_ N.X).hom = 𝟙 (𝟙_ Vect) ▷ N.X ≫ (λ_ N.X).hom
    rw [id_whiskerRight]
  π_rightUnitor M := by
    change 𝟙 (M.X ⊗ 𝟙_ Vect) ≫ (ρ_ M.X).hom = M.X ◁ 𝟙 vectCoend.X ≫
      (vectTau.halfBraiding.β M.X).inv ≫ γ[vectCoend.X, M.X]
    rw [vect_rightAct_eq, vectCoend_counit]
    change 𝟙 _ ≫ (ρ_ M.X).hom = M.X ◁ 𝟙 (𝟙_ Vect) ≫ M.X ◁ 𝟙 (𝟙_ Vect) ≫ (ρ_ M.X).hom
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  π_associator M N P := by
    change 𝟙 _ ▷ P.X ≫ 𝟙 _ ≫ (α_ M.X N.X P.X).hom = (α_ M.X N.X P.X).hom ≫ M.X ◁ 𝟙 _ ≫ 𝟙 _
    rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp,
      Category.comp_id, Category.comp_id]

open scoped MonoidalLeftAction MonoidalRightAction

/-- The left action of `HC(Vect)` on `Vect`, `M ⊙ V = M ⊗ V`. -/
instance vectHCLeftAction : MonoidalLeftAction (Mod Vect vectCoend.X) Vect where
  actionObj M V := M.X ⊗ V
  actionHomLeft f V := f.hom ▷ V
  actionHomRight M _ _ g := M.X ◁ g
  actionHom f g := f.hom ⊗ₘ g
  actionAssocIso M N V := α_ M.X N.X V
  actionUnitIso V := λ_ V
  actionHom_def f g := MonoidalLeftAction.actionHom_def (C := Vect) (D := Vect) f.hom g
  actionHomRight_id M V := MonoidalLeftAction.actionHomRight_id (C := Vect) (D := Vect) M.X V
  id_actionHomLeft M V := MonoidalLeftAction.id_actionHomLeft (C := Vect) (D := Vect) M.X V
  actionHom_comp f₁ f₂ g₁ g₂ :=
    MonoidalLeftAction.actionHom_comp (C := Vect) (D := Vect) f₁.hom f₂.hom g₁ g₂
  actionAssocIso_hom_naturality f g h :=
    MonoidalLeftAction.actionAssocIso_hom_naturality (C := Vect) (D := Vect) f.hom g.hom h
  actionUnitIso_hom_naturality f :=
    MonoidalLeftAction.actionUnitIso_hom_naturality (C := Vect) (D := Vect) f
  whiskerLeft_actionHomLeft := fun M {_ _} f V =>
    MonoidalLeftAction.whiskerLeft_actionHomLeft (C := Vect) (D := Vect) M.X f.hom V
  whiskerRight_actionHomLeft N f V :=
    MonoidalLeftAction.whiskerRight_actionHomLeft (C := Vect) (D := Vect) N.X f.hom V
  associator_actionHom M N P V :=
    MonoidalLeftAction.associator_actionHom (C := Vect) (D := Vect) M.X N.X P.X V
  leftUnitor_actionHom M V :=
    MonoidalLeftAction.leftUnitor_actionHom (C := Vect) (D := Vect) M.X V
  rightUnitor_actionHom M V :=
    MonoidalLeftAction.rightUnitor_actionHom (C := Vect) (D := Vect) M.X V

/-- The right action of `HC(Vect)` on `Vect`, `V ⊙ M = V ⊗ M`. -/
instance vectHCRightAction : MonoidalRightAction (Mod Vect vectCoend.X) Vect where
  actionObj V M := V ⊗ M.X
  actionHomRight V _ _ f := V ◁ f.hom
  actionHomLeft g M := g ▷ M.X
  actionHom g f := g ⊗ₘ f.hom
  actionAssocIso V M N := (α_ V M.X N.X).symm
  actionUnitIso V := ρ_ V
  actionHom_def f g := MonoidalRightAction.actionHom_def (C := Vect) (D := Vect) f g.hom
  actionHomRight_id M V := MonoidalRightAction.actionHomRight_id (C := Vect) (D := Vect) M.X V
  id_actionHomLeft M V := MonoidalRightAction.id_actionHomLeft (C := Vect) (D := Vect) M.X V
  actionHom_comp f₁ f₂ g₁ g₂ :=
    MonoidalRightAction.actionHom_comp (C := Vect) (D := Vect) f₁ f₂ g₁.hom g₂.hom
  actionAssocIso_hom_naturality f g h :=
    MonoidalRightAction.actionAssocIso_hom_naturality (C := Vect) (D := Vect) f g.hom h.hom
  actionUnitIso_hom_naturality f :=
    MonoidalRightAction.actionUnitIso_hom_naturality (C := Vect) (D := Vect) f
  actionHomRight_whiskerRight f M V :=
    MonoidalRightAction.actionHomRight_whiskerRight (C := Vect) (D := Vect) f.hom M.X V
  whiskerRight_actionHomLeft := fun M {_ _} f V =>
    MonoidalRightAction.whiskerRight_actionHomLeft (C := Vect) (D := Vect) M.X f.hom V
  actionHom_associator M N P V :=
    MonoidalRightAction.actionHom_associator (C := Vect) (D := Vect) M.X N.X P.X V
  actionHom_leftUnitor M V :=
    MonoidalRightAction.actionHom_leftUnitor (C := Vect) (D := Vect) M.X V
  actionHom_rightUnitor M V :=
    MonoidalRightAction.actionHom_rightUnitor (C := Vect) (D := Vect) M.X V

/-- For an `F`-module `M` of `Vect`, `M → coinv_r M` is an isomorphism (the two right actions
agree). -/
def vectCoinvR (M : Mod Vect vectCoend.X) : M.X ≅ (vectCoend.coinvR vectTau).obj M :=
  @asIso _ _ _ _ (coequalizer.π ((vectTau.halfBraiding.β M.X).inv ≫ γ[vectCoend.X, M.X])
    (M.X ◁ vectCoend.counit ≫ (ρ_ M.X).hom))
    (isIso_colimit_cocone_parallelPair_of_eq (vect_rightAct_eq M) (colimit.isColimit _))

/-- For an `F`-module `M` of `Vect`, `M → coinv_l M` is an isomorphism (the two left actions
agree). -/
def vectCoinvL (M : Mod Vect vectCoend.X) : M.X ≅ vectCoend.coinvL.obj M :=
  @asIso _ _ _ _ (coequalizer.π (vectCoend.counit ▷ M.X ≫ (λ_ M.X).hom) γ[vectCoend.X, M.X])
    (isIso_colimit_cocone_parallelPair_of_eq (vect_leftAct_eq M) (colimit.isColimit _))

/-- `M → coinv_r M` is natural in `M`. -/
theorem vectCoinvR_naturality {M N : Mod Vect vectCoend.X} (g : M ⟶ N) :
    (vectCoinvR M).hom ≫ (vectCoend.coinvR vectTau).map g = g.hom ≫ (vectCoinvR N).hom :=
  coequalizer.π_desc _ _

/-- `M → coinv_l M` is natural in `M`. -/
theorem vectCoinvL_naturality {M N : Mod Vect vectCoend.X} (g : M ⟶ N) :
    (vectCoinvL M).hom ≫ vectCoend.coinvL.map g = g.hom ≫ (vectCoinvL N).hom :=
  coequalizer.π_desc _ _

/-- `M ⊙ V = M ⊗ V ≅ M ⊗ (F ⊗ V) ≅ coinv_r (M ⊗_F (F ⊗ V))`. -/
def vectLeftIso (M : Mod Vect vectCoend.X) (V : Vect) :
    M.X ⊗ V ≅ (vectCoend.coinvR vectTau).obj (M ⊗ (Mod.free vectCoend.X).obj V) :=
  whiskerLeftIso M.X (λ_ V).symm ≪≫ vectCoinvR (M ⊗ (Mod.free vectCoend.X).obj V)

/-- The components of `vectLeftIso`. -/
theorem vectLeftIso_hom (M : Mod Vect vectCoend.X) (V : Vect) :
    (vectLeftIso M V).hom =
      M.X ◁ (λ_ V).inv ≫ (vectCoinvR (M ⊗ (Mod.free vectCoend.X).obj V)).hom := rfl

/-- `V ⊙ M = V ⊗ M ≅ (F ⊗ V) ⊗ M ≅ coinv_l ((F ⊗ V) ⊗_F M)`. -/
def vectRightIso (V : Vect) (M : Mod Vect vectCoend.X) :
    V ⊗ M.X ≅ vectCoend.coinvL.obj ((Mod.free vectCoend.X).obj V ⊗ M) :=
  whiskerRightIso (λ_ V).symm M.X ≪≫ vectCoinvL ((Mod.free vectCoend.X).obj V ⊗ M)

/-- The components of `vectRightIso`. -/
theorem vectRightIso_hom (V : Vect) (M : Mod Vect vectCoend.X) :
    (vectRightIso V M).hom =
      (λ_ V).inv ▷ M.X ≫ (vectCoinvL ((Mod.free vectCoend.X).obj V ⊗ M)).hom := rfl

/-- The left and right `HC(Vect)`-module structures on `Vect` (GJS §1.5):
`M ⊙ V ≅ coinv_r (M ⊗_F (F ⊗ V))` and `V ⊙ M ≅ coinv_l ((F ⊗ V) ⊗_F M)`, naturally. -/
def vectCoinvariantAction : vectCoend.CoinvariantAction vectTau vectRelativeTensor where
  left := vectLeftIso
  left_naturality_left {M M'} f V := by
    have h : f.hom ▷ V ≫ M'.X ◁ (λ_ V).inv = M.X ◁ (λ_ V).inv ≫ f.hom ▷ (𝟙_ Vect ⊗ V) :=
      (whisker_exchange _ _).symm
    change f.hom ▷ V ≫ (vectLeftIso M' V).hom = (vectLeftIso M V).hom ≫ _
    rw [vectLeftIso_hom, vectLeftIso_hom]
    refine ((reassoc_of% h) _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact whisker_eq _ (vectCoinvR_naturality (f ▷ (Mod.free vectCoend.X).obj V)).symm
  left_naturality_right M {V V'} g := by
    have h : M.X ◁ g ≫ M.X ◁ (λ_ V').inv = M.X ◁ (λ_ V).inv ≫ M.X ◁ (𝟙_ Vect ◁ g) := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        leftUnitor_inv_naturality]
    change M.X ◁ g ≫ (vectLeftIso M V').hom = (vectLeftIso M V).hom ≫ _
    rw [vectLeftIso_hom, vectLeftIso_hom]
    refine ((reassoc_of% h) _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact whisker_eq _ (vectCoinvR_naturality (M ◁ (Mod.free vectCoend.X).map g)).symm
  right := vectRightIso
  right_naturality_left {V V'} g M := by
    have h : g ▷ M.X ≫ (λ_ V').inv ▷ M.X = (λ_ V).inv ▷ M.X ≫ (𝟙_ Vect ◁ g) ▷ M.X := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, leftUnitor_inv_naturality]
    change g ▷ M.X ≫ (vectRightIso V' M).hom = (vectRightIso V M).hom ≫ _
    rw [vectRightIso_hom, vectRightIso_hom]
    refine ((reassoc_of% h) _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact whisker_eq _ (vectCoinvL_naturality ((Mod.free vectCoend.X).map g ▷ M)).symm
  right_naturality_right V {M M'} f := by
    have h : V ◁ f.hom ≫ (λ_ V).inv ▷ M'.X = (λ_ V).inv ▷ M.X ≫ (𝟙_ Vect ⊗ V) ◁ f.hom :=
      whisker_exchange _ _
    change V ◁ f.hom ≫ (vectRightIso V M').hom = (vectRightIso V M).hom ≫ _
    rw [vectRightIso_hom, vectRightIso_hom]
    refine ((reassoc_of% h) _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact whisker_eq _ (vectCoinvL_naturality ((Mod.free vectCoend.X).obj V ◁ f)).symm
  coinvRLinear :=
    have hmap {M N : Mod Vect vectCoend.X} (g : M ⟶ N) : (vectCoend.coinvR vectTau).map g =
        (vectCoinvR M).inv ≫ g.hom ≫ (vectCoinvR N).hom := by
      rw [← vectCoinvR_naturality, Iso.inv_hom_id_assoc]
    { μₗ M N := M.X ◁ (vectCoinvR N).inv ≫ (vectCoinvR (M ⊗ N)).hom
      δₗ M N := (vectCoinvR (M ⊗ N)).inv ≫ M.X ◁ (vectCoinvR N).hom
      μₗ_naturality_left {M M'} f N := by
        change f.hom ▷ _ ≫ M'.X ◁ (vectCoinvR N).inv ≫ (vectCoinvR (M' ⊗ N)).hom =
          (M.X ◁ (vectCoinvR N).inv ≫ (vectCoinvR (M ⊗ N)).hom) ≫
            (vectCoend.coinvR vectTau).map (f ▷ N)
        erw [hmap, Category.assoc, Iso.hom_inv_id_assoc, ← whisker_exchange_assoc]
        rfl
      μₗ_naturality_right M {N N'} g := by
        change M.X ◁ (vectCoend.coinvR vectTau).map g ≫ M.X ◁ (vectCoinvR N').inv ≫
            (vectCoinvR (M ⊗ N')).hom =
          (M.X ◁ (vectCoinvR N).inv ≫ (vectCoinvR (M ⊗ N)).hom) ≫
            (vectCoend.coinvR vectTau).map (M ◁ g)
        erw [hmap, hmap, Category.assoc, Iso.hom_inv_id_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          MonoidalCategory.whiskerLeft_comp_assoc]
        rfl
      μₗ_associativity M M' N := by
        have key {X Y P Q R₂ R₃ R₄ : Vect} (e₁ : P ≅ Q) (e₂ : (X ⊗ Y) ⊗ P ≅ R₂)
            (e₃ : Y ⊗ P ≅ R₃) (e₄ : X ⊗ (Y ⊗ P) ≅ R₄) (g : R₂ ⟶ R₄)
            (hg : e₂.hom ≫ g = (α_ X Y P).hom ≫ e₄.hom) :
            ((X ⊗ Y) ◁ e₁.inv ≫ e₂.hom) ≫ g =
              (α_ X Y Q).hom ≫ X ◁ (Y ◁ e₁.inv ≫ e₃.hom) ≫ X ◁ e₃.inv ≫ e₄.hom := by
          rw [Category.assoc, hg, associator_naturality_right_assoc,
            MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_hom_inv_assoc]
        exact key (X := M.X) (Y := M'.X) (vectCoinvR N) (vectCoinvR ((M ⊗ M') ⊗ N))
          (vectCoinvR (M' ⊗ N)) (vectCoinvR (M ⊗ (M' ⊗ N))) _
          (vectCoinvR_naturality (α_ M M' N).hom)
      μₗ_unitality N := by
        change (λ_ _).hom = ((𝟙_ Vect) ◁ (vectCoinvR N).inv ≫ (vectCoinvR (𝟙_ _ ⊗ N)).hom) ≫
          (vectCoend.coinvR vectTau).map (λ_ N).hom
        erw [hmap, Category.assoc, Iso.hom_inv_id_assoc]
        change _ = _ ≫ (λ_ N.X).hom ≫ _
        erw [leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
      μₗ_comp_δₗ M N := by
        change (M.X ◁ (vectCoinvR N).inv ≫ (vectCoinvR (M ⊗ N)).hom) ≫
          (vectCoinvR (M ⊗ N)).inv ≫ M.X ◁ (vectCoinvR N).hom = 𝟙 _
        erw [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
          Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
      δₗ_naturality_left {M M'} f N := by
        have key {A A' P Q R R' : Vect} (u : A ⟶ A') (e₀ : P ≅ Q) (e : A ⊗ P ≅ R)
            (e' : A' ⊗ P ≅ R') (g : R ⟶ R') (hg : e.hom ≫ g = u ▷ P ≫ e'.hom) :
            g ≫ e'.inv ≫ A' ◁ e₀.hom = (e.inv ≫ A ◁ e₀.hom) ≫ u ▷ Q := by
          rw [(Iso.eq_inv_comp e).mpr hg]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, whisker_exchange]
        exact key f.hom (vectCoinvR N) (vectCoinvR (M ⊗ N)) (vectCoinvR (M' ⊗ N)) _
          (vectCoinvR_naturality (f ▷ N))
      δₗ_naturality_right M {N N'} g := by
        have key {A P P' Q Q' R R' : Vect} (u : P ⟶ P') (e₀ : P ≅ Q) (e₀' : P' ≅ Q')
            (e : A ⊗ P ≅ R) (e' : A ⊗ P' ≅ R') (h : Q ⟶ Q') (hh : e₀.hom ≫ h = u ≫ e₀'.hom)
            (g : R ⟶ R') (hg : e.hom ≫ g = A ◁ u ≫ e'.hom) :
            g ≫ e'.inv ≫ A ◁ e₀'.hom = (e.inv ≫ A ◁ e₀.hom) ≫ A ◁ h := by
          rw [(Iso.eq_inv_comp e).mpr hg]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
            hh]
        exact key (A := M.X) g.hom (vectCoinvR N) (vectCoinvR N') (vectCoinvR (M ⊗ N))
          (vectCoinvR (M ⊗ N')) _ (vectCoinvR_naturality g) _ (vectCoinvR_naturality (M ◁ g))
      δₗ_associativity M M' N := by
        have key {X Y P Q R₂ R₃ R₄ : Vect} (e₁ : P ≅ Q) (e₂ : (X ⊗ Y) ⊗ P ≅ R₂)
            (e₃ : Y ⊗ P ≅ R₃) (e₄ : X ⊗ (Y ⊗ P) ≅ R₄) (g : R₂ ⟶ R₄)
            (hg : e₂.hom ≫ g = (α_ X Y P).hom ≫ e₄.hom) :
            (e₂.inv ≫ (X ⊗ Y) ◁ e₁.hom) ≫ (α_ X Y Q).hom =
              g ≫ (e₄.inv ≫ X ◁ e₃.hom) ≫ X ◁ (e₃.inv ≫ Y ◁ e₁.hom) := by
          rw [(Iso.eq_inv_comp e₂).mpr hg]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp,
            MonoidalCategory.whiskerLeft_hom_inv_assoc, associator_naturality_right]
        exact key (X := M.X) (Y := M'.X) (vectCoinvR N) (vectCoinvR ((M ⊗ M') ⊗ N))
          (vectCoinvR (M' ⊗ N)) (vectCoinvR (M ⊗ (M' ⊗ N))) _
          (vectCoinvR_naturality (α_ M M' N).hom)
      δₗ_unitality_inv N := by
        have key {P Q R : Vect} (e₀ : P ≅ Q) (e : 𝟙_ Vect ⊗ P ≅ R) (g : Q ⟶ R)
            (hg : e₀.hom ≫ g = (λ_ P).inv ≫ e.hom) :
            (λ_ Q).inv = g ≫ e.inv ≫ 𝟙_ Vect ◁ e₀.hom := by
          rw [(Iso.eq_inv_comp e₀).mpr hg]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← leftUnitor_inv_naturality,
            Iso.inv_hom_id_assoc]
        exact key (vectCoinvR N) (vectCoinvR (𝟙_ _ ⊗ N)) _ (vectCoinvR_naturality (λ_ N).inv)
      δₗ_comp_μₗ M N := by
        change ((vectCoinvR (M ⊗ N)).inv ≫ M.X ◁ (vectCoinvR N).hom) ≫
          M.X ◁ (vectCoinvR N).inv ≫ (vectCoinvR (M ⊗ N)).hom = 𝟙 _
        erw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id] }
  left_hom_eq M V := by
    change M.X ◁ (λ_ V).inv ≫ (vectCoinvR (M ⊗ (Mod.free vectCoend.X).obj V)).hom =
      M.X ◁ ((λ_ V).inv ≫ ((𝟙_ Vect) ◁ (λ_ V).inv ≫
        (vectCoinvR (𝟙_ _ ⊗ (Mod.free vectCoend.X).obj V)).hom) ≫
          (vectCoend.coinvR vectTau).map (λ_ ((Mod.free vectCoend.X).obj V)).hom) ≫
        M.X ◁ (vectCoinvR ((Mod.free vectCoend.X).obj V)).inv ≫
          (vectCoinvR (M ⊗ (Mod.free vectCoend.X).obj V)).hom
    erw [Category.assoc, vectCoinvR_naturality, ← MonoidalCategory.whiskerLeft_comp_assoc]
    congr 2
    change _ = (_ ≫ _ ≫ (λ_ (𝟙_ Vect ⊗ V)).hom ≫ _) ≫ _
    erw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      leftUnitor_naturality, Iso.inv_hom_id_assoc]
  coinvLLinear :=
    have hmap {M N : Mod Vect vectCoend.X} (g : M ⟶ N) : vectCoend.coinvL.map g =
        (vectCoinvL M).inv ≫ g.hom ≫ (vectCoinvL N).hom := by
      erw [← vectCoinvL_naturality, Iso.inv_hom_id_assoc]
    { μᵣ M N := (vectCoinvL M).inv ▷ N.X ≫ (vectCoinvL (M ⊗ N)).hom
      δᵣ M N := (vectCoinvL (M ⊗ N)).inv ≫ (vectCoinvL M).hom ▷ N.X
      μᵣ_naturality_right M {N N'} f := by
        change _ ◁ f.hom ≫ (vectCoinvL M).inv ▷ N'.X ≫ (vectCoinvL (M ⊗ N')).hom =
          ((vectCoinvL M).inv ▷ N.X ≫ (vectCoinvL (M ⊗ N)).hom) ≫
            vectCoend.coinvL.map (M ◁ f)
        erw [hmap, Category.assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc]
        rfl
      μᵣ_naturality_left {M M'} g N := by
        change vectCoend.coinvL.map g ▷ N.X ≫ (vectCoinvL M').inv ▷ N.X ≫
            (vectCoinvL (M' ⊗ N)).hom =
          ((vectCoinvL M).inv ▷ N.X ≫ (vectCoinvL (M ⊗ N)).hom) ≫
            vectCoend.coinvL.map (g ▷ N)
        erw [hmap, hmap, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
          Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          comp_whiskerRight_assoc]
        rfl
      μᵣ_associativity M N N' := by
        have key {Y Z P Q R₂ R₃ R₄ : Vect} (e₁ : P ≅ Q) (e₂ : P ⊗ (Y ⊗ Z) ≅ R₂)
            (e₃ : P ⊗ Y ≅ R₃) (e₄ : (P ⊗ Y) ⊗ Z ≅ R₄) (g : R₂ ⟶ R₄)
            (hg : e₂.hom ≫ g = (α_ P Y Z).inv ≫ e₄.hom) :
            (e₁.inv ▷ (Y ⊗ Z) ≫ e₂.hom) ≫ g =
              (α_ Q Y Z).inv ≫ (e₁.inv ▷ Y ≫ e₃.hom) ▷ Z ≫ e₃.inv ▷ Z ≫ e₄.hom := by
          rw [Category.assoc, hg, associator_inv_naturality_left_assoc, comp_whiskerRight_assoc,
            hom_inv_whiskerRight_assoc]
        exact key (Y := N.X) (Z := N'.X) (vectCoinvL M) (vectCoinvL (M ⊗ (N ⊗ N')))
          (vectCoinvL (M ⊗ N)) (vectCoinvL ((M ⊗ N) ⊗ N')) _
          (vectCoinvL_naturality (α_ M N N').inv)
      μᵣ_unitality M := by
        change (ρ_ _).hom = ((vectCoinvL M).inv ▷ (𝟙_ Vect) ≫ (vectCoinvL (M ⊗ 𝟙_ _)).hom) ≫
          vectCoend.coinvL.map (ρ_ M).hom
        erw [hmap, Category.assoc, Iso.hom_inv_id_assoc]
        change _ = _ ≫ (ρ_ M.X).hom ≫ _
        erw [rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
      μᵣ_comp_δᵣ M N := by
        change ((vectCoinvL M).inv ▷ N.X ≫ (vectCoinvL (M ⊗ N)).hom) ≫
          (vectCoinvL (M ⊗ N)).inv ≫ (vectCoinvL M).hom ▷ N.X = 𝟙 _
        erw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
          id_whiskerRight]
      δᵣ_naturality_right M {N N'} f := by
        have key {P Q B B' R R' : Vect} (u : B ⟶ B') (e₀ : P ≅ Q) (e : P ⊗ B ≅ R)
            (e' : P ⊗ B' ≅ R') (g : R ⟶ R') (hg : e.hom ≫ g = P ◁ u ≫ e'.hom) :
            g ≫ e'.inv ≫ e₀.hom ▷ B' = (e.inv ≫ e₀.hom ▷ B) ≫ Q ◁ u := by
          rw [(Iso.eq_inv_comp e).mpr hg]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, whisker_exchange]
        exact key f.hom (vectCoinvL M) (vectCoinvL (M ⊗ N)) (vectCoinvL (M ⊗ N')) _
          (vectCoinvL_naturality (M ◁ f))
      δᵣ_naturality_left {M M'} g N := by
        have key {B P P' Q Q' R R' : Vect} (u : P ⟶ P') (e₀ : P ≅ Q) (e₀' : P' ≅ Q')
            (e : P ⊗ B ≅ R) (e' : P' ⊗ B ≅ R') (h : Q ⟶ Q') (hh : e₀.hom ≫ h = u ≫ e₀'.hom)
            (g : R ⟶ R') (hg : e.hom ≫ g = u ▷ B ≫ e'.hom) :
            g ≫ e'.inv ≫ e₀'.hom ▷ B = (e.inv ≫ e₀.hom ▷ B) ≫ h ▷ B := by
          rw [(Iso.eq_inv_comp e).mpr hg]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, hh]
        exact key (B := N.X) g.hom (vectCoinvL M) (vectCoinvL M') (vectCoinvL (M ⊗ N))
          (vectCoinvL (M' ⊗ N)) _ (vectCoinvL_naturality g) _ (vectCoinvL_naturality (g ▷ N))
      δᵣ_associativity M N N' := by
        have key {Y Z P Q R₂ R₃ R₄ : Vect} (e₁ : P ≅ Q) (e₂ : P ⊗ (Y ⊗ Z) ≅ R₂)
            (e₃ : P ⊗ Y ≅ R₃) (e₄ : (P ⊗ Y) ⊗ Z ≅ R₄) (g : R₂ ⟶ R₄)
            (hg : e₂.hom ≫ g = (α_ P Y Z).inv ≫ e₄.hom) :
            (e₂.inv ≫ e₁.hom ▷ (Y ⊗ Z)) ≫ (α_ Q Y Z).inv =
              g ≫ (e₄.inv ≫ e₃.hom ▷ Z) ≫ (e₃.inv ≫ e₁.hom ▷ Y) ▷ Z := by
          rw [(Iso.eq_inv_comp e₂).mpr hg]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight,
            hom_inv_whiskerRight_assoc, associator_inv_naturality_left]
        exact key (Y := N.X) (Z := N'.X) (vectCoinvL M) (vectCoinvL (M ⊗ (N ⊗ N')))
          (vectCoinvL (M ⊗ N)) (vectCoinvL ((M ⊗ N) ⊗ N')) _
          (vectCoinvL_naturality (α_ M N N').inv)
      δᵣ_unitality_inv M := by
        have key {P Q R : Vect} (e₀ : P ≅ Q) (e : P ⊗ 𝟙_ Vect ≅ R) (g : Q ⟶ R)
            (hg : e₀.hom ≫ g = (ρ_ P).inv ≫ e.hom) :
            (ρ_ Q).inv = g ≫ e.inv ≫ e₀.hom ▷ 𝟙_ Vect := by
          rw [(Iso.eq_inv_comp e₀).mpr hg]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← rightUnitor_inv_naturality,
            Iso.inv_hom_id_assoc]
        exact key (vectCoinvL M) (vectCoinvL (M ⊗ 𝟙_ _)) _ (vectCoinvL_naturality (ρ_ M).inv)
      δᵣ_comp_μᵣ M N := by
        change ((vectCoinvL (M ⊗ N)).inv ≫ (vectCoinvL M).hom ▷ N.X) ≫
          (vectCoinvL M).inv ▷ N.X ≫ (vectCoinvL (M ⊗ N)).hom = 𝟙 _
        erw [Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
          Category.id_comp, Iso.inv_hom_id] }
  right_hom_eq V M := by
    have key {X L₁ L₂ L₃ : Vect} (a : (𝟙_ Vect ⊗ V) ⊗ 𝟙_ Vect ≅ L₁) (b : 𝟙_ Vect ⊗ V ≅ L₂)
        (c : (𝟙_ Vect ⊗ V) ⊗ X ≅ L₃) (g : L₁ ⟶ L₂)
        (hg : a.hom ≫ g = (ρ_ (𝟙_ Vect ⊗ V)).hom ≫ b.hom) :
        (λ_ V).inv ▷ X ≫ c.hom =
          ((ρ_ V).inv ≫ ((λ_ V).inv ▷ 𝟙_ Vect ≫ a.hom) ≫ g) ▷ X ≫ b.inv ▷ X ≫ c.hom := by
      rw [← comp_whiskerRight_assoc]
      simp only [Category.assoc, reassoc_of% hg, Iso.hom_inv_id, Category.comp_id,
        rightUnitor_naturality, Iso.inv_hom_id_assoc]
    exact key (X := M.X) (vectCoinvL ((Mod.free vectCoend.X).obj V ⊗ 𝟙_ _))
      (vectCoinvL ((Mod.free vectCoend.X).obj V)) (vectCoinvL ((Mod.free vectCoend.X).obj V ⊗ M))
      _ (vectCoinvL_naturality (ρ_ ((Mod.free vectCoend.X).obj V)).hom)

end Vect

end QT.Witnesses.AlgebraicTopology.FactorizationHomology.HarishChandra

