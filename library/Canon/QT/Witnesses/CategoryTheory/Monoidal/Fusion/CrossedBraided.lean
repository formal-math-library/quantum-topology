import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided
import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.RepresentationTheory.FDRep
import Mathlib.Tactic.Module

universe u

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Limits
open TensorProduct

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.CrossedBraided

open
  _root_.CategoryTheory.BraidedCategory
  _root_.CategoryTheory.BraidedCategory.Deequivariantization

abbrev Z2 : Type :=
  Multiplicative (ZMod 2)

def gen : Z2 :=
  Multiplicative.ofAdd 1

theorem gen_mul_gen :
    gen * gen = 1 := rfl

theorem gen_ne_one :
    gen ≠ 1 := by decide

theorem z2_cases (a : Z2) : a = 1 ∨ a = gen := by
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective a
  fin_cases k
  exacts [Or.inl rfl, Or.inr rfl]

theorem z2_inv (a : Z2) : a⁻¹ = a := by
  obtain rfl | rfl := z2_cases a
  · exact inv_one
  · exact inv_eq_of_mul_eq_one_right gen_mul_gen

section Elements

variable {X Y Z W : FDRep ℂ Z2}

theorem hom_comp_apply (p : X ⟶ Y) (q : Y ⟶ Z) (v : X) :
    (p ≫ q).hom.hom.hom v = q.hom.hom.hom (p.hom.hom.hom v) := rfl

theorem whiskerRight_tmul (p : X ⟶ Y) (v : X) (c : Z) :
    (p ▷ Z).hom.hom.hom (v ⊗ₜ c) = p.hom.hom.hom v ⊗ₜ c := rfl

theorem whiskerLeft_tmul (p : X ⟶ Y) (v : X) (c : Z) :
    (Z ◁ p).hom.hom.hom (c ⊗ₜ v) = c ⊗ₜ p.hom.hom.hom v := rfl

theorem braiding_tmul (v : X) (w : Y) :
    (β_ X Y).hom.hom.hom (v ⊗ₜ w) = w ⊗ₜ v := rfl

theorem hom_ρ_apply (p : X ⟶ Y) (k : Z2) (v : X) :
    p.hom.hom.hom (X.ρ k v) = Y.ρ k (p.hom.hom.hom v) := by
  have equivariant := congrArg (fun t => t.hom.hom v) (p.comm k)
  exact equivariant

theorem hom_ext' {p q : X ⟶ Y}
    (agree : ∀ v, p.hom.hom.hom v = q.hom.hom.hom v) : p = q := by
  ext : 2
  exact LinearMap.ext fun v => agree v

theorem tensor_ext {p q : X ⊗ Y ⟶ W}
    (agree : ∀ (a : X) (b : Y), p.hom.hom.hom (a ⊗ₜ b) = q.hom.hom.hom (a ⊗ₜ b)) :
    p = q := by
  ext : 2
  exact TensorProduct.ext' fun v w => agree v w

theorem tensor_ext₃ {p q : (X ⊗ Y) ⊗ Z ⟶ W}
    (agree : ∀ (a : X) (b : Y) (c : Z),
      p.hom.hom.hom ((a ⊗ₜ b) ⊗ₜ c) = q.hom.hom.hom ((a ⊗ₜ b) ⊗ₜ c)) :
    p = q := by
  ext : 2
  exact TensorProduct.ext_threefold fun u v w => agree u v w

theorem tensor_ext₃' {p q : X ⊗ (Y ⊗ Z) ⟶ W}
    (agree : ∀ (a : X) (b : Y) (c : Z),
      p.hom.hom.hom (a ⊗ₜ (b ⊗ₜ c)) = q.hom.hom.hom (a ⊗ₜ (b ⊗ₜ c))) :
    p = q := by
  ext : 2
  exact TensorProduct.ext_threefold' fun u v w => agree u v w

end Elements

def mkHom {S X : FDRep ℂ Z2} (L : S →ₗ[ℂ] X)
    (hL : ∀ v, L (S.ρ gen v) = X.ρ gen (L v)) : S ⟶ X where
  hom := FGModuleCat.ofHom L
  comm k := by
    obtain rfl | rfl := z2_cases k
    · simp
    · ext v
      exact hL v

theorem mkHom_apply {S X : FDRep ℂ Z2} (L : S →ₗ[ℂ] X) (hL) (v : S) :
    (mkHom L hL).hom.hom.hom v = L v := rfl

def swapRep (E : Type) [AddCommGroup E] [Module ℂ E] : Representation ℂ Z2 (E × E) where
  toFun k := if k = 1 then LinearMap.id else (LinearEquiv.prodComm ℂ E E).toLinearMap
  map_one' := if_pos rfl
  map_mul' k l := by
    obtain rfl | rfl := z2_cases k <;> obtain rfl | rfl := z2_cases l
    · simp [Module.End.mul_eq_comp]
    · simp [Module.End.mul_eq_comp, gen_ne_one]
    · simp [Module.End.mul_eq_comp, gen_ne_one]
    · rw [gen_mul_gen, if_pos (Eq.refl (1 : Z2)), if_neg gen_ne_one]
      exact LinearMap.ext fun v => by simp [Module.End.mul_apply]

theorem swapRep_gen (E : Type) [AddCommGroup E] [Module ℂ E] (p : E × E) :
    swapRep E gen p = (p.2, p.1) := by
  rw [swapRep]
  dsimp only [OneHom.coe_mk, MonoidHom.coe_mk]
  rw [if_neg gen_ne_one]
  rfl

theorem swapRep_one (E : Type) [AddCommGroup E] [Module ℂ E] (p : E × E) :
    swapRep E 1 p = p := by
  rw [map_one, Module.End.one_apply]

abbrev pairObj (U : FGModuleCat.{0} ℂ) : FDRep ℂ Z2 :=
  FDRep.of (swapRep U)

abbrev funA : FDRep ℂ Z2 :=
  FDRep.of (swapRep ℂ)

def funMul : funA ⊗ funA ⟶ funA :=
  mkHom (LinearMap.mul' ℂ (ℂ × ℂ)) (fun w => by
    refine LinearMap.congr_fun (g := swapRep ℂ gen ∘ₗ LinearMap.mul' ℂ (ℂ × ℂ))
      (f := LinearMap.mul' ℂ (ℂ × ℂ) ∘ₗ (funA ⊗ funA).ρ gen)
      (TensorProduct.ext' fun a b => ?_) w
    change swapRep ℂ gen a * swapRep ℂ gen b = swapRep ℂ gen (a * b)
    iterate 3 rw [swapRep_gen]
    rfl)

def funOne : 𝟙_ (FDRep ℂ Z2) ⟶ funA := mkHom
  (LinearMap.toSpanSingleton ℂ (ℂ × ℂ) 1) (fun c => by
    change c • (1 : ℂ × ℂ) = swapRep ℂ gen (c • 1)
    rw [swapRep_gen]
    rfl)

instance funMonObj :
    MonObj funA where
  one := funOne
  mul := funMul
  one_mul := tensor_ext fun (r : ℂ) (a : ℂ × ℂ) => by
    change (r • (1 : ℂ × ℂ)) * a = r • a
    simp only [smul_mul_assoc, _root_.one_mul]
  mul_one := tensor_ext fun (a : ℂ × ℂ) (r : ℂ) => by
    change a * (r • (1 : ℂ × ℂ)) = r • a
    rw [mul_smul_comm, _root_.mul_one]
  mul_assoc := tensor_ext₃ fun (a b c : ℂ × ℂ) => by
    change a * b * c = a * (b * c)
    rw [_root_.mul_assoc]

def rhoHom (M : FDRep ℂ Z2) (k : Z2) : M ⟶ M :=
  mkHom (M.ρ k) (fun v => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      _root_.mul_comm])

theorem rhoHom_apply (M : FDRep ℂ Z2) (k : Z2) (v : M) :
    (rhoHom M k).hom.hom.hom v = M.ρ k v := rfl

def rhoIso (M : FDRep ℂ Z2) (k : Z2) : M ≅ M where
  hom := rhoHom M k
  inv := rhoHom M k⁻¹
  hom_inv_id := hom_ext' fun v => by
    change M.ρ k⁻¹ (M.ρ k v) = v
    rw [← Module.End.mul_apply, ← map_mul]
    rw [inv_mul_cancel, map_one, Module.End.one_apply]
  inv_hom_id := hom_ext' fun v => by
    change M.ρ k (M.ρ k⁻¹ v) = v
    rw [← Module.End.mul_apply, ← map_mul]
    rw [mul_inv_cancel, map_one, Module.End.one_apply]

def pairSmulLin (E : Type) [AddCommGroup E] [Module ℂ E] :
    (ℂ × ℂ) ⊗[ℂ] (E × E) →ₗ[ℂ] E × E :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun s w => (s.1 • w.1, s.2 • w.2))
    (fun s t w => by ext <;> simp [add_smul])
    (fun r s w => by ext <;> simp [smul_smul])
    (fun s w w' => by ext <;> simp)
    (fun r s w => by ext <;> simp [smul_comm r]))

@[simp]
theorem pairSmulLin_tmul (E : Type) [AddCommGroup E] [Module ℂ E] (s : ℂ × ℂ) (w : E × E) :
    pairSmulLin E (s ⊗ₜ w) = (s.1 • w.1, s.2 • w.2) := rfl

def pairSmul (U : FGModuleCat.{0} ℂ) : funA ⊗ pairObj U ⟶ pairObj U :=
  mkHom (pairSmulLin U) (fun t => by
    refine LinearMap.congr_fun (g := swapRep U gen ∘ₗ pairSmulLin U)
      (f := pairSmulLin U ∘ₗ (funA ⊗ pairObj U).ρ gen)
      (TensorProduct.ext' fun s w => ?_) t
    change pairSmulLin U (swapRep ℂ gen s ⊗ₜ swapRep U gen w) = swapRep U gen (pairSmulLin U _)
    iterate 2 rw [swapRep_gen]
    rw [pairSmulLin_tmul, pairSmulLin_tmul, swapRep_gen])

abbrev pairMod (U : FGModuleCat.{0} ℂ) : Mod (FDRep ℂ Z2) funA where
  X := pairObj U
  mod :=
    { smul := pairSmul U
      one_smul := by
        change MonObj.one ▷ pairObj U ≫ pairSmul U = (λ_ (pairObj U)).hom
        refine tensor_ext fun (r : ℂ) (w : U × U) => ?_
        change pairSmulLin U ((r • (1 : ℂ × ℂ)) ⊗ₜ w) = r • w
        ext <;> simp
      mul_smul := by
        change MonObj.mul ▷ pairObj U ≫ pairSmul U =
          (α_ funA funA (pairObj U)).hom ≫ funA ◁ pairSmul U ≫ pairSmul U
        refine tensor_ext₃ fun (s t : ℂ × ℂ) (w : U × U) => ?_
        change pairSmulLin U ((s * t) ⊗ₜ w) = pairSmulLin U (s ⊗ₜ pairSmulLin U (t ⊗ₜ w))
        ext <;> simp [smul_smul] }

def pairHom {U T : FGModuleCat.{0} ℂ} (k : U ⟶ T) : pairObj U ⟶ pairObj T :=
  mkHom (k.hom.hom.prodMap k.hom.hom) (fun p => by
    change (k.hom.hom p.2, k.hom.hom p.1) = swapRep T gen (k.hom.hom p.1, k.hom.hom p.2)
    rw [swapRep_gen])

theorem pairHom_apply {U T : FGModuleCat.{0} ℂ} (k : U ⟶ T) (p : U × U) :
    (pairHom k).hom.hom.hom p = (k.hom.hom p.1, k.hom.hom p.2) := rfl

def pairModHom {U T : FGModuleCat.{0} ℂ} (k : U ⟶ T) : pairMod U ⟶ pairMod T :=
  Mod.Hom.mk' (pairHom k) (by
    change pairSmul U ≫ pairHom k = funA ◁ pairHom k ≫ pairSmul T
    refine tensor_ext fun (s : ℂ × ℂ) (p : U × U) => ?_
    change (k.hom.hom (s.1 • p.1), k.hom.hom (s.2 • p.2)) =
      (s.1 • k.hom.hom p.1, s.2 • k.hom.hom p.2)
    simp)

def pairFunctor :
    FGModuleCat.{0} ℂ ⥤ Mod (FDRep ℂ Z2) funA where
  obj := pairMod
  map := pairModHom
  map_id _ := Mod.hom_ext _ _ <| hom_ext' fun _ => rfl
  map_comp _ _ := Mod.hom_ext _ _ <| hom_ext' fun _ => rfl

instance balancedFDRepZ2 :
    BalancedCategory (FDRep ℂ Z2) where
  twist V := Iso.refl V
  twist_naturality k := by simp
  twist_tensor V W := by simp

instance tensorLeftPreserves (M : FDRep ℂ Z2) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft M) := by
  letI rigid := leftRigidCategoryOfRightRigidCategory (C := FDRep ℂ Z2)
  letI := closedOfHasLeftDual M
  exact (ihom.adjunction M).leftAdjoint_preservesColimits

instance tensorRightPreserves (M : FDRep ℂ Z2) :
    PreservesColimitsOfSize.{0, 0} (tensorRight M) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)

def homFunEquiv (M : FDRep ℂ Z2) : (M ⟶ funA) ≃ₗ[ℂ] Module.Dual ℂ M where
  toFun k := LinearMap.fst ℂ ℂ ℂ ∘ₗ k.hom.hom.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ξ := mkHom ((ξ.prod (ξ ∘ₗ M.ρ gen))) (fun w => by
    change (ξ (M.ρ gen w), ξ (M.ρ gen (M.ρ gen w))) = swapRep ℂ gen (ξ w, ξ (M.ρ gen w))
    rw [swapRep_gen, ← Module.End.mul_apply]
    rw [← map_mul, gen_mul_gen, map_one, Module.End.one_apply])
  left_inv k := hom_ext' fun w => by
    have hk := hom_ρ_apply k gen w
    change (k.hom.hom.hom (M.ρ gen w) : ℂ × ℂ) = swapRep ℂ gen (k.hom.hom.hom w) at hk
    rw [swapRep_gen] at hk
    change ((k.hom.hom.hom w : ℂ × ℂ).1, (k.hom.hom.hom (M.ρ gen w) : ℂ × ℂ).1) = k.hom.hom.hom w
    rw [hk]
  right_inv _ := rfl

def funDeltaLin :
    (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight
      (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] ((1, 0) : ℂ × ℂ)) +
    (LinearMap.snd ℂ ℂ ℂ).smulRight
      (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] ((0, 1) : ℂ × ℂ))

theorem funDelta_apply (p : ℂ × ℂ) :
    funDeltaLin p =
      p.1 • (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] ((1, 0) : ℂ × ℂ)) +
        p.2 • (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] ((0, 1) : ℂ × ℂ)) := rfl

def funDelta : funA ⟶ funA ⊗ funA := mkHom
  funDeltaLin (fun a => by
    change funDeltaLin (swapRep ℂ gen a) =
      TensorProduct.map (swapRep ℂ gen) (swapRep ℂ gen) (funDeltaLin a)
    simp only [funDelta_apply, swapRep_gen, map_add, map_smul,
      TensorProduct.map_tmul]
    exact add_comm _ _)

theorem mul_e₁ (x : ℂ × ℂ) : x * ((1, 0) : ℂ × ℂ) = x.1 • ((1, 0) : ℂ × ℂ) :=
  Prod.ext (by simp) (by simp)

theorem mul_e₂ (x : ℂ × ℂ) : x * ((0, 1) : ℂ × ℂ) = x.2 • ((0, 1) : ℂ × ℂ) :=
  Prod.ext (by simp) (by simp)

theorem isFunctionAlgebra_funA :
    IsFunctionAlgebra (𝟭 (FDRep ℂ Z2)) funA where
  full := inferInstance
  faithful := inferInstance
  linear := ⟨inferInstance,
    inferInstance⟩
  twist_eq _ := rfl
  mem := (𝟭 _).obj_mem_essImage _
  mul_comm := tensor_ext fun (a b : ℂ × ℂ) => by
    change b * a = a * b
    exact _root_.mul_comm b a
  finrank_simple M _ := by
    change Module.finrank ℂ (M ⟶ funA) = _
    exact (homFunEquiv M).finrank_eq.trans Subspace.dual_finrank_eq
  separable := by
    refine ⟨funDelta, ?_, ?_, ?_⟩
    · refine hom_ext' fun (a : ℂ × ℂ) => ?_
      change LinearMap.mul' ℂ (ℂ × ℂ) (funDeltaLin a) = a
      rw [funDelta_apply, map_add, map_smul, map_smul]
      iterate 2 rw [LinearMap.mul'_apply]
      ext <;> simp
    · refine (tensor_ext fun (a b : ℂ × ℂ) => ?_).symm
      change LinearMap.rTensor (ℂ × ℂ) (LinearMap.mul' ℂ (ℂ × ℂ))
        ((TensorProduct.assoc ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)).symm (a ⊗ₜ funDeltaLin b)) =
          funDeltaLin (a * b)
      simp only [funDelta_apply, tmul_add, tmul_smul, map_add,
        map_smul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, mul_e₁, mul_e₂, ← smul_tmul', smul_smul,
        Prod.fst_mul, Prod.snd_mul, _root_.mul_comm]
    · refine (tensor_ext fun (a b : ℂ × ℂ) => ?_).symm
      change LinearMap.lTensor (ℂ × ℂ) (LinearMap.mul' ℂ (ℂ × ℂ))
        ((TensorProduct.assoc ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)) (funDeltaLin a ⊗ₜ b)) =
          funDeltaLin (a * b)
      simp only [funDelta_apply, add_tmul, ← smul_tmul', map_add,
        map_smul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, mul_e₁, mul_e₂, tmul_smul, ← smul_tmul', smul_smul,
        Prod.fst_mul, Prod.snd_mul, _root_.mul_comm]

def funσ : Z2 →* Aut funA where
  toFun k := rhoIso funA k
  map_one' := Iso.ext (hom_ext' fun a => by
    change swapRep ℂ 1 a = a
    exact swapRep_one ℂ a)
  map_mul' k l := Iso.ext (hom_ext' fun a => by
    change funA.ρ (k * l) a = funA.ρ k (funA.ρ l a)
    rw [map_mul]
    rfl)

theorem funσ_hom_apply (k : Z2) (a : ℂ × ℂ) :
    (funσ k).hom.hom.hom.hom a = swapRep ℂ k a := rfl

def funAlg :
    FunctionAlgebra (𝟭 (FDRep ℂ Z2)) funA where
  toIsFunctionAlgebra :=
    isFunctionAlgebra_funA
  σ := funσ
  isMonHom k :=
    { one_hom := hom_ext' fun (r : ℂ) => by
        change swapRep ℂ k (r • 1) = r • (1 : ℂ × ℂ)
        obtain rfl | rfl := z2_cases k
        · exact swapRep_one ℂ _
        · rw [swapRep_gen]; rfl
      mul_hom := tensor_ext fun (a b : ℂ × ℂ) => by
        change swapRep ℂ k (a * b) = swapRep ℂ k a * swapRep ℂ k b
        obtain rfl | rfl := z2_cases k
        · iterate 3 rw [swapRep_one]
        · iterate 3 rw [swapRep_gen]
          rfl }
  injective k l hkl := by
    have agree : ∀ a : ℂ × ℂ, swapRep ℂ k a = swapRep ℂ l a := fun a =>
      congrArg (fun ψ : Aut funA => ψ.hom.hom.hom.hom a) hkl
    have at_e₁ := agree (1, 0)
    obtain rfl | rfl := z2_cases k <;> obtain rfl | rfl := z2_cases l
    · rfl
    · rw [swapRep_one, swapRep_gen] at at_e₁
      simp at at_e₁
    · rw [swapRep_one, swapRep_gen] at at_e₁
      simp at at_e₁
    · rfl

section ModElements

variable (M : Mod (FDRep ℂ Z2) funA) (N : Mod (FDRep ℂ Z2) funA)

abbrev γM : funA ⊗ M.X ⟶ M.X :=
  ModObj.smul (M := funA) (X := M.X)

def msmul (s : ℂ × ℂ) (v : M.X) : M.X :=
  (γM M).hom.hom.hom (s ⊗ₜ v)

theorem msmul_one (v : M.X) : msmul M 1 v = v := by
  have unit_law :=
    congrArg (fun k => k.hom.hom.hom ((1 : ℂ) ⊗ₜ v)) (ModObj.one_smul (M := funA) M.X)
  change (γM M).hom.hom.hom (((1 : ℂ) • (1 : ℂ × ℂ)) ⊗ₜ v) = (1 : ℂ) • v at unit_law
  rw [one_smul, one_smul] at unit_law
  exact unit_law

theorem msmul_mul (r s : ℂ × ℂ) (x : M.X) : msmul M (r * s) x = msmul M r (msmul M s x) := by
  have assoc_law := ModObj.mul_smul (M := funA) M.X
  exact congrArg (fun k => k.hom.hom.hom ((r ⊗ₜ s) ⊗ₜ x)) assoc_law

theorem msmul_add_left (r s : ℂ × ℂ) (x : M.X) :
    msmul M (r + s) x = msmul M r x + msmul M s x := by
  rw [msmul, add_tmul, map_add]
  rfl

theorem msmul_smul_left (c : ℂ) (r : ℂ × ℂ) (x : M.X) :
    msmul M (c • r) x = c • msmul M r x := by
  rw [msmul, ← smul_tmul', map_smul]
  rfl

theorem msmul_zero_left (x : M.X) : msmul M 0 x = 0 := by
  unfold msmul
  rw [zero_tmul, map_zero]

theorem msmul_add_right (r : ℂ × ℂ) (x x' : M.X) :
    msmul M r (x + x') = msmul M r x + msmul M r x' := by
  have additive := LinearMap.map_add
    ((γM M).hom.hom.hom ∘ₗ TensorProduct.mk ℂ _ _ r : M.X →ₗ[ℂ] M.X) x x'
  exact additive

theorem msmul_ρ (r : ℂ × ℂ) (x : M.X) :
    M.X.ρ gen (msmul M r x) = msmul M (swapRep ℂ gen r) (M.X.ρ gen x) := by
  symm
  exact hom_ρ_apply (γM M) gen (r ⊗ₜ x)

theorem ρ_ρ (V : FDRep ℂ Z2) (v : V) :
    V.ρ gen (V.ρ gen v) = v := by
  have square : V.ρ (gen * gen) v = v := by
    rw [gen_mul_gen, map_one, Module.End.one_apply]
  rwa [map_mul, Module.End.mul_apply] at square

variable {M N} in
theorem modHom_msmul (ψ : M ⟶ N) (r : ℂ × ℂ) (x : M.X) :
    ψ.hom.hom.hom.hom (msmul M r x) = msmul N r (ψ.hom.hom.hom.hom x) :=
  congrArg (fun k => k.hom.hom.hom (r ⊗ₜ x)) (IsModHom.smul_hom (A := funA) (f := ψ.hom))

end ModElements

theorem pair_msmul (V : FGModuleCat.{0} ℂ) (r : ℂ × ℂ) (v : V × V) :
    msmul (pairMod V) r v = (r.1 • v.1, r.2 • v.2) := rfl

instance :
    pairFunctor.Faithful where
  map_injective {V W f g} hfg := by
    ext v
    exact congrArg (fun ψ : pairMod V ⟶ pairMod W => (ψ.hom.hom.hom.hom (v, 0)).1) hfg

abbrev pairModLin {V W : FGModuleCat.{0} ℂ} (ψ : pairMod V ⟶ pairMod W) :
    (V × V) →ₗ[ℂ] (W × W) :=
  ψ.hom.hom.hom.hom

theorem pairMod_hom_inl {V W : FGModuleCat.{0} ℂ} (ψ : pairMod V ⟶ pairMod W) (v : V) :
    pairModLin ψ (v, 0) = ((pairModLin ψ (v, 0)).1, 0) := by
  have key := modHom_msmul ψ ((1, 0) : ℂ × ℂ) (v, 0)
  change pairModLin ψ ((1 : ℂ) • v, (0 : ℂ) • (0 : V)) =
    ((1 : ℂ) • (pairModLin ψ (v, 0)).1, (0 : ℂ) • (pairModLin ψ (v, 0)).2) at key
  simpa using key

theorem pairMod_hom_inr {V W : FGModuleCat.{0} ℂ} (ψ : pairMod V ⟶ pairMod W) (v : V) :
    pairModLin ψ (0, v) = (0, (pairModLin ψ (v, 0)).1) := by
  have key := hom_ρ_apply ψ.hom gen (v, 0)
  change pairModLin ψ (0, v) = ((pairModLin ψ (v, 0)).2, (pairModLin ψ (v, 0)).1) at key
  exact key.trans (by rw [pairMod_hom_inl])

theorem pairMod_hom_eq {V W : FGModuleCat.{0} ℂ} (ψ : pairMod V ⟶ pairMod W) (v : V × V) :
    pairModLin ψ v = ((pairModLin ψ (v.1, 0)).1, (pairModLin ψ (v.2, 0)).1) := by
  have split : v = (v.1, 0) + (0, v.2) := by simp
  conv_lhs => rw [split, map_add, pairMod_hom_inl, pairMod_hom_inr]
  simp

instance : pairFunctor.Full where
  map_surjective {V W} ψ := by
    refine ⟨ObjectProperty.homMk
      (ModuleCat.ofHom (LinearMap.fst ℂ W W ∘ₗ pairModLin ψ ∘ₗ LinearMap.inl ℂ V V)), ?_⟩
    exact Mod.hom_ext _ _ (hom_ext' fun (v : V × V) => (pairMod_hom_eq ψ v).symm)

section EssSurj

variable (P : Mod (FDRep ℂ Z2) funA)

def smulL (r : ℂ × ℂ) : P.X →ₗ[ℂ] P.X := (γM P).hom.hom.hom ∘ₗ TensorProduct.mk ℂ _ _ r

abbrev fibre : FGModuleCat.{0} ℂ :=
  FGModuleCat.of ℂ (LinearMap.range (smulL P (1, 0)))

theorem e1_mul (r : ℂ × ℂ) : ((1, 0) : ℂ × ℂ) * r = r.1 • ((1, 0) : ℂ × ℂ) := by
  rw [_root_.mul_comm, mul_e₁]

theorem msmul_fibre (r : ℂ × ℂ) (w : fibre P) : msmul P r w.1 = r.1 • w.1 := by
  obtain ⟨_, ⟨x, rfl⟩⟩ := w
  change msmul P r (msmul P (1, 0) x) = r.1 • msmul P (1, 0) x
  rw [← msmul_mul, mul_e₁, msmul_smul_left]

theorem msmul_e1_ρ_fibre (w : fibre P) :
    msmul P (1, 0) (P.X.ρ gen w.1) = 0 := by
  have moved := msmul_ρ P (0, 1) w.1
  rw [swapRep_gen, msmul_fibre P _ w] at moved
  refine moved.symm.trans ?_
  simp

def fibreLin :
    (fibre P × fibre P) →ₗ[ℂ] P.X :=
  (LinearMap.range (smulL P (1, 0))).subtype.coprod
    (P.X.ρ gen ∘ₗ (LinearMap.range (smulL P (1, 0))).subtype)

def fibreInvLin :
    P.X →ₗ[ℂ] (fibre P × fibre P) :=
  (smulL P (1, 0)).rangeRestrict.prod
    ((smulL P (1, 0)).rangeRestrict ∘ₗ P.X.ρ gen)

theorem fibreLin_apply (w : fibre P × fibre P) :
    fibreLin P w = w.1.1 + P.X.ρ gen w.2.1 := rfl

theorem fibreInvLin_apply_fst (x : P.X) : ((fibreInvLin P x).1 : P.X) = msmul P (1, 0) x := rfl

theorem fibreInvLin_apply_snd (x : P.X) :
    ((fibreInvLin P x).2 : P.X) = msmul P (1, 0) (P.X.ρ gen x) := rfl

def fibreIso :
    pairObj (fibre P) ≅ P.X where
  hom := mkHom (fibreLin P) (fun w => by
    change fibreLin P (w.2, w.1) = P.X.ρ gen (fibreLin P w)
    rw [fibreLin_apply, fibreLin_apply,
      map_add, ρ_ρ, add_comm])
  inv := mkHom (fibreInvLin P) (fun x => by
    change fibreInvLin P (P.X.ρ gen x) = swapRep _ gen (fibreInvLin P x)
    rw [swapRep_gen]
    ext
    · rfl
    · change msmul P (1, 0) (P.X.ρ gen (P.X.ρ gen x)) = msmul P (1, 0) x
      rw [ρ_ρ])
  hom_inv_id := hom_ext' fun w => by
    change fibreInvLin P (fibreLin P w) = w
    ext
    · rw [fibreInvLin_apply_fst, fibreLin_apply]
      rw [msmul_add_right, msmul_fibre, msmul_e1_ρ_fibre]
      simp
    · rw [fibreInvLin_apply_snd, fibreLin_apply]
      rw [map_add, ρ_ρ, msmul_add_right, msmul_fibre, msmul_e1_ρ_fibre]
      simp
  inv_hom_id := hom_ext' fun x => by
    have unit_split : ((1, 0) : ℂ × ℂ) + (((1, 0) : ℂ × ℂ).2, ((1, 0) : ℂ × ℂ).1) = 1 := by
      ext <;> simp
    change fibreLin P (fibreInvLin P x) = x
    rw [fibreLin_apply, fibreInvLin_apply_fst, fibreInvLin_apply_snd]
    rw [msmul_ρ, ρ_ρ, swapRep_gen, ← msmul_add_left, unit_split]
    exact msmul_one P x

theorem fibreIso_smul :
    (pairMod (fibre P)).mod.smul ≫ (fibreIso P).hom =
      funA ◁ (fibreIso P).hom ≫ γM P := by
  refine tensor_ext fun (r : ℂ × ℂ) (w : fibre P × fibre P) => ?_
  change fibreLin P (r.1 • w.1, r.2 • w.2) = msmul P r (fibreLin P w)
  rw [fibreLin_apply, fibreLin_apply, msmul_add_right, msmul_fibre]
  rw [← ρ_ρ P.X (msmul P r _), msmul_ρ, ρ_ρ, msmul_fibre, swapRep_gen]
  simp

def fibreModIso :
    pairFunctor.obj (fibre P) ≅ P where
  hom := Mod.Hom.mk' (fibreIso P).hom (fibreIso_smul P)
  inv := Mod.Hom.mk' (fibreIso P).inv
    (smul_inv_aux _ _ _ _ (fibreIso_smul P)
      (fibreIso P).hom_inv_id (fibreIso P).inv_hom_id)
  hom_inv_id := Mod.hom_ext _ _ (fibreIso P).hom_inv_id
  inv_hom_id := Mod.hom_ext _ _ (fibreIso P).inv_hom_id

end EssSurj

instance :
    pairFunctor.EssSurj where
  mem_essImage P := ⟨fibre P, ⟨fibreModIso P⟩⟩

instance :
    pairFunctor.IsEquivalence where

def pairEquivalence :
    FGModuleCat.{0} ℂ ≌ Mod (FDRep ℂ Z2) funA :=
  pairFunctor.asEquivalence

section Tensor

variable (U T : FGModuleCat.{0} ℂ)

abbrev dg (E : Type) [AddCommGroup E] [Module ℂ E] : E →ₗ[ℂ] E × E :=
  LinearMap.id.prod LinearMap.id

def π0Lin :
    (U × U) ⊗[ℂ] (T × T) →ₗ[ℂ] (U ⊗[ℂ] T) × (U ⊗[ℂ] T) :=
  (TensorProduct.map (LinearMap.fst ℂ U U) (LinearMap.fst ℂ T T)).prod
    (TensorProduct.map (LinearMap.snd ℂ U U) (LinearMap.snd ℂ T T))

@[simp]
theorem π0Lin_tmul (u : U × U) (v : T × T) :
    π0Lin U T (u ⊗ₜ v) = (u.1 ⊗ₜ v.1, u.2 ⊗ₜ v.2) := rfl

def sLin :
    (U ⊗[ℂ] T) × (U ⊗[ℂ] T) →ₗ[ℂ] (U × U) ⊗[ℂ] (T × T) :=
  (TensorProduct.map (LinearMap.inl ℂ U U) (dg T)).coprod
    (TensorProduct.map (LinearMap.inr ℂ U U) (dg T))

theorem sLin_apply (m n : U ⊗[ℂ] T) :
    sLin U T (m, n) =
      TensorProduct.map (LinearMap.inl ℂ U U) (dg T) m +
        TensorProduct.map (LinearMap.inr ℂ U U) (dg T) n := rfl

theorem pairTT_ext {E : Type} [AddCommGroup E] [Module ℂ E]
    {k l : (U ⊗[ℂ] T) × (U ⊗[ℂ] T) →ₗ[ℂ] E}
    (on_left : ∀ (a : U) (b : T), k (a ⊗ₜ b, 0) = l (a ⊗ₜ b, 0))
    (on_right : ∀ (a : U) (b : T), k (0, a ⊗ₜ b) = l (0, a ⊗ₜ b)) : k = l := by
  exact LinearMap.prod_ext (TensorProduct.ext' on_left) (TensorProduct.ext' on_right)

def tLin :
    (U × U) ⊗[ℂ] (T × T) →ₗ[ℂ] ((U × U) ⊗[ℂ] (ℂ × ℂ)) ⊗[ℂ] (T × T) :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ
      (fun u v => (u ⊗ₜ ((1, 0) : ℂ × ℂ)) ⊗ₜ dg T v.1 + (u ⊗ₜ ((0, 1) : ℂ × ℂ)) ⊗ₜ dg T v.2)
      (fun u u' v => by simp only [add_tmul]; abel)
      (fun c u v => by simp only [← smul_tmul', smul_add])
      (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add, map_add, tmul_add]; abel)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, tmul_smul, smul_add]))

@[simp]
theorem tLin_tmul (u : U × U) (v : T × T) : tLin U T (u ⊗ₜ v) =
    (u ⊗ₜ ((1, 0) : ℂ × ℂ)) ⊗ₜ dg T v.1 + (u ⊗ₜ ((0, 1) : ℂ × ℂ)) ⊗ₜ dg T v.2 := rfl

def π0 :
    pairObj U ⊗ pairObj T ⟶ pairObj (U ⊗ T) :=
  mkHom (π0Lin U T) (fun t => by
    refine LinearMap.congr_fun (f := π0Lin U T ∘ₗ (pairObj U ⊗ pairObj T).ρ gen)
      (g := swapRep (U ⊗[ℂ] T) gen ∘ₗ π0Lin U T) (TensorProduct.ext' fun u v => ?_) t
    change π0Lin U T (swapRep U gen u ⊗ₜ swapRep T gen v) = swapRep _ gen (π0Lin U T (u ⊗ₜ v))
    simp only [π0Lin_tmul, swapRep_gen])

theorem π0_apply (u : U × U) (v : T × T) :
    (π0 U T).hom.hom.hom (u ⊗ₜ v) = (u.1 ⊗ₜ v.1, u.2 ⊗ₜ v.2) := rfl

def sHom :
    pairObj (U ⊗ T) ⟶ pairObj U ⊗ pairObj T :=
  mkHom (sLin U T) (fun t => by
    refine LinearMap.congr_fun (f := sLin U T ∘ₗ swapRep (U ⊗[ℂ] T) gen)
      (g := TensorProduct.map (swapRep U gen) (swapRep T gen) ∘ₗ sLin U T)
      (pairTT_ext U T (fun a b => ?_) (fun a b => ?_)) t <;>
    simp [sLin_apply, swapRep_gen])

def tHom :
    pairObj U ⊗ pairObj T ⟶ (pairObj U ⊗ funA) ⊗ pairObj T :=
  mkHom (tLin U T) (fun t => by
    refine LinearMap.congr_fun (f := tLin U T ∘ₗ (pairObj U ⊗ pairObj T).ρ gen)
      (g := TensorProduct.map (TensorProduct.map (swapRep U gen) (swapRep ℂ gen))
        (swapRep T gen) ∘ₗ tLin U T) (TensorProduct.ext' fun u v => ?_) t
    change tLin U T (swapRep U gen u ⊗ₜ swapRep T gen v) = _
    simp [swapRep_gen, add_comm])

abbrev fTop :
    (pairObj U ⊗ funA) ⊗ pairObj T ⟶ pairObj U ⊗ pairObj T :=
  (toBimod isFunctionAlgebra_funA (pairMod U)).actRight ▷ (pairMod T).X

abbrev gBot :
    (pairObj U ⊗ funA) ⊗ pairObj T ⟶ pairObj U ⊗ pairObj T :=
  (α_ _ _ _).hom ≫ (pairMod U).X ◁ (toBimod isFunctionAlgebra_funA (pairMod T)).actLeft

theorem t_gBot : tHom U T ≫ gBot U T = 𝟙 _ := by
  refine tensor_ext fun (u : U × U) (v : T × T) => ?_
  change (gBot U T).hom.hom.hom (tLin U T (u ⊗ₜ v)) = u ⊗ₜ v
  rw [tLin_tmul, map_add]
  change u ⊗ₜ pairSmulLin T (((1, 0) : ℂ × ℂ) ⊗ₜ dg T v.1) +
    u ⊗ₜ pairSmulLin T (((0, 1) : ℂ × ℂ) ⊗ₜ dg T v.2) = u ⊗ₜ v
  rw [← tmul_add]
  congr 1
  simp

theorem t_fTop : tHom U T ≫ fTop U T = π0 U T ≫ sHom U T := by
  refine tensor_ext fun (u : U × U) (v : T × T) => ?_
  change (fTop U T).hom.hom.hom (tLin U T (u ⊗ₜ v)) = sLin U T (π0Lin U T (u ⊗ₜ v))
  rw [tLin_tmul, map_add]
  change pairSmulLin U (((1, 0) : ℂ × ℂ) ⊗ₜ u) ⊗ₜ dg T v.1 +
    pairSmulLin U (((0, 1) : ℂ × ℂ) ⊗ₜ u) ⊗ₜ dg T v.2 = _
  simp [sLin_apply]

theorem fTop_π0 : fTop U T ≫ π0 U T = gBot U T ≫ π0 U T := by
  refine tensor_ext₃ fun (u : U × U) (r : ℂ × ℂ) (v : T × T) => ?_
  change π0Lin U T (pairSmulLin U (r ⊗ₜ u) ⊗ₜ v) = π0Lin U T (u ⊗ₜ pairSmulLin T (r ⊗ₜ v))
  simp [smul_tmul]

theorem s_π0 : sHom U T ≫ π0 U T = 𝟙 _ := by
  ext : 2
  refine pairTT_ext U T (fun a b => ?_) (fun a b => ?_) <;>
  · change π0Lin U T (sLin U T _) = _
    simp [sLin_apply]

theorem tensorπ_eq :
    tensorπ isFunctionAlgebra_funA (pairMod U) (pairMod T) =
      π0 U T ≫ sHom U T ≫ tensorπ isFunctionAlgebra_funA (pairMod U) (pairMod T) := by
  change coequalizer.π (fTop U T) (gBot U T) =
    π0 U T ≫ sHom U T ≫ coequalizer.π (fTop U T) (gBot U T)
  calc
    coequalizer.π (fTop U T) (gBot U T)
      = (tHom U T ≫ gBot U T) ≫ coequalizer.π (fTop U T) (gBot U T) := by
        rw [t_gBot, Category.id_comp]
    _ = tHom U T ≫ fTop U T ≫ coequalizer.π (fTop U T) (gBot U T) := by
        rw [Category.assoc,
          coequalizer.condition]
    _ = π0 U T ≫ sHom U T ≫ coequalizer.π (fTop U T) (gBot U T) := by
        rw [← Category.assoc, t_fTop,
          Category.assoc]

def descHom :
    (tensorObj isFunctionAlgebra_funA (pairMod U) (pairMod T)).X ⟶ pairObj (U ⊗ T) :=
  coequalizer.desc (π0 U T) (fTop_π0 U T)

@[reassoc]
theorem tensorπ_desc :
    tensorπ isFunctionAlgebra_funA (pairMod U) (pairMod T) ≫ descHom U T = π0 U T :=
  coequalizer.π_desc _ _

theorem pairA_ext {W : FDRep ℂ Z2} {k l : funA ⊗ pairObj (U ⊗ T) ⟶ W}
    (on_left : ∀ (r : ℂ × ℂ) (a : U) (b : T),
      k.hom.hom.hom (r ⊗ₜ ((a ⊗ₜ[ℂ] b, 0) : (U ⊗[ℂ] T) × (U ⊗[ℂ] T))) =
        l.hom.hom.hom (r ⊗ₜ ((a ⊗ₜ[ℂ] b, 0) : (U ⊗[ℂ] T) × (U ⊗[ℂ] T))))
    (on_right : ∀ (r : ℂ × ℂ) (a : U) (b : T),
      k.hom.hom.hom (r ⊗ₜ ((0, a ⊗ₜ[ℂ] b) : (U ⊗[ℂ] T) × (U ⊗[ℂ] T))) =
        l.hom.hom.hom (r ⊗ₜ ((0, a ⊗ₜ[ℂ] b) : (U ⊗[ℂ] T) × (U ⊗[ℂ] T)))) :
    k = l :=
  tensor_ext fun r t => LinearMap.congr_fun
    (f := k.hom.hom.hom ∘ₗ TensorProduct.mk ℂ (ℂ × ℂ) ((U ⊗[ℂ] T) × (U ⊗[ℂ] T)) r)
    (g := l.hom.hom.hom ∘ₗ TensorProduct.mk ℂ (ℂ × ℂ) ((U ⊗[ℂ] T) × (U ⊗[ℂ] T)) r)
    (pairTT_ext U T (on_left r) (on_right r)) t

theorem smul_s :
    pairSmul (U ⊗ T) ≫ sHom U T =
      funA ◁ sHom U T ≫ (α_ _ _ _).inv ≫ pairSmul U ▷ pairObj T := by
  refine pairA_ext U T (fun r a b => ?_) (fun r a b => ?_)
  · have section_val : sLin U T (a ⊗ₜ[ℂ] b, 0) =
        ((a, 0) : U × U) ⊗ₜ[ℂ] ((b, b) : T × T) := by
      simp [sLin_apply]
    change sLin U T (pairSmulLin (U ⊗[ℂ] T) (r ⊗ₜ (a ⊗ₜ[ℂ] b, 0))) =
      (pairSmul U ▷ pairObj T).hom.hom.hom ((α_ funA (pairObj U) (pairObj T)).inv.hom.hom.hom
        (r ⊗ₜ sLin U T (a ⊗ₜ[ℂ] b, 0)))
    rw [section_val]
    change _ = pairSmulLin U (r ⊗ₜ ((a, 0) : U × U)) ⊗ₜ[ℂ] ((b, b) : T × T)
    simp [sLin_apply, smul_tmul']
  · have section_val : sLin U T (0, a ⊗ₜ[ℂ] b) =
        ((0, a) : U × U) ⊗ₜ[ℂ] ((b, b) : T × T) := by
      simp [sLin_apply]
    change sLin U T (pairSmulLin (U ⊗[ℂ] T) (r ⊗ₜ (0, a ⊗ₜ[ℂ] b))) =
      (pairSmul U ▷ pairObj T).hom.hom.hom ((α_ funA (pairObj U) (pairObj T)).inv.hom.hom.hom
        (r ⊗ₜ sLin U T (0, a ⊗ₜ[ℂ] b)))
    rw [section_val]
    change _ = pairSmulLin U (r ⊗ₜ ((0, a) : U × U)) ⊗ₜ[ℂ] ((b, b) : T × T)
    simp [sLin_apply, smul_tmul']

end Tensor

section TensorIso

variable (X Y : FGModuleCat.{0} ℂ)

theorem tensorπ_ext {W : FDRep ℂ Z2}
    {k l : (tensorObj isFunctionAlgebra_funA (pairMod X) (pairMod Y)).X ⟶ W}
    (agree : tensorπ isFunctionAlgebra_funA (pairMod X) (pairMod Y) ≫ k =
      tensorπ isFunctionAlgebra_funA (pairMod X) (pairMod Y) ≫ l) :
    k = l :=
  coequalizer.hom_ext agree

variable (M N : FGModuleCat.{0} ℂ)

theorem tensorIso_smul :
    pairSmul (M ⊗ N) ≫
        sHom M N ≫ tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N) =
      funA ◁ (sHom M N ≫
          tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N)) ≫
        (tensorObj isFunctionAlgebra_funA (pairMod M) (pairMod N)).mod.smul := by
  have slide := Bimod.TensorBimod.whiskerLeft_π_actLeft
    (toBimod isFunctionAlgebra_funA (pairMod M))
    (toBimod isFunctionAlgebra_funA (pairMod N))
  rw [← Category.assoc, smul_s, MonoidalCategory.whiskerLeft_comp]
  rw [Category.assoc, Category.assoc, Category.assoc]
  erw [slide]
  rfl

theorem tensorIso_hom_inv :
    (sHom M N ≫ tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N)) ≫ descHom M N = 𝟙 _ :=
  calc (sHom M N ≫ tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N)) ≫ descHom M N
      = sHom M N ≫ tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N) ≫ descHom M N :=
        Category.assoc _ _ _
    _ = sHom M N ≫ π0 M N := by rw [tensorπ_desc]
    _ = 𝟙 _ := s_π0 M N

theorem tensorIso_inv_hom :
    descHom M N ≫ sHom M N ≫ tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N) = 𝟙 _ := by
  refine tensorπ_ext M N ?_
  rw [tensorπ_desc_assoc]
  exact (tensorπ_eq M N).symm.trans (Category.comp_id _).symm

def tensorIsoP :
    pairMod (M ⊗ N) ≅
      tensorObj isFunctionAlgebra_funA (pairMod M) (pairMod N) where
  hom :=
    Mod.Hom.mk' (sHom M N ≫ tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N))
      (tensorIso_smul M N)
  inv :=
    Mod.Hom.mk' (descHom M N)
      (smul_inv_aux _ _ _ _ (tensorIso_smul M N)
        (tensorIso_hom_inv M N) (tensorIso_inv_hom M N))
  hom_inv_id := Mod.hom_ext _ _ <| tensorIso_hom_inv M N
  inv_hom_id := Mod.hom_ext _ _ <| tensorIso_inv_hom M N

@[reassoc]
theorem π_inv :
    tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N) ≫ (tensorIsoP M N).inv.hom =
      π0 M N :=
  tensorπ_desc M N

theorem tensorIsoP_hom_hom :
    (tensorIsoP M N).hom.hom =
      sHom M N ≫ tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N) :=
  rfl

end TensorIso

def unitHom :
    pairObj (𝟙_ (FGModuleCat.{0} ℂ)) ⟶ funA :=
  mkHom LinearMap.id (fun _ => rfl)

def unitInv :
    funA ⟶ pairObj (𝟙_ (FGModuleCat.{0} ℂ)) :=
  mkHom LinearMap.id (fun _ => rfl)

theorem unitHom_smul :
    pairSmul (𝟙_ (FGModuleCat.{0} ℂ)) ≫ unitHom =
      funA ◁ unitHom ≫ (Mod.regular funA).mod.smul := by
  refine tensor_ext fun (r : ℂ × ℂ) (s : ℂ × ℂ) => ?_
  change ((r.1 • s.1, r.2 • s.2) : ℂ × ℂ) = r * s
  rfl

def unitIsoP :
    pairMod (𝟙_ (FGModuleCat.{0} ℂ)) ≅ Mod.regular funA where
  hom :=
    Mod.Hom.mk' unitHom
      unitHom_smul
  inv :=
    Mod.Hom.mk' unitInv
      (smul_inv_aux _ _ _ _ unitHom_smul
        (hom_ext' fun _ => rfl)
        (hom_ext' fun _ => rfl))
  hom_inv_id := Mod.hom_ext _ _ <| hom_ext' fun _ => rfl
  inv_hom_id := Mod.hom_ext _ _ <| hom_ext' fun _ => rfl

instance :
    HasFiniteBiproducts (FGModuleCat.{0} ℂ) :=
  Abelian.hasFiniteBiproducts

theorem isZero_tensor_left {M N : FGModuleCat.{0} ℂ} (zM : IsZero M) : IsZero (M ⊗ N) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have id_zero : 𝟙 M = 0 := zM.eq_of_src _ _
  rw [← id_whiskerRight, id_zero, MonoidalPreadditive.zero_whiskerRight]

theorem isZero_tensor_right {M N : FGModuleCat.{0} ℂ} (zN : IsZero N) : IsZero (M ⊗ N) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have id_zero : 𝟙 N = 0 := zN.eq_of_src _ _
  rw [← whiskerLeft_id, id_zero, MonoidalPreadditive.whiskerLeft_zero]

theorem eq_zero_of_isZero {M : FGModuleCat.{0} ℂ} (zM : IsZero M) (m : M) : m = 0 := by
  have id_zero : 𝟙 M = 0 := zM.eq_of_src _ _
  exact congrArg (fun t : M ⟶ M => t.hom.hom m) id_zero

def pairGrading :
    MonoidalCategory.GroupGrading Z2 (FGModuleCat.{0} ℂ) where
  component k M := k = 1 ∨ IsZero M
  isClosedUnderIsomorphisms _ := ⟨fun e he => he.imp id (fun z => z.of_iso e.symm)⟩
  containsZero _ :=
    ⟨_, isZero_zero (FGModuleCat.{0} ℂ),
      Or.inr (isZero_zero _)⟩
  hom_eq_zero {k l} distinct {M N} inM inN p := by
    obtain rfl | zM := inM
    · obtain rfl | zN := inN
      · exact (distinct rfl).elim
      · exact zN.eq_of_tgt _ _
    · exact zM.eq_of_src _ _
  exists_iso_biproduct M :=
    letI : Unique ({1} : Finset Z2) :=
      ⟨⟨⟨1, Finset.mem_singleton_self _⟩⟩, fun i => Subtype.ext (Finset.mem_singleton.1 i.2)⟩
    ⟨{1}, fun _ => M, fun i => Or.inl (Finset.mem_singleton.1 i.2),
      ⟨(biproductUniqueIso fun _ : ({1} : Finset Z2) => M).symm⟩⟩
  tensor_mem {k l M N} inM inN := by
    obtain rfl | zM := inM
    · obtain rfl | zN := inN
      · exact Or.inl (_root_.mul_one 1)
      · exact Or.inr (isZero_tensor_right zN)
    · exact Or.inr (isZero_tensor_left zM)

theorem pair_component_iff (k : Z2) (M : FGModuleCat.{0} ℂ) :
    pairGrading.component k M ↔
      Deequivariantization.component funAlg k (pairFunctor.obj M) := by
  constructor
  · intro graded
    refine tensor_ext fun (r : ℂ × ℂ) (w : M × M) => ?_
    change pairSmulLin M (r ⊗ₜ w) = pairSmulLin M (swapRep ℂ k r ⊗ₜ w)
    rcases graded with rfl | zM
    · rw [swapRep_one]
    · have w_zero : w = 0 :=
        Prod.ext (eq_zero_of_isZero zM _) (eq_zero_of_isZero zM _)
      rw [w_zero, tmul_zero, tmul_zero]
  · intro twisted
    obtain rfl | rfl := z2_cases k
    · exact Or.inl rfl
    · refine Or.inr ((IsZero.iff_id_eq_zero M).2 ?_)
      ext m
      have at_m := congrArg (fun t => t.hom.hom.hom
        ((((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] ((m, 0) : M × M)) : (ℂ × ℂ) ⊗[ℂ] (M × M))) twisted
      change pairSmulLin M (((1, 0) : ℂ × ℂ) ⊗ₜ ((m, 0) : M × M)) =
        pairSmulLin M (swapRep ℂ gen (1, 0) ⊗ₜ ((m, 0) : M × M)) at at_m
      rw [swapRep_gen] at at_m
      simp at at_m
      exact at_m

theorem π0_natural {M M' N N' : FGModuleCat.{0} ℂ} (p : M ⟶ M') (q : N ⟶ N') :
    π0 M N ≫ pairHom (p ⊗ₘ q) =
      (pairHom p ⊗ₘ pairHom q) ≫ π0 M' N' :=
  tensor_ext fun _ _ => rfl

theorem law_natural {M M' N N' : FGModuleCat.{0} ℂ} (p : M ⟶ M') (q : N ⟶ N') :
    tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N) ≫
        ((tensorIsoP M N).inv ≫
          pairModHom (p ⊗ₘ q) ≫ (tensorIsoP M' N').hom).hom =
      (pairHom p ⊗ₘ pairHom q) ≫
        tensorπ isFunctionAlgebra_funA (pairMod M') (pairMod N') := by
  rw [Mod.comp_hom', Mod.comp_hom',
    π_inv_assoc, tensorIsoP_hom_hom]
  change π0 M N ≫ pairHom (p ⊗ₘ q) ≫
    sHom M' N' ≫ tensorπ isFunctionAlgebra_funA (pairMod M') (pairMod N') = _
  rw [reassoc_of% (π0_natural p q), ← tensorπ_eq]

theorem law_assoc (L M N : FGModuleCat.{0} ℂ) :
    (tensorπ isFunctionAlgebra_funA (pairMod L) (pairMod M) ≫
          (tensorIsoP L M).inv.hom) ▷ pairObj N ≫
        tensorπ isFunctionAlgebra_funA (pairMod (L ⊗ M)) (pairMod N) ≫
          ((tensorIsoP (L ⊗ M) N).inv ≫ pairModHom (α_ L M N).hom).hom =
      (α_ _ _ _).hom ≫
        pairObj L ◁ (tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N) ≫
          (tensorIsoP M N).inv.hom) ≫
        tensorπ isFunctionAlgebra_funA (pairMod L) (pairMod (M ⊗ N)) ≫
          (tensorIsoP L (M ⊗ N)).inv.hom := by
  rw [π_inv, π_inv,
    Mod.comp_hom', π_inv_assoc, π_inv]
  refine tensor_ext₃ fun _ _ _ => ?_
  rfl

theorem law_leftUnitor (M : FGModuleCat.{0} ℂ) :
    tensorπ isFunctionAlgebra_funA (pairMod (𝟙_ _)) (pairMod M) ≫
        ((tensorIsoP (𝟙_ _) M).inv ≫ pairModHom (λ_ M).hom).hom =
      unitIsoP.hom.hom ▷ pairObj M ≫ pairSmul M := by
  rw [Mod.comp_hom', π_inv_assoc]
  refine tensor_ext fun _ _ => ?_
  rfl

theorem law_rightUnitor (M : FGModuleCat.{0} ℂ) :
    tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod (𝟙_ _)) ≫
        ((tensorIsoP M (𝟙_ _)).inv ≫ pairModHom (ρ_ M).hom).hom =
      pairObj M ◁ unitIsoP.hom.hom ≫
        (β_ (pairObj M) funA).hom ≫ pairSmul M := by
  rw [Mod.comp_hom', π_inv_assoc]
  refine tensor_ext fun _ _ => ?_
  rfl

def pairTannakianGrading :
    TannakianGrading funAlg (FGModuleCat.{0} ℂ) where
  toGroupGrading := pairGrading
  equivalence := pairEquivalence
  map_add _ _ := rfl
  map_smul _ _ := rfl
  tensorIso := tensorIsoP
  unitIso := unitIsoP
  tensorIso_natural p q := law_natural p q
  tensorIso_assoc := law_assoc
  tensorIso_leftUnitor :=
    law_leftUnitor
  tensorIso_rightUnitor :=
    law_rightUnitor
  component_iff :=
    pair_component_iff

section IdentityAction

open
  Functor.LaxMonoidal
  Functor.OplaxMonoidal

abbrev idAct :
    MonoidalCategory.TensorAction ℂ Z2 (FGModuleCat.{0} ℂ) :=
  MonoidalCategory.TensorAction.identityAction
    ℂ Z2 (FGModuleCat.{0} ℂ)

@[simp]
theorem unitLax_μ' (M N : FGModuleCat.{0} ℂ) :
    μ (𝟙_ (LaxMonoidalFunctor (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ))).toFunctor M N =
      𝟙 _ :=
  rfl

@[simp]
theorem idAct_μ_app (k l : Z2) (M : FGModuleCat.{0} ℂ) :
    (μ idAct.action ⟨k⟩ ⟨l⟩).hom.app M = 𝟙 _ :=
  rfl

@[simp]
theorem idAct_δ_app (k l : Z2) (M : FGModuleCat.{0} ℂ) :
    (δ idAct.action ⟨k⟩ ⟨l⟩).hom.app M = 𝟙 _ :=
  rfl

@[simp]
theorem idAct_obj_μ (k : Z2) (M N : FGModuleCat.{0} ℂ) :
    μ (idAct.action.obj ⟨k⟩).toFunctor M N = 𝟙 _ :=
  rfl

@[simp]
theorem idAct_obj_map (k : Z2) {M N : FGModuleCat.{0} ℂ} (p : M ⟶ N) :
    (idAct.action.obj ⟨k⟩).map p = p :=
  rfl

@[simp]
theorem idAct_map_app {k l : Discrete Z2} (p : k ⟶ l) (M : FGModuleCat.{0} ℂ) :
    (idAct.action.map p).hom.app M = 𝟙 _ :=
  rfl

end IdentityAction

theorem π0_braiding (M N : FGModuleCat.{0} ℂ) :
    π0 M N ≫ pairHom (β_ M N).hom =
      (β_ (pairObj N) (pairObj M)).inv ≫ π0 N M :=
  tensor_ext fun _ _ => rfl

theorem law_braiding_one (M N : FGModuleCat.{0} ℂ) :
    tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N) ≫
        ((tensorIsoP M N).inv ≫
          pairModHom ((β_ M N).hom ≫ 𝟙 N ▷ M) ≫ (tensorIsoP N M).hom).hom =
      (β_ (pairObj N) (pairObj M)).inv ≫
        tensorπ isFunctionAlgebra_funA (pairMod N) (pairMod M) := by
  rw [Mod.comp_hom', Mod.comp_hom',
    π_inv_assoc, tensorIsoP_hom_hom]
  change π0 M N ≫ pairHom ((β_ M N).hom ≫ 𝟙 N ▷ M) ≫
    sHom N M ≫ tensorπ isFunctionAlgebra_funA (pairMod N) (pairMod M) = _
  rw [id_whiskerRight, Category.comp_id, reassoc_of% (π0_braiding M N), ← tensorπ_eq]

theorem law_actionIso_tensor (k : Z2) (M N : FGModuleCat.{0} ℂ) :
    tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N) ≫
        ((tensorIsoP M N).inv ≫ pairModHom (𝟙 (M ⊗ N))).hom ≫
          (rhoIso (pairObj (M ⊗ N)) k).hom =
      ((rhoIso (pairObj M) k).hom ⊗ₘ (rhoIso (pairObj N) k).hom) ≫
        tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N) ≫
          (tensorIsoP M N).inv.hom := by
  rw [Mod.comp_hom', Category.assoc,
    π_inv_assoc, π_inv]
  refine tensor_ext fun (m : M × M) (n : N × N) => ?_
  exact (hom_ρ_apply (π0 M N) k (m ⊗ₜ n)).symm

theorem law_braiding_free {k : Z2} {M : FGModuleCat.{0} ℂ} (inM : k = 1 ∨ IsZero M)
    (N : FGModuleCat.{0} ℂ) (S : FDRep ℂ Z2) (θ : S ⟶ pairObj N) :
    pairObj M ◁ θ ≫
        tensorπ isFunctionAlgebra_funA (pairMod M) (pairMod N) ≫
          ((tensorIsoP M N).inv ≫ pairModHom (β_ M N).hom ≫ (tensorIsoP N M).hom).hom =
      (β_ S (pairObj M)).inv ≫
        (θ ≫ (rhoIso (pairObj N) k).inv) ▷ pairObj M ≫
          tensorπ isFunctionAlgebra_funA (pairMod N) (pairMod M) := by
  have exchange : pairObj M ◁ θ ≫ π0 M N ≫ pairHom (β_ M N).hom =
      (β_ S (pairObj M)).inv ≫
        (θ ≫ (rhoIso (pairObj N) k).inv) ▷ pairObj M ≫ π0 N M := by
    rw [π0_braiding, ← Category.assoc,
      BraidedCategory.braiding_inv_naturality_right, Category.assoc]
    congr 1
    obtain rfl | zM := inM
    · have trivial_rho : (rhoIso (pairObj N) 1).inv = 𝟙 _ := hom_ext' fun n => by
        change (pairObj N).ρ 1⁻¹ n = n
        rw [z2_inv, map_one, Module.End.one_apply]
      rw [trivial_rho, Category.comp_id]
    · refine tensor_ext fun (s : S) (m : M × M) => ?_
      have m_zero : m = 0 :=
        Prod.ext (eq_zero_of_isZero zM _) (eq_zero_of_isZero zM _)
      rw [m_zero, tmul_zero, map_zero, map_zero]
  rw [Mod.comp_hom', Mod.comp_hom',
    π_inv_assoc, tensorIsoP_hom_hom]
  conv_rhs => rw [tensorπ_eq N M]
  change pairObj M ◁ θ ≫ π0 M N ≫ pairHom (β_ M N).hom ≫
    sHom N M ≫ tensorπ isFunctionAlgebra_funA (pairMod N) (pairMod M) = _
  rw [reassoc_of% exchange]

end
  QT.Witnesses.CategoryTheory.Monoidal.Fusion.CrossedBraided

end
