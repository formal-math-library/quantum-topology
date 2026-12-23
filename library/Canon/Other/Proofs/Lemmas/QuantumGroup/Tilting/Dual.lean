import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Lemmas.QuantumGroup.AntipodeBinomial
import Canon.Other.Proofs.Lemmas.QuantumGroup.SpecialisationWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Extension
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Tensor
import Canon.Other.Proofs.Lemmas.QuantumGroup.TrivialTilting
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Duality of Weyl filtrations

Passing to annihilators turns a chain of submodules of a module into one of its contragredient,
with contragredient quotients. Through a pivotal element a finite-dimensional module is the
contragredient of its dual, so duality exchanges Weyl and dual Weyl filtrations, and the tilting
modules are closed under duals and, once Weyl filtrations are, under tensor products.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

namespace IsContragredientOf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
  {Q V W : Type*} [AddCommGroup Q] [Module k Q] [Module H Q] [IsScalarTower k H Q]
  [AddCommGroup V] [Module k V] [Module H V] [IsScalarTower k H V]
  [AddCommGroup W] [Module k W] [Module H W] [IsScalarTower k H W]

/-- Two contragredients compose to the identity, through a pivotal element. -/
theorem nonempty_linearEquiv [FiniteDimensional k W] {g : H} (hg : IsPivotalElement k g)
    (hQ : IsContragredientOf k H Q V) (hV : IsContragredientOf k H V W) :
    Nonempty (Q ≃ₗ[H] W) := by
  obtain ⟨eQ, hQ⟩ := hQ
  obtain ⟨eV, hV⟩ := hV
  let Φ : Q ≃ₗ[k] W := (eQ.trans eV.symm.dualMap).trans (Module.evalEquiv k W).symm
  have key : ∀ x (f : Module.Dual k W), f (Φ x) = eQ x (eV.symm f) := fun x f => by
    simp [Φ]
  have hΦ : ∀ (h : H) x, Φ (h • x) =
      HopfAlgebra.antipode k (HopfAlgebra.antipode k h) • Φ x := fun h x => by
    refine Module.eval_apply_injective k (LinearMap.ext fun f => ?_)
    show f _ = f _
    let f' : Module.Dual k W :=
      f ∘ₗ Algebra.lsmul k k W (HopfAlgebra.antipode k (HopfAlgebra.antipode k h))
    have e : HopfAlgebra.antipode k h • eV.symm f = eV.symm f' := eV.injective <|
      LinearMap.ext fun w => by
        rw [hV, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        rfl
    rw [key, hQ, e, ← key]
    rfl
  obtain ⟨u, rfl⟩ := hg.isGroupLikeElem.isUnit
  let ψ : Q ≃+ W := Φ.toAddEquiv.trans (DistribMulAction.toAddEquiv W u⁻¹)
  refine ⟨ψ.toLinearEquiv fun h x => ?_⟩
  show (↑u⁻¹ : H) • Φ (h • x) = h • ((↑u⁻¹ : H) • Φ x)
  rw [hΦ, ← mul_smul, ← mul_smul]
  congr 1
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hg.mul_eq, mul_assoc, Units.mul_inv, mul_one]

section Chain

variable {e : Q ≃ₗ[k] Module.Dual k V}
  (he : ∀ (h : H) (x : Q) (v : V), e (h • x) v = e x (HopfAlgebra.antipode k h • v))
include he

/-- The elements of a contragredient that vanish on a submodule. -/
def annihilatorIn (A : Submodule H V) : Submodule H Q where
  carrier := {x | ∀ v ∈ A, e x v = 0}
  add_mem' {a b} ha hb v hv := by simp [ha v hv, hb v hv]
  zero_mem' v _ := by simp
  smul_mem' h x hx v hv := by rw [he]; exact hx _ (A.smul_mem _ hv)

omit [IsScalarTower k H Q] [IsScalarTower k H V] in
lemma mem_annihilatorIn {A : Submodule H V} {x : Q} :
    x ∈ annihilatorIn he A ↔ ∀ v ∈ A, e x v = 0 := Iff.rfl

omit [IsScalarTower k H Q] [IsScalarTower k H V] in
lemma annihilatorIn_anti {A B : Submodule H V} (h : A ≤ B) :
    annihilatorIn he B ≤ annihilatorIn he A := fun _ hx v hv => hx v (h hv)

omit [IsScalarTower k H Q] [IsScalarTower k H V] in
lemma annihilatorIn_bot : annihilatorIn he (⊥ : Submodule H V) = ⊤ := by
  refine eq_top_iff.2 fun x _ v hv => ?_
  rw [(Submodule.mem_bot H).1 hv, map_zero]

omit [IsScalarTower k H Q] [IsScalarTower k H V] in
lemma annihilatorIn_top : annihilatorIn he (⊤ : Submodule H V) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot H).2 (e.map_eq_zero_iff.1 ?_)
  exact LinearMap.ext fun v => hx v trivial

/-- The quotient of two annihilators is contragredient to the quotient of the submodules. -/
theorem isContragredientOf_annihilatorIn {A B : Submodule H V} (h : A ≤ B) :
    IsContragredientOf k H
      (↥(annihilatorIn he A) ⧸ (annihilatorIn he B).submoduleOf (annihilatorIn he A))
      (↥B ⧸ A.submoduleOf B) := by
  let q := (A.submoduleOf B).mkQ.restrictScalars k
  let res : ↥(annihilatorIn he A) →ₗ[k] Module.Dual k ↥B :=
    (B.subtype.restrictScalars k).dualMap ∘ₗ e.toLinearMap ∘ₗ
      (annihilatorIn he A).subtype.restrictScalars k
  have hres : ∀ (x : ↥(annihilatorIn he A)) (b : ↥B), res x b = e (x : Q) (b : V) := fun _ _ => rfl
  let p := (A.submoduleOf B).restrictScalars k
  let r : ↥(annihilatorIn he A) →ₗ[k] Module.Dual k (↥B ⧸ A.submoduleOf B) :=
    { toFun := fun x => (p.liftQ (res x) fun b hb => x.2 _ hb) ∘ₗ
        (Submodule.Quotient.restrictScalarsEquiv k (A.submoduleOf B)).symm.toLinearMap
      map_add' := fun x y => LinearMap.ext fun w => by
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        exact LinearMap.congr_fun (map_add res x y) b
      map_smul' := fun c x => LinearMap.ext fun w => by
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        exact LinearMap.congr_fun (map_smul res c x) b }
  have hr : ∀ (x : ↥(annihilatorIn he A)) (b : ↥B),
      r x (Submodule.Quotient.mk b) = e (x : Q) (b : V) := fun _ _ => rfl
  have hsurj : Function.Surjective r := fun f => by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (p := B.restrictScalars k) (f ∘ₗ q)
    have hgb : ∀ b : ↥B, g (b : V) = f (Submodule.Quotient.mk b) := fun b =>
      LinearMap.congr_fun hg b
    refine ⟨⟨e.symm g, fun v hv => ?_⟩, LinearMap.ext fun w => ?_⟩
    · rw [LinearEquiv.apply_symm_apply, show g v = g ((⟨v, h hv⟩ : ↥B) : V) from rfl, hgb,
        (Submodule.Quotient.mk_eq_zero _).2 (show (⟨v, h hv⟩ : ↥B) ∈ A.submoduleOf B from hv),
        map_zero]
    · obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [hr, LinearEquiv.apply_symm_apply, hgb]
  have hker : LinearMap.ker r =
      ((annihilatorIn he B).submoduleOf (annihilatorIn he A)).restrictScalars k := by
    ext x
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    show r x = 0 ↔ ∀ v ∈ B, e (x : Q) v = 0
    refine ⟨fun hx v hv => ?_, fun hx => LinearMap.ext fun w => ?_⟩
    · rw [show e (x : Q) v = r x (Submodule.Quotient.mk (⟨v, hv⟩ : ↥B)) from (hr x ⟨v, hv⟩).symm,
        hx, LinearMap.zero_apply]
    · obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [hr, LinearMap.zero_apply]
      exact hx _ b.2
  refine ⟨(Submodule.Quotient.restrictScalarsEquiv k _).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (r.quotKerEquivOfSurjective hsurj)),
    fun c x w => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
  simp only [LinearEquiv.trans_apply, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk, hr]
  exact he c (x : Q) (b : V)

/-- A chain of a module gives one of its contragredient, with contragredient quotients. -/
theorem exists_chain {m : ℕ} {S : Fin (m + 1) → Submodule H V} (h0 : S 0 = ⊥)
    (hm : S (Fin.last m) = ⊤) (hS : ∀ j : Fin m, S j.castSucc ≤ S j.succ) :
    ∃ T : Fin (m + 1) → Submodule H Q, T 0 = ⊥ ∧ T (Fin.last m) = ⊤ ∧
      ∀ j : Fin m, T j.castSucc ≤ T j.succ ∧ ∃ i : Fin m, IsContragredientOf k H
        (↥(T j.succ) ⧸ (T j.castSucc).submoduleOf (T j.succ))
        (↥(S i.succ) ⧸ (S i.castSucc).submoduleOf (S i.succ)) := by
  refine ⟨fun j => annihilatorIn he (S j.rev), by simp [hm, annihilatorIn_top he],
    by simp [h0, annihilatorIn_bot he], fun j => ?_⟩
  show annihilatorIn he (S j.castSucc.rev) ≤ annihilatorIn he (S j.succ.rev) ∧ ∃ i : Fin m,
    IsContragredientOf k H (↥(annihilatorIn he (S j.succ.rev)) ⧸
        (annihilatorIn he (S j.castSucc.rev)).submoduleOf (annihilatorIn he (S j.succ.rev)))
      (↥(S i.succ) ⧸ (S i.castSucc).submoduleOf (S i.succ))
  rw [Fin.rev_castSucc, Fin.rev_succ]
  exact ⟨annihilatorIn_anti he (hS _), j.rev, isContragredientOf_annihilatorIn he (hS _)⟩

end Chain

/-- A module isomorphic to the second of two contragredients is contragredient to the first. -/
theorem trans_linearEquiv (hQ : IsContragredientOf k H Q V) (e : W ≃ₗ[H] V) :
    IsContragredientOf k H Q W := by
  obtain ⟨d, hd⟩ := hQ
  exact ⟨d.trans (e.restrictScalars k).dualMap, fun h x w => by simp [hd]⟩

end IsContragredientOf

namespace LusztigSpecialisation

section Filtrations

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {Q V : Type*} [AddCommGroup Q] [Module k Q] [Module (LusztigSpecialisation D ζ) Q]
  [IsScalarTower k (LusztigSpecialisation D ζ) Q] [AddCommGroup V] [Module k V]
  [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- A contragredient of a module with a Weyl filtration has a dual Weyl filtration. -/
theorem HasWeylFiltration.hasDualWeylFiltration
    (hQ : IsContragredientOf k (LusztigSpecialisation D ζ) Q V)
    (hV : HasWeylFiltration D ζ V) : HasDualWeylFiltration D ζ Q := by
  obtain ⟨e, he⟩ := hQ
  obtain ⟨m, S, h0, hm, hS⟩ := hV
  obtain ⟨T, hT0, hTm, hT⟩ := IsContragredientOf.exists_chain he h0 hm fun j => (hS j).1
  refine ⟨m, T, hT0, hTm, fun j => ⟨(hT j).1, ?_⟩⟩
  obtain ⟨i, hi⟩ := (hT j).2
  obtain ⟨-, n, ⟨d⟩⟩ := hS i
  exact ⟨n, hi.trans_linearEquiv d.symm⟩

/-- A contragredient of a module with a dual Weyl filtration has a Weyl filtration, when Weyl
modules are finite-dimensional and there is a pivotal element. -/
theorem HasDualWeylFiltration.hasWeylFiltration {g : LusztigSpecialisation D ζ}
    (hg : IsPivotalElement k g) (hfin : ∀ n, Module.Finite k (WeylModule D ζ n))
    (hQ : IsContragredientOf k (LusztigSpecialisation D ζ) Q V)
    (hV : HasDualWeylFiltration D ζ V) : HasWeylFiltration D ζ Q := by
  obtain ⟨e, he⟩ := hQ
  obtain ⟨m, S, h0, hm, hS⟩ := hV
  obtain ⟨T, hT0, hTm, hT⟩ := IsContragredientOf.exists_chain he h0 hm fun j => (hS j).1
  refine ⟨m, T, hT0, hTm, fun j => ⟨(hT j).1, ?_⟩⟩
  obtain ⟨i, hi⟩ := (hT j).2
  obtain ⟨-, n, hn⟩ := hS i
  have := hfin n
  exact ⟨n, hi.nonempty_linearEquiv hg hn⟩

omit [Module k Q] [IsScalarTower k (LusztigSpecialisation D ζ) Q] [Module k V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] in
/-- Isomorphic modules have Weyl filtrations together. -/
theorem HasWeylFiltration.of_linearEquiv (e : V ≃ₗ[LusztigSpecialisation D ζ] Q)
    (h : HasWeylFiltration D ζ V) : HasWeylFiltration D ζ Q := by
  obtain ⟨m, S, h0, hm, hS⟩ := h
  refine ⟨m, fun j => (S j).map e.toLinearMap, by simp [h0],
    by simp [hm, Submodule.map_top, LinearMap.range_eq_top.2 e.surjective],
    fun j => ⟨Submodule.map_mono (hS j).1, ?_⟩⟩
  obtain ⟨n, ⟨d⟩⟩ := (hS j).2
  exact ⟨n, ⟨(Submodule.quotientMapEquivOfInjective e.toLinearMap e.injective _ _).trans d⟩⟩

end Filtrations

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  (X Y : FinDimModule k (LusztigSpecialisation D ζ))

/-- The dual module is contragredient to the module. -/
theorem isContragredientOf_rightDual :
    IsContragredientOf k (LusztigSpecialisation D ζ)
      (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) X :=
  ⟨LinearEquiv.refl k _, fun _ _ _ => rfl⟩

/-- Through a pivotal element a module is contragredient to its dual. -/
theorem isContragredientOf_self_rightDual {g : LusztigSpecialisation D ζ}
    (hg : IsPivotalElement k g) :
    IsContragredientOf k (LusztigSpecialisation D ζ) X
      (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) := by
  refine ⟨(LinearEquiv.ofBijective (X.action g)
    ((Module.End.isUnit_iff _).1 (hg.isGroupLikeElem.isUnit.map X.action))).trans
      (Module.evalEquiv k X), fun h x φ => ?_⟩
  show DFunLike.coe (F := Module.Dual k X) φ (X.action g (X.action h x)) =
    DFunLike.coe (F := Module.Dual k X) φ
      (X.action (HopfAlgebra.antipode k (HopfAlgebra.antipode k h)) (X.action g x))
  rw [← Module.End.mul_apply, ← map_mul, hg.mul_eq, map_mul, Module.End.mul_apply]

variable {X Y} in
/-- Duality exchanges Weyl and dual Weyl filtrations. -/
theorem hasWeylFiltration_rightDual_iff {g : LusztigSpecialisation D ζ}
    (hg : IsPivotalElement k g) (hfin : ∀ n, Module.Finite k (WeylModule D ζ n)) :
    HasWeylFiltration D ζ (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) ↔
      HasDualWeylFiltration D ζ X :=
  ⟨fun h => h.hasDualWeylFiltration (isContragredientOf_self_rightDual X hg),
    fun h => h.hasWeylFiltration hg hfin (isContragredientOf_rightDual X)⟩

variable {X Y} in
/-- The dual of a tilting module is tilting. -/
theorem isTilting_rightDual {g : LusztigSpecialisation D ζ} (hg : IsPivotalElement k g)
    (hfin : ∀ n, Module.Finite k (WeylModule D ζ n)) (h : IsTilting D ζ X) :
    IsTilting D ζ (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) :=
  ⟨(hasWeylFiltration_rightDual_iff hg hfin).2 h.2,
    h.1.hasDualWeylFiltration (isContragredientOf_rightDual X)⟩

/-- If tensor products keep Weyl filtrations, they keep dual Weyl filtrations. -/
theorem hasDualWeylFiltration_tensor {g : LusztigSpecialisation D ζ} (hg : IsPivotalElement k g)
    (hfin : ∀ n, Module.Finite k (WeylModule D ζ n))
    (hT : ∀ X Y : FinDimModule k (LusztigSpecialisation D ζ), HasWeylFiltration D ζ X →
      HasWeylFiltration D ζ Y →
        HasWeylFiltration D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)))
    (hX : HasDualWeylFiltration D ζ X) (hY : HasDualWeylFiltration D ζ Y) :
    HasDualWeylFiltration D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)) := by
  rw [← hasWeylFiltration_rightDual_iff hg hfin] at hX hY ⊢
  let α := rightDualTensorIso X Y
  refine (hT _ _ hY hX).of_linearEquiv
    { toFun := α.inv.hom.hom.hom
      invFun := α.hom.hom.hom.hom
      map_add' := map_add _
      map_smul' := fun h x => LinearMap.congr_fun (α.inv.comm h) x
      left_inv := fun x => ?_
      right_inv := fun x => ?_ }
  · exact congrArg (fun f => FinDimModule.Hom.hom f |>.hom.hom x) α.inv_hom_id
  · exact congrArg (fun f => FinDimModule.Hom.hom f |>.hom.hom x) α.hom_inv_id

variable {X} in
/-- A functional that lives on the weight `μ` of a module of type 1 has weight `-μ`. -/
theorem mem_weightSpace_rightDual (hX : IsTypeOne D ζ X) {μ : I → ℤ}
    {φ : Module.Dual k X} (h : ∀ ρ ≠ μ, ∀ x ∈ weightSpace D ζ X ρ, φ x = 0) :
    (show (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) from φ) ∈
      weightSpace D ζ (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) (-μ) := by
  have key : ∀ (a : LusztigSpecialisation D ζ) (d : (I → ℤ) → k),
      (∀ ρ, ∀ x ∈ weightSpace D ζ X ρ, HopfAlgebra.antipode k a • x = d ρ • x) →
      a • (show (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) from φ) =
        d μ • (show (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) from φ) := by
    intro a d hd
    refine LinearMap.ext fun x => ?_
    show φ (HopfAlgebra.antipode k a • x) = d μ * φ x
    have hx : x ∈ ⨆ ρ, weightSpace D ζ X ρ := by
      rw [show ⨆ ρ, weightSpace D ζ X ρ = ⊤ from hX]; trivial
    induction hx using Submodule.iSup_induction' with
    | mem ρ x hx =>
      rcases eq_or_ne ρ μ with rfl | hρ
      · rw [hd ρ x hx, map_smul, smul_eq_mul]
      · rw [hd ρ x hx, map_smul, h ρ hρ x hx, smul_zero, mul_zero]
    | zero => rw [smul_zero, map_zero, mul_zero]
    | add a b _ _ ha hb => rw [smul_add, map_add, ha, hb, map_add, mul_add]
  exact mem_weightSpace.2
    ⟨fun i => key _ (fun ρ => (((ζ ^ D.d i) ^ (-ρ i) : kˣ) : k))
        fun ρ x hx => antipode_K_smul_of_mem hx i,
      fun i t => key _ (fun ρ => qChoose (ζ ^ D.d i) (-ρ i) t)
        fun ρ x hx => antipode_kBinom_smul_of_mem hx i t⟩

variable {X} in
/-- The dual of a module of type 1 is of type 1. -/
theorem isTypeOne_rightDual (hX : IsTypeOne D ζ X) :
    IsTypeOne D ζ (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) := by
  classical
  suffices key : ∀ f : Module.Dual k X,
      (show (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) from f) ∈
        ⨆ μ, weightSpace D ζ (Xᘁ : FinDimModule k (LusztigSpecialisation D ζ)) μ from
    eq_top_iff.2 fun φ _ => key φ
  intro f
  let S := (finite_weights (D := D) (ζ := ζ) (V := X)).toFinset
  choose u hu hzero hfix using fun μ => hX.exists_projection μ
  let ψ : (I → ℤ) → Module.Dual k X := fun μ => f ∘ₗ Algebra.lsmul k k X (u μ)
  have hψ : f = ∑ μ ∈ S, ψ μ := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    show f x = ∑ μ ∈ S, f (u μ • x)
    rw [← map_sum]
    congr 1
    have hx : x ∈ ⨆ ρ, weightSpace D ζ X ρ := by
      rw [show ⨆ ρ, weightSpace D ζ X ρ = ⊤ from hX]; trivial
    induction hx using Submodule.iSup_induction' with
    | mem ρ x hx =>
      by_cases hρ : ρ ∈ S
      · rw [Finset.sum_eq_single ρ (fun b _ hb => hzero b ρ (Ne.symm hb) x hx)
          fun h => absurd hρ h, hfix ρ X x hx]
      · have h0 : x = 0 := by
          have hb : weightSpace D ζ X ρ = ⊥ := by
            by_contra hb
            exact hρ ((finite_weights (D := D) (ζ := ζ) (V := X)).mem_toFinset.2 hb)
          rw [hb] at hx
          exact (Submodule.mem_bot k).1 hx
        simp [h0]
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [smul_add, Finset.sum_add_distrib]
      rw [← ha, ← hb]
  rw [hψ]
  exact sum_mem fun μ _ => Submodule.mem_iSup_of_mem (-μ) (mem_weightSpace_rightDual hX
    (φ := ψ μ) fun ρ hρ x hx => (congrArg f (hzero μ ρ hρ x hx)).trans (map_zero f))

/-- Tilting modules of type 1 are closed under duals. -/
theorem tiltingModules_isClosedUnderRightDuals_of (hD : D.IsFiniteType)
    (hfin : ∀ n, Module.Finite k (WeylModule D ζ n)) :
    IsClosedUnderRightDuals (tiltingModules D ζ) :=
  ⟨fun _ hX => ⟨isTypeOne_rightDual hX.1,
    isTilting_rightDual (isPivotalElement_pivotalElement hD) hfin hX.2⟩⟩

/-- Tilting modules of type 1 are closed under tensor products, when Weyl filtrations are. -/
theorem tiltingModules_isMonoidal_of (hD : D.IsFiniteType)
    (hfin : ∀ n, Module.Finite k (WeylModule D ζ n))
    (hT : ∀ X Y : FinDimModule k (LusztigSpecialisation D ζ), HasWeylFiltration D ζ X →
      HasWeylFiltration D ζ Y →
        HasWeylFiltration D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ))) :
    (tiltingModules D ζ).IsMonoidal where
  prop_unit := tiltingModules_unit
  prop_tensor X Y hX hY := ⟨isTypeOne_tensor hX.1 hY.1, hT X Y hX.2.1 hY.2.1,
    hasDualWeylFiltration_tensor X Y (isPivotalElement_pivotalElement hD) hfin hT hX.2.2 hY.2.2⟩

section RankOne

universe u

variable {I : Type} [Subsingleton I] (D : CartanDatum I) (hD : D.IsFiniteType) (i : I)
  {k : Type u} [Field k] [CharZero k] (ζ : kˣ)
include hD i

/-- In rank one the tilting modules are closed under duals, at every parameter. -/
theorem tiltingModules_isClosedUnderRightDuals_rankOne :
    IsClosedUnderRightDuals (tiltingModules D ζ) :=
  tiltingModules_isClosedUnderRightDuals_of hD fun _ => finite_weylModule ζ i

/-- In rank one the tilting modules are closed under tensor products, at every parameter. -/
theorem tiltingModules_isMonoidal_rankOne : (tiltingModules D ζ).IsMonoidal :=
  tiltingModules_isMonoidal_of hD (fun _ => finite_weylModule ζ i)
    fun _ _ hX hY => hasWeylFiltration_tensor hD i hX hY

end RankOne

end LusztigSpecialisation

end Canon
