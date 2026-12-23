import Canon.Other.Proofs.Lemmas.Category.FrobeniusTriple
import Canon.Other.Proofs.Lemmas.TQFT.Extended.StellarModel.Circle
import Canon.Other.Proofs.TQFT.Extended.ElbowCells

/-!
# The Morse relations for the elbows of a stellar algebra

A symmetric Frobenius structure whose trace is unchanged when the pairing is exchanged, and an
element which the exchanged copairing carries to the unit, satisfy the four Morse relations.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory MulOpposite
open Canon.SymmetricMonoidalBicategoryData Canon.Bord2
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A B : Alg2 k}

/-- A composite up to coherence, on an element. -/
lemma app_bicategoricalComp {f g h i : A ⟶ B} [BicategoricalCoherence g h] (η : f ⟶ g)
    (θ : h ⟶ i) (x : space f) :
    app (η ⊗≫ θ) x = app θ (app (BicategoricalCoherence.iso (f := g) (g := h)).hom (app η x)) :=
  rfl

/-- The rebracketing inserted by `⊗≫`, on a pure tensor. -/
lemma app_coherence_assoc {C D : Alg2 k} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (p : space h)
    (n : space g) (m : space f) :
    app (BicategoricalCoherence.iso (f := (f ≫ g) ≫ h) (g := f ≫ g ≫ h)).hom
      (cmk (f ≫ g) h p (cmk f g n m)) = cmk f (g ≫ h) (cmk g h p n) m := by
  simp [BicategoricalCoherence.iso]

/-- The inverse rebracketing inserted by `⊗≫`, on a pure tensor. -/
lemma app_coherence_assoc' {C D : Alg2 k} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (p : space h)
    (n : space g) (m : space f) :
    app (BicategoricalCoherence.iso (f := f ≫ g ≫ h) (g := (f ≫ g) ≫ h)).hom
      (cmk f (g ≫ h) (cmk g h p n) m) = cmk (f ≫ g) h p (cmk f g n m) := by
  simp [BicategoricalCoherence.iso]

variable (s : A ≌ opp A)

/-- The map sending `w` to the sum of `y * w * x` over a tensor `x ⊗ y`. -/
noncomputable def exchangeSandwich : A ⊗[k] A →ₗ[k] A →ₗ[k] A :=
  TensorProduct.lift (((LinearMap.llcomp k A A A).compl₁₂ (LinearMap.mul k A)
    (LinearMap.mul k A).flip).flip)

lemma exchangeSandwich_tmul (w x y : A) :
    exchangeSandwich (k := k) (x ⊗ₜ[k] y) w = y * (w * x) := rfl

/-- The map sending `w` to the sum of `x * w * y` over a tensor `x ⊗ y`. -/
noncomputable def sandwich : A ⊗[k] A →ₗ[k] A →ₗ[k] A :=
  TensorProduct.lift ((LinearMap.llcomp k A A A).compl₁₂ (LinearMap.mul k A)
    (LinearMap.mul k A).flip)

lemma sandwich_tmul (w x y : A) : sandwich (k := k) (x ⊗ₜ[k] y) w = x * (w * y) := rfl

variable {e : A ⊗[k] A} (he : IsBicentralTensor k e)

set_option backward.isDefEq.respectTransparency false in
/-- A saddle acting on a coevaluation. -/
lemma lact_saddleForm (p : A ⊗[k] A) (n n' : space s.inv) (m : space s.hom) :
    lact (coevMor s) (TensorProduct.map (saddleFactor s n m) LinearMap.id p) (coevElt s n') =
      coevElt s (ract s.inv n
        (opLin A (exchangeSandwich p ((opLin A).symm (counitPairing s m n'))))) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul x y =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, exchangeSandwich_tmul, saddleFactor_apply]
    refine (lact_coevElt s _ y n').trans (congrArg (coevElt s) ?_)
    rw [← ract_lact, pairing_assoc', counitPairing_lact, ← ract_mul, opLin_mul, opLin_mul,
      LinearEquiv.apply_symm_apply, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A saddle acting on an evaluation. -/
lemma ract_saddleForm (p : A ⊗[k] A) (n : space s.inv) (m m' : space s.hom) :
    ract (evMor s) (evElt s m') (TensorProduct.map (saddleFactor s n m) LinearMap.id p) =
      evElt s (lact s.hom
        (opLin A (sandwich p ((opLin A).symm (counitPairing s m' n)))) m) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul x y =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, sandwich_tmul, saddleFactor_apply]
    refine (ract_evElt s m' _ y).trans (congrArg (evElt s) ?_)
    rw [← pairing_assoc, opLin_mul, opLin_mul, lact_mul, lact_mul, LinearEquiv.apply_symm_apply]

variable (d : ElbowCells A A (evMor s) (coevMor s) (evMor s) (coevMor s))

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A cup and a saddle cancel on the coevaluation. -/
lemma cupSaddle_eq {z : A} (hd : d.saddle.hom = saddleHom s he) (hc : d.cup = cupHom s z)
    (hz : exchangeSandwich e z = 1) : d.cupSaddle = 𝟙 (coevMor s) := by
  refine hom₂_ext fun x => ?_
  obtain ⟨n, rfl⟩ := (coevElt s).surjective x
  rw [app_id]
  show app ((λ_ (coevMor s)).inv ≫ (d.cup ▷ coevMor s) ⊗≫
    (coevMor s ◁ d.saddle.hom ≫ (ρ_ (coevMor s)).hom)) (coevElt s n) = _
  rw [app_comp, app_leftUnitor_inv, app_bicategoricalComp, app_whiskerRight_cmk, app_comp, hd, hc]
  erw [app_cupHom]
  let θ := (app (ρ_ (coevMor s)).hom).comp ((app (coevMor s ◁ saddleHom s he)).comp
    (app (BicategoricalCoherence.iso (f := (coevMor s ≫ evMor s) ≫ coevMor s)
      (g := coevMor s ≫ evMor s ≫ coevMor s)).hom))
  have key : ∀ q : space (s.inv ≫ s.hom),
      θ (cmk (coevMor s ≫ evMor s) (coevMor s) (coevElt s n) (circleMap s q)) =
      coevElt s (ract s.inv n
        (opLin A (exchangeSandwich e ((opLin A).symm (app s.counit.hom q))))) :=
    LinearMap.congr_fun
      (f := θ.comp ((cmk (coevMor s ≫ evMor s) (coevMor s) (coevElt s n)).comp (circleMap s)))
      (g := (coevElt s).toLinearMap.comp ((ract s.inv n).comp ((opLin A).toLinearMap.comp
        ((exchangeSandwich e).comp ((opLin A).symm.toLinearMap.comp (app s.counit.hom))))))
      (cmk_ext _ _ fun m n' => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, θ]
        rw [circleMap_cmk]
        refine (congrArg (fun w => app (ρ_ (coevMor s)).hom (app (coevMor s ◁ saddleHom s he) w))
          (app_coherence_assoc _ _ _ (coevElt s n) (evElt s m) (coevElt s n'))).trans ?_
        refine (congrArg (app (ρ_ (coevMor s)).hom) (app_whiskerLeft_cmk _ _ _ _ _)).trans ?_
        refine (app_rightUnitor_hom_cmk _ _ _).trans ?_
        refine (congrArg (fun w => lact (coevMor s) w (coevElt s n'))
          (saddleMap_cmk s e n m)).trans ?_
        exact lact_saddleForm s e n n' m)
  refine (key _).trans ?_
  rw [app_hom_app_inv, LinearEquiv.symm_apply_apply, hz]
  exact congrArg (coevElt s) (ract_one s.inv n)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A cup and a saddle act on the evaluation by the window of the cup. -/
lemma app_cupSaddleEv {z : A} (hd : d.saddle.hom = saddleHom s he) (hc : d.cup = cupHom s z)
    (m : space s.hom) :
    app d.cupSaddleEv (evElt s m) = evElt s (lact s.hom (opLin A (sandwich e z)) m) := by
  show app ((ρ_ (evMor s)).inv ≫ (evMor s ◁ d.cup) ⊗≫
    (d.saddle.hom ▷ evMor s ≫ (λ_ (evMor s)).hom)) (evElt s m) = _
  rw [app_comp, app_rightUnitor_inv, app_bicategoricalComp, app_whiskerLeft_cmk, app_comp, hd, hc]
  erw [app_cupHom]
  let θ := (app (λ_ (evMor s)).hom).comp ((app (saddleHom s he ▷ evMor s)).comp
    (app (BicategoricalCoherence.iso (f := evMor s ≫ coevMor s ≫ evMor s)
      (g := (evMor s ≫ coevMor s) ≫ evMor s)).hom))
  have key : ∀ q : space (s.inv ≫ s.hom),
      θ (cmk (evMor s) (coevMor s ≫ evMor s) (circleMap s q) (evElt s m)) =
      evElt s (lact s.hom
        (opLin A (sandwich e ((opLin A).symm (app s.counit.hom q)))) m) :=
    LinearMap.congr_fun
      (f := θ.comp (((cmk (evMor s) (coevMor s ≫ evMor s)).flip (evElt s m)).comp (circleMap s)))
      (g := (evElt s).toLinearMap.comp (((lact s.hom).flip m).comp ((opLin A).toLinearMap.comp
        ((sandwich e).comp ((opLin A).symm.toLinearMap.comp (app s.counit.hom))))))
      (cmk_ext _ _ fun m' n => by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_coe, θ]
        rw [circleMap_cmk]
        refine (congrArg (fun w => app (λ_ (evMor s)).hom (app (saddleHom s he ▷ evMor s) w))
          (app_coherence_assoc' _ _ _ (evElt s m') (coevElt s n) (evElt s m))).trans ?_
        refine (congrArg (app (λ_ (evMor s)).hom) (app_whiskerRight_cmk _ _ _ _ _)).trans ?_
        refine (app_leftUnitor_hom_cmk _ _ _).trans ?_
        refine (congrArg (ract (evMor s) (evElt s m')) (saddleMap_cmk s e n m)).trans ?_
        exact ract_saddleForm s e n m m')
  refine (key _).trans ?_
  rw [app_hom_app_inv, LinearEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- A cup and a saddle cancel on the evaluation. -/
lemma cupSaddleEv_eq {z : A} (hd : d.saddle.hom = saddleHom s he) (hc : d.cup = cupHom s z)
    (hz : sandwich e z = 1) : d.cupSaddleEv = 𝟙 (evMor s) := by
  refine hom₂_ext fun x => ?_
  obtain ⟨m, rfl⟩ := (evElt s).surjective x
  rw [app_id, app_cupSaddleEv s he d hd hc, hz]
  exact congrArg (evElt s) (lact_one s.hom m)

section Trace

variable (F : FrobeniusTriple k A) (hF : F.IsSymmetric)
  (hinv : ∀ n m, F.counit ((opLin A).symm (counitPairing s m n)) = F.counit (unitPairing s n m))
include hinv

/-- A trace applied to a pairing recovers the other pairing through the copairing. -/
lemma sum_trace_smul {S : Finset (A × A)} (hS : F.copairing = ∑ i ∈ S, i.1 ⊗ₜ[k] i.2)
    (hF : F.IsSymmetric) (n : space s.inv) (m : space s.hom) :
    ∑ i ∈ S, F.counit (unitPairing s n (lact s.hom (opLin A i.2) m)) • i.1 =
      (opLin A).symm (counitPairing s m n) := by
  conv_rhs => rw [← F.sum_counit_mul_smul hS ((opLin A).symm (counitPairing s m n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hinv, counitPairing_lact, opLin_symm_mul, LinearEquiv.symm_apply_apply]
  exact congrArg (· • _) (hF _ _)

/-- A trace applied to a pairing recovers the other pairing through the copairing, in the other
factor. -/
lemma sum_trace_smul' {S : Finset (A × A)} (hS : F.copairing = ∑ i ∈ S, i.1 ⊗ₜ[k] i.2)
    (hF : F.IsSymmetric) (n : space s.inv) (m : space s.hom) :
    ∑ i ∈ S, F.counit (unitPairing s (ract s.inv n (opLin A i.1)) m) • i.2 =
      (opLin A).symm (counitPairing s m n) := by
  conv_rhs => rw [← F.sum_counit_mul_smul' hS ((opLin A).symm (counitPairing s m n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hinv, counitPairing_ract, opLin_symm_mul, LinearEquiv.symm_apply_apply]
  exact congrArg (· • _) (hF _ _)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A saddle and a cap cancel on the coevaluation. -/
lemma saddleCap_eq (hd : d.saddle.inv = saddleInv s (F.isBicentralTensor hF))
    (hc : d.cap = capHom s hF) : d.saddleCap = 𝟙 (coevMor s) := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset F.copairing
  refine hom₂_ext fun x => ?_
  obtain ⟨n, rfl⟩ := (coevElt s).surjective x
  rw [app_id]
  show app ((ρ_ (coevMor s)).inv ≫ (coevMor s ◁ d.saddle.inv) ⊗≫
    (d.cap ▷ coevMor s ≫ (λ_ (coevMor s)).hom)) (coevElt s n) = _
  rw [app_comp, app_rightUnitor_inv, app_bicategoricalComp, app_whiskerLeft_cmk, app_comp, hd, hc]
  have h1 : app (saddleInv s (F.isBicentralTensor hF)) (1 : tensorAlg A A) =
      elbowElt s (F.isBicentralTensor hF) := lact_one (evMor s ≫ coevMor s) _
  erw [h1]
  let θ := (app (λ_ (coevMor s)).hom).comp ((app (capHom s hF ▷ coevMor s)).comp
    (app (BicategoricalCoherence.iso (f := coevMor s ≫ evMor s ≫ coevMor s)
      (g := (coevMor s ≫ evMor s) ≫ coevMor s)).hom))
  have key : ∀ q : space (s.hom ≫ s.inv),
      θ (cmk (coevMor s) (evMor s ≫ coevMor s) (elbowMap s (F.isBicentralTensor hF) q)
        (coevElt s n)) = coevElt s (lact s.inv (app s.unit.inv q) n) :=
    LinearMap.congr_fun
      (f := θ.comp (((cmk (coevMor s) (evMor s ≫ coevMor s)).flip (coevElt s n)).comp
        (elbowMap s (F.isBicentralTensor hF))))
      (g := (coevElt s).toLinearMap.comp (((lact s.inv).flip n).comp (app s.unit.inv)))
      (cmk_ext _ _ fun n' m' => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_coe, θ]
      have hval : ∀ x y : A, app (λ_ (coevMor s)).hom (app (capHom s hF ▷ coevMor s)
          (app (BicategoricalCoherence.iso (f := coevMor s ≫ evMor s ≫ coevMor s)
              (g := (coevMor s ≫ evMor s) ≫ coevMor s)).hom
            (cmk (coevMor s) (evMor s ≫ coevMor s) (cmk (evMor s) (coevMor s)
              (coevElt s (ract s.inv n' (opLin A x))) (evElt s (lact s.hom (opLin A y) m')))
              (coevElt s n)))) =
          coevElt s (ract s.inv n' (opLin A
            (F.counit (unitPairing s n (lact s.hom (opLin A y) m')) • x))) := fun x y => by
        refine (congrArg (fun w => app (λ_ (coevMor s)).hom
          (app (capHom s hF ▷ coevMor s) w))
          (app_coherence_assoc' _ _ _ (coevElt s (ract s.inv n' (opLin A x)))
            (evElt s (lact s.hom (opLin A y) m')) (coevElt s n))).trans ?_
        refine (congrArg (app (λ_ (coevMor s)).hom) (app_whiskerRight_cmk _ _ _ _ _)).trans ?_
        refine (app_leftUnitor_hom_cmk _ _ _).trans ?_
        refine (congrArg (ract (coevMor s) (coevElt s (ract s.inv n' (opLin A x))))
          (app_capHom s hF (lact s.hom (opLin A y) m') n)).trans ?_
        rw [map_smul, map_smul]
        exact ract_coevElt s _ _
      rw [elbowMap_cmk, hS]
      simp only [elbowForm, LinearMap.mk₂_apply, map_sum, LinearMap.coe_sum, Finset.sum_apply,
        TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, LinearMap.flip_apply, hval]
      rw [← map_sum, ← map_sum, ← map_sum, sum_trace_smul s F hinv hS hF,
        LinearEquiv.apply_symm_apply]
      exact congrArg (coevElt s) (pairing_assoc' s n' m' n).symm)
  refine (key _).trans ?_
  rw [app_inv_app_hom]
  exact congrArg (coevElt s) (lact_one s.inv n)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A saddle and a cap cancel on the evaluation. -/
lemma saddleCapEv_eq (hd : d.saddle.inv = saddleInv s (F.isBicentralTensor hF))
    (hc : d.cap = capHom s hF) : d.saddleCapEv = 𝟙 (evMor s) := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset F.copairing
  refine hom₂_ext fun x => ?_
  obtain ⟨m, rfl⟩ := (evElt s).surjective x
  rw [app_id]
  show app ((λ_ (evMor s)).inv ≫ (d.saddle.inv ▷ evMor s) ⊗≫
    (evMor s ◁ d.cap ≫ (ρ_ (evMor s)).hom)) (evElt s m) = _
  rw [app_comp, app_leftUnitor_inv, app_bicategoricalComp, app_whiskerRight_cmk, app_comp, hd, hc]
  have h1 : app (saddleInv s (F.isBicentralTensor hF)) (1 : tensorAlg A A) =
      elbowElt s (F.isBicentralTensor hF) := lact_one (evMor s ≫ coevMor s) _
  erw [h1]
  let θ := (app (ρ_ (evMor s)).hom).comp ((app (evMor s ◁ capHom s hF)).comp
    (app (BicategoricalCoherence.iso (f := (evMor s ≫ coevMor s) ≫ evMor s)
      (g := evMor s ≫ coevMor s ≫ evMor s)).hom))
  have key : ∀ q : space (s.hom ≫ s.inv),
      θ (cmk (evMor s ≫ coevMor s) (evMor s) (evElt s m)
        (elbowMap s (F.isBicentralTensor hF) q)) = evElt s (ract s.hom m (app s.unit.inv q)) :=
    LinearMap.congr_fun
      (f := θ.comp ((cmk (evMor s ≫ coevMor s) (evMor s) (evElt s m)).comp
        (elbowMap s (F.isBicentralTensor hF))))
      (g := (evElt s).toLinearMap.comp ((ract s.hom m).comp (app s.unit.inv)))
      (cmk_ext _ _ fun n' m' => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, θ]
      have hval : ∀ x y : A, app (ρ_ (evMor s)).hom (app (evMor s ◁ capHom s hF)
          (app (BicategoricalCoherence.iso (f := (evMor s ≫ coevMor s) ≫ evMor s)
              (g := evMor s ≫ coevMor s ≫ evMor s)).hom
            (cmk (evMor s ≫ coevMor s) (evMor s) (evElt s m) (cmk (evMor s) (coevMor s)
              (coevElt s (ract s.inv n' (opLin A x))) (evElt s (lact s.hom (opLin A y) m')))))) =
          evElt s (lact s.hom (opLin A
            (F.counit (unitPairing s (ract s.inv n' (opLin A x)) m) • y)) m') := fun x y => by
        refine (congrArg (fun w => app (ρ_ (evMor s)).hom
          (app (evMor s ◁ capHom s hF) w))
          (app_coherence_assoc _ _ _ (evElt s m) (coevElt s (ract s.inv n' (opLin A x)))
            (evElt s (lact s.hom (opLin A y) m')))).trans ?_
        refine (congrArg (app (ρ_ (evMor s)).hom) (app_whiskerLeft_cmk _ _ _ _ _)).trans ?_
        refine (app_rightUnitor_hom_cmk _ _ _).trans ?_
        refine (congrArg (fun w => lact (evMor s) w (evElt s (lact s.hom (opLin A y) m')))
          (app_capHom s hF m (ract s.inv n' (opLin A x)))).trans ?_
        rw [map_smul, map_smul, LinearMap.smul_apply]
        exact lact_evElt s _ _
      rw [elbowMap_cmk, hS]
      simp only [elbowForm, LinearMap.mk₂_apply, map_sum, LinearMap.coe_sum, Finset.sum_apply,
        TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, LinearMap.flip_apply, hval]
      rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, ← map_sum,
        sum_trace_smul' s F hinv hS hF, LinearEquiv.apply_symm_apply]
      exact congrArg (evElt s) (pairing_assoc s m n' m'))
  refine (key _).trans ?_
  rw [app_inv_app_hom]
  exact congrArg (evElt s) (ract_one s.hom m)

end Trace

end Canon.Alg2
