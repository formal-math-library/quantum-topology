import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic


noncomputable section

universe v u

open TensorProduct

namespace HopfAlgebra

variable (R : Type u) [CommRing R] (A : Type v) [Ring A]

section Aux

variable {R A} [Bialgebra R A]

private theorem mul'_dualMap_eq_dualDistrib (g h : Module.Dual R A) (x : A ⊗[R] A) :
    LinearMap.mul' R R (TensorProduct.map g h x) = TensorProduct.dualDistrib R A A (g ⊗ₜ h) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem ofConv_mul'_apply
    (t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) (a : A) :
    (LinearMap.mul' R (WithConv (Module.Dual R A)) t).ofConv a =
      TensorProduct.dualDistrib R A A
        (TensorProduct.map (WithConv.linearEquiv R _).toLinearMap
          (WithConv.linearEquiv R _).toLinearMap t) (Coalgebra.comul a) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g h => simp [LinearMap.convMul_apply, mul'_dualMap_eq_dualDistrib]
  | add x y hx hy => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hx, hy]

private theorem dualDistrib_map_dualMap_id (S : A →ₗ[R] A)
    (t : Module.Dual R A ⊗[R] Module.Dual R A) (x : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (TensorProduct.map S.dualMap LinearMap.id t) x =
      TensorProduct.dualDistrib R A A t (TensorProduct.map S LinearMap.id x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
  | tmul g h =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul p q => simp

private theorem dualDistrib_map_id_dualMap (S : A →ₗ[R] A)
    (t : Module.Dual R A ⊗[R] Module.Dual R A) (x : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (TensorProduct.map LinearMap.id S.dualMap t) x =
      TensorProduct.dualDistrib R A A t (TensorProduct.map LinearMap.id S x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
  | tmul g h =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul p q => simp

variable [Module.Free R A] [Module.Finite R A]

private theorem ext_dual {t t' : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)}
    (h : ∀ a b : A, TensorProduct.dualDistrib R A A
        (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
          (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap t) (a ⊗ₜ b) =
      TensorProduct.dualDistrib R A A
        (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
          (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap t') (a ⊗ₜ b)) : t = t' :=
  (TensorProduct.congr (WithConv.linearEquiv R (Module.Dual R A))
    (WithConv.linearEquiv R (Module.Dual R A))).injective
    ((TensorProduct.dualDistribEquiv R A A).injective (TensorProduct.ext' h))

theorem dualDistrib_dualComul (f : WithConv (Module.Dual R A)) (a b : A) :
    TensorProduct.dualDistrib R A A
        (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
          (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap (dualComul R A f)) (a ⊗ₜ b) =
      f.ofConv (a * b) := by
  have hmm : ∀ u : Module.Dual R A ⊗[R] Module.Dual R A,
      TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
        (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
        (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap
          (WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap u) = u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [dualComul]
  simp only [LinearMap.comp_apply]
  rw [hmm, LinearEquiv.coe_coe,
    show ∀ φ : Module.Dual R (A ⊗[R] A), TensorProduct.dualDistrib R A A
      ((TensorProduct.dualDistribEquiv R A A).symm φ) = φ from
      fun φ => (TensorProduct.dualDistribEquiv R A A).apply_symm_apply φ]
  simp

end Aux

theorem dualComul_coassoc [Bialgebra R A] [Module.Free R A] [Module.Finite R A] :
    (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
        (dualComul R A).rTensor (WithConv (Module.Dual R A)) ∘ₗ dualComul R A =
      (dualComul R A).lTensor (WithConv (Module.Dual R A)) ∘ₗ dualComul R A := by
  have : Module.Finite R (A ⊗[R] A) := Module.Finite.of_basis
    ((Module.Free.chooseBasis R A).tensorProduct (Module.Free.chooseBasis R A))
  let e := WithConv.linearEquiv R (Module.Dual R A)
  let Φ : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A) ≃ₗ[R]
      Module.Dual R (A ⊗[R] A) :=
    TensorProduct.congr e e ≪≫ₗ TensorProduct.dualDistribEquiv R A A
  let Ψ : WithConv (Module.Dual R A) ⊗[R] (WithConv (Module.Dual R A) ⊗[R]
      WithConv (Module.Dual R A)) ≃ₗ[R] Module.Dual R (A ⊗[R] (A ⊗[R] A)) :=
    TensorProduct.congr e Φ ≪≫ₗ TensorProduct.dualDistribEquiv R A (A ⊗[R] A)
  have hΦ : ∀ (g h : WithConv (Module.Dual R A)) (a b : A),
      Φ (g ⊗ₜ h) (a ⊗ₜ b) = g.ofConv a * h.ofConv b := fun _ _ _ _ => rfl
  have hΔ : ∀ (f : WithConv (Module.Dual R A)) (a b : A),
      Φ (dualComul R A f) (a ⊗ₜ b) = f.ofConv (a * b) := dualDistrib_dualComul
  have L1 : ∀ (t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) (a b c : A),
      Ψ (TensorProduct.assoc R _ _ _ ((dualComul R A).rTensor _ t)) (a ⊗ₜ (b ⊗ₜ c)) =
        Φ t ((a * b) ⊗ₜ c) := by
    intro t a b c
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul g h =>
      rw [LinearMap.rTensor_tmul, hΦ, ← hΔ]
      generalize dualComul R A g = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_tmul, LinearMap.add_apply, hx, hy, add_mul]
      | tmul g₁ g₂ =>
        rw [TensorProduct.assoc_tmul, hΦ]
        change g₁.ofConv a * (g₂.ofConv b * h.ofConv c) = _
        ring
  have L2 : ∀ (t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) (a b c : A),
      Ψ ((dualComul R A).lTensor _ t) (a ⊗ₜ (b ⊗ₜ c)) = Φ t (a ⊗ₜ (b * c)) := by
    intro t a b c
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul g h =>
      rw [LinearMap.lTensor_tmul, hΦ, ← hΔ]
      rfl
  refine LinearMap.ext fun f => Ψ.injective (TensorProduct.ext' fun a x => ?_)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul b c =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [L1, L2, hΔ, hΔ, mul_assoc]

instance instCoalgebraDual [Bialgebra R A] [Module.Free R A] [Module.Finite R A] :
    Coalgebra R (WithConv (Module.Dual R A)) where
  toCoalgebraStruct := instCoalgebraStructDual R A
  coassoc := dualComul_coassoc R A
  rTensor_counit_comp_comul := by
    have hmm : ∀ u : Module.Dual R A ⊗[R] Module.Dual R A,
        TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
          (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
          (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap
            (WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap u) = u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    have key : ∀ (t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) (a : A),
        (TensorProduct.lid R _ ((dualCounit R A).rTensor _ t)).ofConv a =
          TensorProduct.dualDistrib R A A
            (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
              (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap t) (1 ⊗ₜ a) := by
      intro t a
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul g h => simp [dualCounit]
      | add x y hx hy => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hx, hy]
    refine LinearMap.ext fun f => (TensorProduct.lid R _).injective ?_
    refine WithConv.ext (LinearMap.ext fun a => ?_)
    change (TensorProduct.lid R _ ((dualCounit R A).rTensor _ (dualComul R A f))).ofConv a =
      (TensorProduct.lid R _ ((1 : R) ⊗ₜ f)).ofConv a
    rw [key, dualComul]
    simp only [LinearMap.comp_apply]
    rw [hmm, LinearEquiv.coe_coe,
      show ∀ φ : Module.Dual R (A ⊗[R] A), TensorProduct.dualDistrib R A A
        ((TensorProduct.dualDistribEquiv R A A).symm φ) = φ from
        fun φ => (TensorProduct.dualDistribEquiv R A A).apply_symm_apply φ]
    simp
  lTensor_counit_comp_comul := by
    have hmm : ∀ u : Module.Dual R A ⊗[R] Module.Dual R A,
        TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
          (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
          (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap
            (WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap u) = u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    have key : ∀ (t : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A)) (a : A),
        (TensorProduct.rid R _ ((dualCounit R A).lTensor _ t)).ofConv a =
          TensorProduct.dualDistrib R A A
            (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
              (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap t) (a ⊗ₜ 1) := by
      intro t a
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul g h => simp [dualCounit, mul_comm]
      | add x y hx hy => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hx, hy]
    refine LinearMap.ext fun f => (TensorProduct.rid R _).injective ?_
    refine WithConv.ext (LinearMap.ext fun a => ?_)
    change (TensorProduct.rid R _ ((dualCounit R A).lTensor _ (dualComul R A f))).ofConv a =
      (TensorProduct.rid R _ (f ⊗ₜ (1 : R))).ofConv a
    rw [key, dualComul]
    simp only [LinearMap.comp_apply]
    rw [hmm, LinearEquiv.coe_coe,
      show ∀ φ : Module.Dual R (A ⊗[R] A), TensorProduct.dualDistrib R A A
        ((TensorProduct.dualDistribEquiv R A A).symm φ) = φ from
        fun φ => (TensorProduct.dualDistribEquiv R A A).apply_symm_apply φ]
    simp

instance instBialgebraDual [Bialgebra R A] [Module.Free R A] [Module.Finite R A] :
    Bialgebra R (WithConv (Module.Dual R A)) where
  toCoalgebra := instCoalgebraDual R A
  counit_one := by
    change dualCounit R A 1 = 1
    simp [dualCounit, LinearMap.convOne_def]
  mul_compr₂_counit := by
    refine LinearMap.ext fun f => LinearMap.ext fun g => ?_
    change dualCounit R A (f * g) = dualCounit R A f * dualCounit R A g
    simp [dualCounit, LinearMap.convMul_apply, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
  comul_one := by
    change dualComul R A 1 = 1
    refine ext_dual fun a b => ?_
    rw [dualDistrib_dualComul, Algebra.TensorProduct.one_def]
    simp [LinearMap.convOne_def, Bialgebra.counit_mul]
  mul_compr₂_comul := by
    refine LinearMap.ext fun f => LinearMap.ext fun g => ?_
    change dualComul R A (f * g) = dualComul R A f * dualComul R A g
    refine ext_dual fun a b => ?_
    let 𝓐 := Coalgebra.Repr.arbitrary R a
    let 𝓑 := Coalgebra.Repr.arbitrary R b
    have key : ∀ t s : WithConv (Module.Dual R A) ⊗[R] WithConv (Module.Dual R A),
        TensorProduct.dualDistrib R A A
          (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
            (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
              (Algebra.TensorProduct.mul t s)) (a ⊗ₜ b) =
        ∑ i ∈ 𝓐.index, ∑ j ∈ 𝓑.index,
          TensorProduct.dualDistrib R A A
            (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
              (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap t)
              (𝓐.left i ⊗ₜ 𝓑.left j) *
          TensorProduct.dualDistrib R A A
            (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
              (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap s)
              (𝓐.right i ⊗ₜ 𝓑.right j) := by
      intro t s
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, hx, hy, add_mul, ← Finset.sum_add_distrib]
      | tmul f₁ f₂ =>
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy =>
          simp only [map_add, LinearMap.add_apply, hx, hy, mul_add, ← Finset.sum_add_distrib]
        | tmul g₁ g₂ =>
          simp only [Algebra.TensorProduct.mul_apply, TensorProduct.map_tmul,
            LinearEquiv.coe_coe, WithConv.linearEquiv_apply, TensorProduct.dualDistrib_apply]
          rw [𝓐.convMul_apply, 𝓑.convMul_apply, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
    rw [dualDistrib_dualComul]
    erw [key]
    simp only [dualDistrib_dualComul]
    rw [LinearMap.convMul_apply, Bialgebra.comul_mul, ← 𝓐.eq, ← 𝓑.eq, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, TensorProduct.map_tmul,
      LinearMap.mul'_apply]

instance instHopfAlgebraDual [HopfAlgebra R A] [Module.Free R A] [Module.Finite R A] :
    HopfAlgebra R (WithConv (Module.Dual R A)) where
  toBialgebra := instBialgebraDual R A
  antipode := dualAntipode R (B := A)
  mul_antipode_rTensor_comul := by
    refine LinearMap.ext fun f => WithConv.ext (LinearMap.ext fun a => ?_)
    have hm : ∀ u, TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
        (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
        ((dualAntipode R (B := A)).rTensor _
          (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap
            (WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap u)) =
        TensorProduct.map (antipode R (A := A)).dualMap LinearMap.id u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    change (LinearMap.mul' R (WithConv (Module.Dual R A))
      ((dualAntipode R (B := A)).rTensor _ (dualComul R A f))).ofConv a = _
    rw [ofConv_mul'_apply, dualComul]
    simp only [LinearMap.comp_apply]
    rw [hm, dualDistrib_map_dualMap_id, LinearEquiv.coe_coe,
      show ∀ φ : Module.Dual R (A ⊗[R] A), TensorProduct.dualDistrib R A A
        ((TensorProduct.dualDistribEquiv R A A).symm φ) = φ from
        fun φ => (TensorProduct.dualDistribEquiv R A A).apply_symm_apply φ]
    change _ = ((Algebra.linearMap R (WithConv (Module.Dual R A))) (dualCounit R A f)).ofConv a
    have := LinearMap.congr_fun (mul_antipode_rTensor_comul (R := R) (A := A)) a
    simp only [LinearMap.comp_apply, LinearMap.rTensor] at this
    simp [this, dualCounit, Algebra.algebraMap_eq_smul_one, mul_comm]
  mul_antipode_lTensor_comul := by
    refine LinearMap.ext fun f => WithConv.ext (LinearMap.ext fun a => ?_)
    have hm : ∀ u, TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
        (WithConv.linearEquiv R (Module.Dual R A)).toLinearMap
        ((dualAntipode R (B := A)).lTensor _
          (TensorProduct.map (WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap
            (WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap u)) =
        TensorProduct.map LinearMap.id (antipode R (A := A)).dualMap u := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    change (LinearMap.mul' R (WithConv (Module.Dual R A))
      ((dualAntipode R (B := A)).lTensor _ (dualComul R A f))).ofConv a = _
    rw [ofConv_mul'_apply, dualComul]
    simp only [LinearMap.comp_apply]
    rw [hm, dualDistrib_map_id_dualMap, LinearEquiv.coe_coe,
      show ∀ φ : Module.Dual R (A ⊗[R] A), TensorProduct.dualDistrib R A A
        ((TensorProduct.dualDistribEquiv R A A).symm φ) = φ from
        fun φ => (TensorProduct.dualDistribEquiv R A A).apply_symm_apply φ]
    change _ = ((Algebra.linearMap R (WithConv (Module.Dual R A))) (dualCounit R A f)).ofConv a
    have := LinearMap.congr_fun (mul_antipode_lTensor_comul (R := R) (A := A)) a
    simp only [LinearMap.comp_apply, LinearMap.lTensor] at this
    simp [this, dualCounit, Algebra.algebraMap_eq_smul_one, mul_comm]

end HopfAlgebra
