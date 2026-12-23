import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.WeightShift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CutClosureTrace

/-!
# Shifts of weights and the ribbon structure

The braiding of weight modules agrees under shifts of the weights up to a power of `q` that is
linear in the degree of one factor and in the shift of the other, and so do the four dualities, up
to a sign.

## Main results

* `Canon.UnrolledWeightModule.WeightShift.intertwines_braiding`
* `Canon.UnrolledWeightModule.WeightShift.intertwines_leftCoevaluation` and the three other
  dualities.
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup RibbonCategory

variable {r : ℕ} [r.AtLeastTwo] {X X' Y Y' : UnrolledWeightModule r} {j k : ℤ}

/-- The pivot commutes with the sign operators. -/
lemma pivotMap_lineSign (k : ℤ) (x : X.obj) :
    pivotMap X (lineSign X k 0 x) = lineSign X k 0 (pivotMap X x) := by
  refine LinearMap.congr_fun (f := pivotMap X ∘ₗ lineSign X k 0)
    (g := lineSign X k 0 ∘ₗ pivotMap X) (linearMap_ext_of_iSup X.property.1 fun μ x hx => ?_) x
  simp only [LinearMap.comp_apply, pivotMap, lineSign_apply k 0 hx, map_smul,
    action_Kinv_pow X.property hx]
  rw [smul_comm]

/-- The pivot is onto. -/
lemma pivotMap_surjective (X : UnrolledWeightModule r) : Function.Surjective (pivotMap X) :=
  fun y => ⟨X.obj.action (K ^ (r - 1)) y, by
    rw [pivotMap, ← Module.End.mul_apply, ← map_mul,
      ← Commute.mul_pow ((Kinv_mul_K (r := r)).trans K_mul_Kinv.symm), Kinv_mul_K, one_pow,
      map_one, Module.End.one_apply]⟩

/-- On the dual a sign operator is the transpose of the inverse one. -/
lemma lineSign_rightDual (k : ℤ) (f : Module.Dual ℂ X.obj) (x : X.obj) :
    (show Module.Dual ℂ X.obj from lineSign (Xᘁ) k 0 f) x = f (lineSign X (-k) 0 x) := by
  refine LinearMap.congr_fun (LinearMap.congr_fun
    (f := (show Module.Dual ℂ X.obj →ₗ[ℂ] Module.Dual ℂ X.obj from lineSign (Xᘁ) k 0))
    (g := (lineSign X (-k) 0).dualMap)
    (linearMap_ext_of_iSup (Xᘁ).property.1 fun μ φ hφ => ?_) f) x
  obtain ⟨f, rfl⟩ : ∃ f : Module.Dual ℂ X.obj, f = φ := ⟨φ, rfl⟩
  refine (lineSign_apply (X := Xᘁ) k 0 hφ).trans
    (linearMap_ext_of_iSup X.property.1 fun ν y hy => ?_)
  have e := LinearMap.congr_fun (mem_weightSpace.1 hφ) y
  change f (X.obj.action (HopfAlgebra.antipode ℂ H) y) = μ * f y at e
  rw [antipode_H, map_neg, LinearMap.neg_apply, mem_weightSpace.1 hy, map_neg, map_smul,
    smul_eq_mul] at e
  show qPow r ((μ - 0) * (k * r) / 2) * f y = f (lineSign X (-k) 0 y)
  rw [lineSign_apply (-k) 0 hy, map_smul, smul_eq_mul]
  by_cases h0 : f y = 0
  · rw [h0, mul_zero, mul_zero]
  have hμ : -ν = μ := mul_right_cancel₀ h0 (by linear_combination e)
  subst hμ
  congr 2
  push_cast
  ring

/-- The opposite coevaluation contracts, after the pivot, to the identity. -/
lemma dualTensorHom_leftCoevaluation (X : UnrolledWeightModule r) (x : X.obj) :
    dualTensorHom ℂ X.obj X.obj (linearMap (leftCoevaluation X) (1 : ℂ)) (pivotMap X x) = x := by
  have hz : X ◁ leftCoevaluation X ≫ (α_ X Xᘁ X).inv ≫ leftEvaluation X ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv := by
    let := leftExactPairing X
    rw [← leftExactPairing_coevaluation, ← leftExactPairing_evaluation]
    exact coevaluation_evaluation Xᘁ X
  have hev : ∀ t : Module.Dual ℂ X.obj ⊗[ℂ] X.obj,
      linearMap ((α_ X Xᘁ X).inv ≫ leftEvaluation X ▷ X) (x ⊗ₜ[ℂ] t) =
        (1 : ℂ) ⊗ₜ[ℂ] dualTensorHom ℂ X.obj X.obj t (pivotMap X x) := fun t => by
    refine LinearMap.congr_fun
      (f := linearMap ((α_ X Xᘁ X).inv ≫ leftEvaluation X ▷ X) ∘ₗ
        TensorProduct.mk ℂ X.obj (Module.Dual ℂ X.obj ⊗[ℂ] X.obj) x)
      (g := TensorProduct.mk ℂ ℂ X.obj 1 ∘ₗ LinearMap.applyₗ (pivotMap X x) ∘ₗ
        dualTensorHom ℂ X.obj X.obj) (TensorProduct.ext' fun f y => ?_) t
    show (linearMap (leftEvaluation X) (x ⊗ₜ[ℂ] f) : ℂ) ⊗ₜ[ℂ] y =
      (1 : ℂ) ⊗ₜ[ℂ] (f (pivotMap X x) • y)
    rw [linearMap_leftEvaluation, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  have h := congrArg (fun f => TensorProduct.lid ℂ X.obj (linearMap f (x ⊗ₜ[ℂ] (1 : ℂ)))) hz
  refine Eq.trans ?_ (h.trans ?_)
  · exact ((TensorProduct.lid_tmul _ (1 : ℂ)).trans (one_smul ℂ _)).symm.trans
      (congrArg (TensorProduct.lid ℂ X.obj) (hev _).symm)
  · show (1 : ℂ) • ((1 : ℂ) • x) = x
    rw [one_smul, one_smul]

namespace WeightShift

lemma action_E_pow (S : WeightShift X X' j) : ∀ (n : ℕ) (x : X.obj),
    X'.obj.action (E ^ n) (S.toEquiv x) =
      qPow r ((j : ℂ) * r) ^ n • S.toEquiv (X.obj.action (E ^ n) x)
  | 0, x => by simp
  | n + 1, x => by
    rw [pow_succ', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, action_E_pow S n,
      map_smul, S.map_E, smul_smul, ← pow_succ]

lemma action_F_pow (S : WeightShift X X' j) : ∀ (n : ℕ) (x : X.obj),
    X'.obj.action (F ^ n) (S.toEquiv x) = S.toEquiv (X.obj.action (F ^ n) x)
  | 0, x => by simp
  | n + 1, x => by
    rw [pow_succ', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, action_F_pow S n,
      S.map_F]

/-- The pivot of the shifted module. -/
lemma pivotMap_toEquiv (S : WeightShift X X' j) (x : X.obj) :
    pivotMap X' (S.toEquiv x) = qPow r ((j : ℂ) * r) ^ (r - 1) • S.toEquiv (pivotMap X x) := by
  refine LinearMap.congr_fun (f := pivotMap X' ∘ₗ S.toEquiv.toLinearMap)
    (g := qPow r ((j : ℂ) * r) ^ (r - 1) • (S.toEquiv.toLinearMap ∘ₗ pivotMap X))
    (linearMap_ext_of_iSup X.property.1 fun μ x hx => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, pivotMap,
    action_Kinv_pow X'.property (S.map_weight μ x hx), action_Kinv_pow X.property hx, map_smul,
    smul_smul]
  rw [← qPow_intCast_mul_self_neg, ← qPow_nat_mul, ← qPow_add]
  congr 2
  ring

/-- **The braiding under shifts.** -/
theorem intertwines_braiding (S : WeightShift X X' j) (T : WeightShift Y Y' k) {g : ℂ}
    (hg : k = 0 ∨ weightDegree (QuotientAddGroup.mk g) X) :
    Intertwines (tensor S T) (tensor T S)
      (qPow r ((j : ℂ) * k * r * r / 2 + k * r * g)) (β_ X Y).hom (β_ X' Y').hom := fun t => by
  refine LinearMap.congr_fun (f := linearMap (β_ X' Y').hom ∘ₗ (tensor S T).toEquiv.toLinearMap)
    (g := qPow r ((j : ℂ) * k * r * r / 2 + k * r * g) •
      ((tensor T S).toEquiv.toLinearMap ∘ₗ linearMap (β_ X Y).hom))
    (tensor_ext_weight X.property Y.property fun μ ν x hx y hy => ?_) t
  show rMatrixBraiding X'.obj Y'.obj (S.toEquiv x ⊗ₜ[ℂ] T.toEquiv (lineSign Y (-j) 0 y)) =
    qPow r ((j : ℂ) * k * r * r / 2 + k * r * g) •
      (tensor T S).toEquiv (rMatrixBraiding X.obj Y.obj (x ⊗ₜ[ℂ] y))
  rw [lineSign_apply (-j) 0 hy, map_smul, TensorProduct.tmul_smul, map_smul,
    rMatrixBraiding_tmul (S.map_weight μ x hx) (T.map_weight ν y hy),
    rMatrixBraiding_tmul hx hy, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, tensor_toEquiv_tmul]
  rw [S.action_E_pow, T.action_F_pow,
    lineSign_apply (-k) 0 (E_pow_mem_weightSpace hx n), map_smul, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, ← qPow_nat_mul]
  simp only [smul_smul]
  by_cases hx0 : x = 0
  · simp [hx0]
  congr 1
  have key : qPow r ((k : ℂ) * r * (μ + 2 * n)) = qPow r (k * r * g) := by
    rcases hg with rfl | hg
    · simp
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq.1 (hg μ ((Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩)))
    rw [zsmul_eq_mul] at hi
    refine Eq.trans (congrArg _ ?_) (qPow_add_two_mul (k * r * g) (k * (n - i)))
    push_cast
    linear_combination ((k : ℂ) * r) * hi
  have e₁ : qPow r ((j : ℂ) * k * r * r / 2 + k * r * g) =
      qPow r ((j : ℂ) * k * r * r / 2) * qPow r (k * r * (μ + 2 * n)) := by rw [key, qPow_add]
  rw [e₁]
  simp only [← mul_assoc, mul_comm _ (rMatrixCoeff r n)]
  simp only [mul_assoc, ← qPow_add]
  congr 2
  push_cast
  ring

/-- The crossing of the other sign under shifts. -/
theorem intertwines_braiding_inv (S : WeightShift X X' j) (T : WeightShift Y Y' k) {g : ℂ}
    (hg : j = 0 ∨ weightDegree (QuotientAddGroup.mk g) Y) :
    Intertwines (tensor S T) (tensor T S)
      (qPow r (-((k : ℂ) * j * r * r / 2 + j * r * g))) (β_ Y X).inv (β_ Y' X').inv := by
  rw [qPow_neg]
  exact (intertwines_braiding T S hg).inv (qPow_ne_zero _ _)

/-- The coevaluation under shifts. -/
theorem intertwines_coevaluation (S : WeightShift X X' j) :
    Intertwines (WeightShift.refl (𝟙_ (UnrolledWeightModule r))) (tensor S S.dual) 1
      (η_ X Xᘁ) (η_ X' X'ᘁ) := fun a => by
  rw [one_smul]
  refine LinearMap.congr_fun (f := linearMap (η_ X' X'ᘁ))
    (g := (tensor S S.dual).toEquiv.toLinearMap ∘ₗ linearMap (η_ X Xᘁ))
    (LinearMap.ext_ring ?_) a
  show coevaluation ℂ X'.obj (1 : ℂ) = (tensor S S.dual).toEquiv (coevaluation ℂ X.obj (1 : ℂ))
  have hT : ∀ (x : X.obj) (f : Module.Dual ℂ X.obj), (tensor S S.dual).toEquiv (x ⊗ₜ[ℂ] f) =
      S.toEquiv x ⊗ₜ[ℂ] (f ∘ₗ S.toEquiv.symm.toLinearMap) := fun x f => by
    refine congrArg (S.toEquiv x ⊗ₜ[ℂ] ·) (LinearMap.ext fun y => ?_)
    show (show Module.Dual ℂ X.obj from lineSign (Xᘁ) (-j) 0 f)
      (lineSign X (-j) 0 (S.toEquiv.symm y)) = f (S.toEquiv.symm y)
    rw [lineSign_rightDual]
    exact congrArg f (LinearEquiv.symm_apply_apply (lineSignEquiv X (-j)) _)
  have hc : ∀ {W : UnrolledWeightModule r} (y : W.obj), dualTensorHom ℂ W.obj W.obj
      (TensorProduct.comm ℂ _ _ (coevaluation ℂ W.obj (1 : ℂ))) y = y := fun {W} y => by
    rw [coevaluation_apply_one, map_sum, map_sum, LinearMap.sum_apply]
    exact ((Module.Basis.ofVectorSpace ℂ W.obj).sum_repr y)
  have hconj : ∀ t : X.obj ⊗[ℂ] Module.Dual ℂ X.obj, ∀ y, dualTensorHom ℂ X'.obj X'.obj
      (TensorProduct.comm ℂ _ _ ((tensor S S.dual).toEquiv t)) y =
      S.toEquiv (dualTensorHom ℂ X.obj X.obj (TensorProduct.comm ℂ _ _ t) (S.toEquiv.symm y)) :=
    fun t y => by
    refine LinearMap.congr_fun (f := LinearMap.applyₗ y ∘ₗ dualTensorHom ℂ X'.obj X'.obj ∘ₗ
        (TensorProduct.comm ℂ X'.obj (Module.Dual ℂ X'.obj)).toLinearMap ∘ₗ
        (tensor S S.dual).toEquiv.toLinearMap)
      (g := S.toEquiv.toLinearMap ∘ₗ LinearMap.applyₗ (S.toEquiv.symm y) ∘ₗ
        dualTensorHom ℂ X.obj X.obj ∘ₗ
        (TensorProduct.comm ℂ X.obj (Module.Dual ℂ X.obj)).toLinearMap)
      (TensorProduct.ext' fun x f => ?_) t
    obtain ⟨f, rfl⟩ : ∃ g : Module.Dual ℂ X.obj, g = f := ⟨f, rfl⟩
    refine (congrArg (fun z => dualTensorHom ℂ X'.obj X'.obj (TensorProduct.comm ℂ _ _ z) y)
      (hT x f)).trans ?_
    show f (S.toEquiv.symm y) • S.toEquiv x = S.toEquiv (f (S.toEquiv.symm y) • x)
    rw [map_smul]
  refine (TensorProduct.comm ℂ X'.obj (Module.Dual ℂ X'.obj)).injective
    ((dualTensorHomEquiv ℂ X'.obj X'.obj).injective (LinearMap.ext fun y => ?_))
  exact (hc y).trans ((hconj _ y).trans
    ((congrArg S.toEquiv (hc _)).trans (S.toEquiv.apply_symm_apply y))).symm

/-- The evaluation under shifts. -/
theorem intertwines_evaluation (S : WeightShift X X' j) :
    Intertwines (tensor S.dual S) (WeightShift.refl (𝟙_ (UnrolledWeightModule r))) 1
      (ε_ X Xᘁ) (ε_ X' X'ᘁ) := fun t => by
  rw [one_smul]
  refine LinearMap.congr_fun (f := linearMap (ε_ X' X'ᘁ) ∘ₗ (tensor S.dual S).toEquiv.toLinearMap)
    (g := linearMap (ε_ X Xᘁ)) (TensorProduct.ext' fun f x => ?_) t
  show (show Module.Dual ℂ X.obj from f) (lineSign X (-j) 0
      (S.toEquiv.symm (S.toEquiv (lineSign X (-(-j)) 0 x)))) =
    (show Module.Dual ℂ X.obj from f) x
  rw [LinearEquiv.symm_apply_apply, neg_neg]
  exact congrArg _ (LinearEquiv.symm_apply_apply (lineSignEquiv X j) x)

/-- The opposite evaluation under shifts. -/
theorem intertwines_leftEvaluation (S : WeightShift X X' j) :
    Intertwines (tensor S S.dual) (WeightShift.refl (𝟙_ (UnrolledWeightModule r)))
      (qPow r ((j : ℂ) * r) ^ (r - 1)) (leftEvaluation X) (leftEvaluation X') := fun t => by
  refine LinearMap.congr_fun (f := linearMap (leftEvaluation X') ∘ₗ
      (tensor S S.dual).toEquiv.toLinearMap)
    (g := qPow r ((j : ℂ) * r) ^ (r - 1) • linearMap (leftEvaluation X))
    (TensorProduct.ext' fun x f => ?_) t
  obtain ⟨f, rfl⟩ : ∃ g : Module.Dual ℂ X.obj, g = f := ⟨f, rfl⟩
  refine (linearMap_leftEvaluation X' _ _).trans ?_
  refine Eq.trans ?_ (congrArg (qPow r ((j : ℂ) * r) ^ (r - 1) • ·)
    (linearMap_leftEvaluation X x f)).symm
  refine (lineSign_rightDual (-j) f _).trans ?_
  show f (lineSign X (-(-j)) 0 (lineSign X (-j) 0
      (S.toEquiv.symm (pivotMap X' (S.toEquiv x))))) = _
  rw [S.pivotMap_toEquiv, map_smul, LinearEquiv.symm_apply_apply, map_smul, map_smul, map_smul]
  exact congrArg (fun z => _ • f z) (LinearEquiv.symm_apply_apply (lineSignEquiv X (-j)) _)

/-- The opposite coevaluation under shifts. -/
theorem intertwines_leftCoevaluation (S : WeightShift X X' j) :
    Intertwines (WeightShift.refl (𝟙_ (UnrolledWeightModule r))) (tensor S.dual S)
      (qPow r ((j : ℂ) * r) ^ (r - 1)) (leftCoevaluation X) (leftCoevaluation X') := fun a => by
  refine LinearMap.congr_fun (f := linearMap (leftCoevaluation X'))
    (g := qPow r ((j : ℂ) * r) ^ (r - 1) •
      ((tensor S.dual S).toEquiv.toLinearMap ∘ₗ linearMap (leftCoevaluation X)))
    (LinearMap.ext_ring ?_) a
  have hconj : ∀ t : Module.Dual ℂ X.obj ⊗[ℂ] X.obj, ∀ y, dualTensorHom ℂ X'.obj X'.obj
      ((tensor S.dual S).toEquiv t) y = S.toEquiv (lineSign X j 0
        (dualTensorHom ℂ X.obj X.obj t (lineSign X (-j) 0 (S.toEquiv.symm y)))) := fun t y => by
    refine LinearMap.congr_fun (f := LinearMap.applyₗ y ∘ₗ dualTensorHom ℂ X'.obj X'.obj ∘ₗ
        (tensor S.dual S).toEquiv.toLinearMap)
      (g := S.toEquiv.toLinearMap ∘ₗ lineSign X j 0 ∘ₗ
        LinearMap.applyₗ (lineSign X (-j) 0 (S.toEquiv.symm y)) ∘ₗ dualTensorHom ℂ X.obj X.obj)
      (TensorProduct.ext' fun f x => ?_) t
    obtain ⟨f, rfl⟩ : ∃ g : Module.Dual ℂ X.obj, g = f := ⟨f, rfl⟩
    show f (lineSign X (-j) 0 (S.toEquiv.symm y)) • S.toEquiv (lineSign X (-(-j)) 0 x) =
      S.toEquiv (lineSign X j 0 (f (lineSign X (-j) 0 (S.toEquiv.symm y)) • x))
    rw [neg_neg, map_smul, map_smul]
  refine (dualTensorHomEquiv ℂ X'.obj X'.obj).injective (LinearMap.ext fun y => ?_)
  obtain ⟨z, rfl⟩ := pivotMap_surjective X' y
  refine (dualTensorHom_leftCoevaluation X' z).trans ?_
  obtain ⟨x, rfl⟩ := S.toEquiv.surjective z
  have hsm : ∀ (c : ℂ) (t : Module.Dual ℂ X'.obj ⊗[ℂ] X'.obj) (z : X'.obj),
      dualTensorHom ℂ X'.obj X'.obj (c • t) (c • z) =
        (c * c) • dualTensorHom ℂ X'.obj X'.obj t z := fun c t z => by simp [smul_smul]
  show _ = dualTensorHom ℂ X'.obj X'.obj (qPow r ((j : ℂ) * r) ^ (r - 1) •
    (tensor S.dual S).toEquiv (linearMap (leftCoevaluation X) (1 : ℂ))) (pivotMap X' (S.toEquiv x))
  rw [S.pivotMap_toEquiv]
  refine Eq.trans ?_ (hsm _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ • ·) (hconj _ _)).symm
  rw [LinearEquiv.symm_apply_apply, ← pivotMap_lineSign, dualTensorHom_leftCoevaluation]
  have hs : qPow r ((j : ℂ) * r) ^ (r - 1) * qPow r ((j : ℂ) * r) ^ (r - 1) = 1 := by
    rw [← mul_pow]
    nth_rewrite 1 [← qPow_intCast_mul_self_neg]
    rw [mul_comm, qPow_mul_neg, one_pow]
  rw [hs, one_smul]
  exact (congrArg S.toEquiv (LinearEquiv.apply_symm_apply (lineSignEquiv X j) x)).symm

end WeightShift

end Canon.UnrolledWeightModule
