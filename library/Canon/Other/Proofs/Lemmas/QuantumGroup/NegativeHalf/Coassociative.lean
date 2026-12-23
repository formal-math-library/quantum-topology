import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Coproduct

/-!
# The coalgebra `f`

The comultiplication `r` of `f` is coassociative, and the augmentation is a counit for it.

## Main statements

* `Canon.NegativeHalf.coproduct_coassoc`
* `Canon.NegativeHalf.lid_augmentation_coproduct`, `Canon.NegativeHalf.rid_augmentation_coproduct`
-/

noncomputable section

open scoped TensorProduct

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I}

/-- The comultiplication commutes with the automorphisms `σ_i`. -/
lemma coproduct_twist (i : I) (x : NegativeHalf D) :
    coproduct D (twist i x) =
      TensorProduct.map (twist i).toLinearMap (twist i).toLinearMap (coproduct D x) := by
  have key : ∀ x : NegativeHalf D, ∀ v,
      coproductAction D (twist i x)
          (TensorProduct.map (twist i).toLinearMap (twist i).toLinearMap v) =
        TensorProduct.map (twist i).toLinearMap (twist i).toLinearMap (coproductAction D x v) := by
    intro x
    induction x using induction with
    | algebraMap r => intro v; simp [Algebra.algebraMap_eq_smul_one]
    | theta l =>
      intro v
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp [twist_comm i l, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      | add u v hu hv => simp only [map_add, hu, hv]
    | mul a b ha hb => intro v; simp only [map_mul, Module.End.mul_apply, ← ha, ← hb]
    | add a b ha hb => intro v; simp only [map_add, LinearMap.add_apply, ha, hb]
  simpa [coproduct_apply] using key x (1 ⊗ₜ 1)

lemma coproduct_theta_mul (i : I) (a : NegativeHalf D) :
    coproduct D (theta i * a) = coproductAction D (theta i) (coproduct D a) := by
  rw [coproduct_apply, map_mul, Module.End.mul_apply, ← coproduct_apply]

/-- `r` is coassociative. -/
lemma coproduct_coassoc (x : NegativeHalf D) :
    TensorProduct.assoc (RatFunc ℚ) _ _ _ ((coproduct D).rTensor _ (coproduct D x)) =
      (coproduct D).lTensor _ (coproduct D x) := by
  suffices key : ∀ a w : NegativeHalf D,
      TensorProduct.assoc (RatFunc ℚ) _ _ _ ((coproduct D).rTensor _ (coproduct D w)) =
        (coproduct D).lTensor _ (coproduct D w) →
      TensorProduct.assoc (RatFunc ℚ) _ _ _ ((coproduct D).rTensor _ (coproduct D (a * w))) =
        (coproduct D).lTensor _ (coproduct D (a * w)) by
    simpa using key x 1 (by simp)
  intro a
  induction a using induction with
  | algebraMap r => intro w hw; simp only [← Algebra.smul_def, map_smul, hw]
  | theta i =>
    intro w hw
    set T : Module.End (RatFunc ℚ) (NegativeHalf D ⊗[RatFunc ℚ]
        (NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D)) :=
      (Algebra.lmul (RatFunc ℚ) (NegativeHalf D) (theta i)).rTensor _ +
        TensorProduct.map (twist i).toLinearMap (leftFactor D (theta i) + rightGenerator i)
    have h1 : ∀ u, (coproduct D).lTensor _ (coproductAction D (theta i) u) =
        T ((coproduct D).lTensor _ u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp [T, coproduct_theta_mul]
      | add u v hu hv => simp only [map_add, hu, hv]
    have h2 : ∀ u, TensorProduct.assoc (RatFunc ℚ) _ _ _
          ((coproduct D).rTensor _ (coproductAction D (theta i) u)) =
        T (TensorProduct.assoc (RatFunc ℚ) _ _ _ ((coproduct D).rTensor _ u)) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [coproductAction_theta, LinearMap.add_apply, leftFactor_tmul, rightGenerator_tmul,
          map_add, LinearMap.rTensor_tmul, coproduct_theta_mul, coproduct_twist]
        induction coproduct D a using TensorProduct.induction_on with
        | zero => simp
        | tmul c d =>
          simp [T, TensorProduct.add_tmul, TensorProduct.tmul_add]
          abel
        | add u v hu hv =>
          simp only [map_add, TensorProduct.add_tmul] at hu hv ⊢
          rw [← hu, ← hv]
          abel
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [coproduct_theta_mul, h1, h2, hw]
  | mul a b ha hb => intro w hw; rw [mul_assoc]; exact ha _ (hb _ hw)
  | add a b ha hb => intro w hw; simp only [add_mul, map_add, ha _ hw, hb _ hw]

lemma augmentation_twist (i : I) (x : NegativeHalf D) :
    augmentation D (twist i x) = augmentation D x := by
  induction x using induction with
  | algebraMap r => simp
  | theta l => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The augmentation is a left counit for `r`. -/
lemma lid_augmentation_coproduct (x : NegativeHalf D) :
    TensorProduct.lid (RatFunc ℚ) _
      ((augmentation D).toLinearMap.rTensor _ (coproduct D x)) = x := by
  suffices key : ∀ a v, TensorProduct.lid (RatFunc ℚ) _
      ((augmentation D).toLinearMap.rTensor _ (coproductAction D a v)) =
        a * TensorProduct.lid (RatFunc ℚ) _ ((augmentation D).toLinearMap.rTensor _ v) by
    simpa [coproduct_apply] using key x (1 ⊗ₜ 1)
  intro a
  induction a using induction with
  | algebraMap r => intro v; simp [← Algebra.smul_def]
  | theta i =>
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [augmentation_twist]
    | add u v hu hv => simp only [map_add, hu, hv, mul_add]
  | mul a c ha hc => intro v; rw [map_mul, Module.End.mul_apply, ha, hc, mul_assoc]
  | add a c ha hc => intro v; simp only [map_add, LinearMap.add_apply, ha, hc, add_mul]

/-- The augmentation is a right counit for `r`. -/
lemma rid_augmentation_coproduct (x : NegativeHalf D) :
    TensorProduct.rid (RatFunc ℚ) _
      ((augmentation D).toLinearMap.lTensor _ (coproduct D x)) = x := by
  suffices key : ∀ a v, TensorProduct.rid (RatFunc ℚ) _
      ((augmentation D).toLinearMap.lTensor _ (coproductAction D a v)) =
        a * TensorProduct.rid (RatFunc ℚ) _ ((augmentation D).toLinearMap.lTensor _ v) by
    simpa [coproduct_apply] using key x (1 ⊗ₜ 1)
  intro a
  induction a using induction with
  | algebraMap r => intro v; simp [← Algebra.smul_def]
  | theta i =>
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp
    | add u v hu hv => simp only [map_add, hu, hv, mul_add]
  | mul a c ha hc => intro v; rw [map_mul, Module.End.mul_apply, ha, hc, mul_assoc]
  | add a c ha hc => intro v; simp only [map_add, LinearMap.add_apply, ha, hc, add_mul]


end Canon.NegativeHalf

end
