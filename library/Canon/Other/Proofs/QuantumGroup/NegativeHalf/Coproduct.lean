import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Form
import Canon.Other.Proofs.Lemmas.QuantumGroup.Serre
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# The comultiplication of Lusztig's algebra `f`

The tensor square of `f` with the product twisted by powers of `q`, the comultiplication `r`, and
the adjunction between `r` and multiplication for the bilinear form.

## Main definitions

* `Canon.NegativeHalf.twistedMul`: the twisted product on `f ⊗ f`.
* `Canon.NegativeHalf.coproduct`: the map `r`.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I}

/-- Left multiplication on the first tensor factor. -/
def leftFactor (D : CartanDatum I) : NegativeHalf D →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D) :=
  (Module.End.rTensorAlgHom (RatFunc ℚ) (NegativeHalf D) (NegativeHalf D)).comp
    (Algebra.lmul (RatFunc ℚ) (NegativeHalf D))

@[simp] lemma leftFactor_tmul (x a b : NegativeHalf D) :
    leftFactor D x (a ⊗ₜ b) = (x * a) ⊗ₜ b := rfl

lemma twist_comm (i j : I) (x : NegativeHalf D) : twist i (twist j x) = twist j (twist i x) := by
  induction x using induction with
  | algebraMap r => simp
  | theta l => simp [smul_smul, mul_comm]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The operator `σ_i ⊗ (θ_i ·)`: left multiplication by `1 ⊗ θ_i` in the twisted product. -/
def rightGenerator (i : I) :
    Module.End (RatFunc ℚ) (NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D) :=
  TensorProduct.map (twist i).toLinearMap (Algebra.lmul (RatFunc ℚ) (NegativeHalf D) (theta i))

@[simp] lemma rightGenerator_tmul (i : I) (a b : NegativeHalf D) :
    rightGenerator i (a ⊗ₜ b) = twist i a ⊗ₜ (theta i * b) := rfl

lemma rightGenerator_pow_tmul (i : I) (n : ℕ) (a b : NegativeHalf D) :
    (rightGenerator i ^ n) (a ⊗ₜ b) = (twist i)^[n] a ⊗ₜ (theta i ^ n * b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, rightGenerator_tmul, Function.iterate_succ_apply',
      pow_succ', mul_assoc]

lemma twist_iterate_comm (i j : I) (n : ℕ) (a : NegativeHalf D) :
    twist j ((twist i)^[n] a) = (twist i)^[n] (twist j a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', twist_comm, ih]

lemma quantumSerre_rightGenerator {i j : I} (h : i ≠ j) :
    D.quantumSerre qVar (rightGenerator (D := D)) i j = 0 := by
  refine TensorProduct.ext' fun a b => ?_
  set r := (1 - D.a i j).toNat with hr
  have key : ∀ s ∈ Finset.range (r + 1),
      (rightGenerator i ^ (r - s) * rightGenerator j * rightGenerator i ^ s :
        Module.End (RatFunc ℚ) (NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D)) (a ⊗ₜ b) =
        twist j ((twist i)^[r] a) ⊗ₜ[RatFunc ℚ]
          (theta i ^ (r - s) * theta j * theta i ^ s * b) := by
    intro s hs
    rw [Finset.mem_range] at hs
    simp only [Module.End.mul_apply, rightGenerator_pow_tmul, rightGenerator_tmul, mul_assoc]
    congr 1
    rw [← twist_iterate_comm i j, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega)]
  simp only [CartanDatum.quantumSerre, ← hr, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply]
  rw [Finset.sum_congr rfl fun s hs => by rw [key s hs]]
  simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, ← smul_mul_assoc,
    ← Finset.sum_mul]
  have h0 := quantumSerre_theta (D := D) h
  simp only [CartanDatum.quantumSerre, ← hr] at h0
  simp only [← smul_mul_assoc] at h0
  rw [h0, zero_mul, TensorProduct.tmul_zero]

/-- Left multiplication by `1 ⊗ x` in the twisted product. -/
def rightFactor (D : CartanDatum I) : NegativeHalf D →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D) :=
  lift rightGenerator fun _ _ h => quantumSerre_rightGenerator h

@[simp] lemma rightFactor_theta (i : I) : rightFactor D (theta i) = rightGenerator i :=
  lift_theta _ _ i

/-- The product of the tensor square of `f` that is twisted by the pairing of weights:
`(x₁ ⊗ x₂)(x₁' ⊗ x₂') = q ^ -(|x₂|·|x₁'|) • (x₁ x₁' ⊗ x₂ x₂')` for homogeneous elements.



-/
def twistedMul (D : CartanDatum I) :
    NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D →ₗ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D) :=
  TensorProduct.lift
    (((LinearMap.mul (RatFunc ℚ) _).comp (leftFactor D).toLinearMap).compl₂
      (rightFactor D).toLinearMap)

lemma twistedMul_tmul_left (a b : NegativeHalf D) :
    twistedMul D (a ⊗ₜ b) = leftFactor D a * rightFactor D b := rfl

lemma rightFactor_one_tmul_one (b : NegativeHalf D) :
    rightFactor D b (1 ⊗ₜ 1) = 1 ⊗ₜ b := by
  suffices key : ∀ b c : NegativeHalf D, rightFactor D c (1 ⊗ₜ 1) = 1 ⊗ₜ c →
      rightFactor D (b * c) (1 ⊗ₜ 1) = 1 ⊗ₜ (b * c) by
    simpa using key b 1 (by simp)
  intro b
  induction b using induction with
  | algebraMap r => intro c hc; simp [← Algebra.smul_def, hc, TensorProduct.tmul_smul]
  | theta i => intro c hc; simp [hc]
  | mul a a' ha ha' => intro c hc; rw [mul_assoc]; exact ha _ (ha' _ hc)
  | add a a' ha ha' =>
    intro c hc
    rw [add_mul, map_add, LinearMap.add_apply, ha _ hc, ha' _ hc, TensorProduct.tmul_add]

/-- `1 ⊗ 1` is a right unit for the twisted product. -/
lemma twistedMul_one (u : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D) :
    twistedMul D u (1 ⊗ₜ 1) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [twistedMul_tmul_left, rightFactor_one_tmul_one]
  | add u v hu hv => simp [hu, hv]

/-- The left regular representation of `r(θ_i) = θ_i ⊗ 1 + 1 ⊗ θ_i` satisfies the quantum Serre
relations. -/
lemma quantumSerre_coproductAction {i j : I} (h : i ≠ j) :
    D.quantumSerre qVar (fun l => leftFactor D (theta l) + rightGenerator l) i j = 0 := by
  have hd : ∀ l m : I, leftFactor D (theta l) * rightGenerator m =
      ((qVar ^ D.dot l m : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (rightGenerator m * leftFactor D (theta l)) := by
    intro l m
    refine TensorProduct.ext' fun a b => ?_
    simp [TensorProduct.smul_tmul', smul_smul, D.dot_comm l m,
      mul_inv_cancel₀ (zpow_ne_zero (D.dot m l) (RatFunc.X_ne_zero (K := ℚ)))]
  rw [D.quantumSerre_add qVar _ _ h, quantumSerre_rightGenerator h, add_zero,
    ← D.map_quantumSerre qVar (leftFactor D), quantumSerre_theta h, map_zero]
  · rw [hd, ← zpow_natCast, ← zpow_mul, D.dot_self, mul_comm (2 : ℤ)]
  · rw [hd, ← zpow_natCast, ← zpow_mul]
    rfl
  · rw [hd, ← zpow_natCast, ← zpow_mul, D.dot_comm]
    rfl

/-- The left regular representation of `r`. -/
def coproductAction (D : CartanDatum I) : NegativeHalf D →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D) :=
  lift _ fun _ _ h => quantumSerre_coproductAction h

@[simp] lemma coproductAction_theta (i : I) :
    coproductAction D (theta i) = leftFactor D (theta i) + rightGenerator i :=
  lift_theta _ _ i

/-- The comultiplication `r` of `f`: the algebra homomorphism into the twisted tensor square with
`r θ_i = θ_i ⊗ 1 + 1 ⊗ θ_i`.




-/
def coproduct (D : CartanDatum I) :
    NegativeHalf D →ₗ[RatFunc ℚ] NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D :=
  (LinearMap.applyₗ ((1 : NegativeHalf D) ⊗ₜ 1)).comp (coproductAction D).toLinearMap

lemma coproduct_apply (x : NegativeHalf D) :
    coproduct D x = coproductAction D x (1 ⊗ₜ 1) := rfl

@[simp] lemma coproduct_one : coproduct D 1 = 1 ⊗ₜ 1 := by simp [coproduct_apply]

@[simp] lemma coproduct_theta (i : I) :
    coproduct D (theta i) = theta i ⊗ₜ 1 + 1 ⊗ₜ theta i := by
  simp [coproduct_apply]

lemma leftFactor_mul_rightGenerator (i : I) (a : NegativeHalf D) :
    rightGenerator i * leftFactor D a = leftFactor D (twist i a) * rightGenerator i :=
  TensorProduct.ext' fun x y => by simp

lemma twistedMul_coproductAction (x : NegativeHalf D)
    (v : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D) :
    twistedMul D (coproductAction D x v) = coproductAction D x * twistedMul D v := by
  induction x using induction generalizing v with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | theta i =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [coproductAction_theta, LinearMap.add_apply, leftFactor_tmul, rightGenerator_tmul,
        map_add, twistedMul_tmul_left, map_mul, rightFactor_theta, add_mul]
      rw [← mul_assoc (rightGenerator i), leftFactor_mul_rightGenerator]
      simp only [mul_assoc]
    | add u v hu hv => simp only [map_add, hu, hv, mul_add]
  | mul a b ha hb => rw [map_mul, Module.End.mul_apply, ha, hb, mul_assoc]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_mul]

/-- `r` is multiplicative for the twisted product. -/
lemma coproduct_mul (x y : NegativeHalf D) :
    coproduct D (x * y) = twistedMul D (coproduct D x) (coproduct D y) := by
  rw [coproduct_apply x, twistedMul_coproductAction, Module.End.mul_apply, twistedMul_tmul_left]
  simp [coproduct_apply]

/-- The form on the tensor square, `(a ⊗ b, a' ⊗ b') = (a, a') (b, b')`. -/
def tensorForm (D : CartanDatum I) :
    LinearMap.BilinForm (RatFunc ℚ) (NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D) :=
  LinearMap.BilinForm.tensorDistrib (RatFunc ℚ) (RatFunc ℚ) (form D ⊗ₜ form D)

@[simp] lemma tensorForm_tmul (a b a' b' : NegativeHalf D) :
    tensorForm D (a ⊗ₜ b) (a' ⊗ₜ b') = form D a a' * form D b b' := by
  simp [tensorForm, mul_comm]

lemma skewDerivation_twist (i j : I) (a : NegativeHalf D) :
    skewDerivation i (twist j a) =
      ((qVar ^ (-D.dot i j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • twist j (skewDerivation i a) := by
  induction a using induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | theta l =>
    rw [twist_theta, map_smul, skewDerivation_theta]
    split_ifs with h
    · subst h
      simp [D.dot_comm]
    · simp
  | mul a b ha hb =>
    rw [map_mul, skewDerivation_mul, skewDerivation_mul, ha, hb, twist_comm i j, map_add, map_mul,
      map_mul, smul_add, smul_mul_assoc, mul_smul_comm]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]

/-- `(e'_i ⊗ id) ∘ r = r ∘ e'_i`. -/
lemma rTensor_skewDerivation_coproduct (i : I) (y : NegativeHalf D) :
    (skewDerivation i).rTensor _ (coproduct D y) = coproduct D (skewDerivation i y) := by
  suffices key : ∀ a w : NegativeHalf D,
      (skewDerivation i).rTensor _ (coproduct D w) = coproduct D (skewDerivation i w) →
      (skewDerivation i).rTensor _ (coproduct D (a * w)) =
        coproduct D (skewDerivation i (a * w)) by
    simpa using key y 1 (by simp)
  intro a
  classical
  induction a using induction with
  | algebraMap r => intro w hw; simp only [← Algebra.smul_def, map_smul, hw]
  | theta m =>
    intro w hw
    have hl : ∀ u : NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D,
        (skewDerivation i).rTensor _ (coproductAction D (theta m) u) =
          (if m = i then (1 : RatFunc ℚ) else 0) • u +
            ((qVar ^ (-D.dot i m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
              coproductAction D (theta m) ((skewDerivation i).rTensor _ u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [coproductAction_theta, LinearMap.add_apply, map_add, leftFactor_tmul,
          rightGenerator_tmul, LinearMap.rTensor_tmul, skewDerivation_mul, skewDerivation_twist,
          TensorProduct.add_tmul, smul_add, twist_theta, smul_mul_assoc, TensorProduct.smul_tmul',
          skewDerivation_theta, add_assoc]
        split_ifs <;> simp
      | add u v hu hv =>
        simp only [map_add, hu, hv, smul_add]
        abel
    rw [coproduct_apply, map_mul, Module.End.mul_apply, ← coproduct_apply, hl, hw,
      skewDerivation_mul, map_add, twist_theta, smul_mul_assoc, map_smul, skewDerivation_theta,
      ite_mul, one_mul, zero_mul, coproduct_apply (theta m * _), map_mul, Module.End.mul_apply]
    simp only [← coproduct_apply]
    split_ifs <;> simp
  | mul a b ha hb => intro w hw; rw [mul_assoc]; exact ha _ (hb _ hw)
  | add a b ha hb => intro w hw; simp only [add_mul, map_add, ha _ hw, hb _ hw]

/-- Multiplication is adjoint to `r`: `(x * x', y) = (x ⊗ x', r y)`. -/
lemma form_mul_coproduct (x x' y : NegativeHalf D) :
    form D (x * x') y = tensorForm D (x ⊗ₜ x') (coproduct D y) := by
  have h1 : ∀ x' y : NegativeHalf D,
      form D ((1 : NegativeHalf D) * x') y = tensorForm D (1 ⊗ₜ x') (coproduct D y) := by
    intro x' y
    suffices h : TensorProduct.lid (RatFunc ℚ) _
        ((augmentation D).toLinearMap.rTensor _ (coproduct D y)) = y by
      conv_lhs => rw [one_mul, ← h]
      induction coproduct D y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [form_one_left]
      | add u v hu hv => simp only [map_add, hu, hv]
    induction y using induction with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | theta i => simp
    | mul a b ha hb =>
      have aug_mul : ∀ v, TensorProduct.lid (RatFunc ℚ) _
          ((augmentation D).toLinearMap.rTensor _ (coproductAction D a v)) =
            a * TensorProduct.lid (RatFunc ℚ) _
              ((augmentation D).toLinearMap.rTensor _ v) := by
        clear ha hb
        induction a using induction with
        | algebraMap r => intro v; simp [← Algebra.smul_def]
        | theta i =>
          intro v
          induction v using TensorProduct.induction_on with
          | zero => simp
          | tmul c d =>
            have hc : augmentation D (twist i c) = augmentation D c := by
              induction c using induction with
              | algebraMap r => simp
              | theta l => simp
              | mul a b ha hb => simp [ha, hb]
              | add a b ha hb => simp [ha, hb]
            simp [hc]
          | add u v hu hv => simp only [map_add, hu, hv, mul_add]
        | mul a c ha hc => intro v; rw [map_mul, Module.End.mul_apply, ha, hc, mul_assoc]
        | add a c ha hc => intro v; simp only [map_add, LinearMap.add_apply, ha, hc, add_mul]
      rw [coproduct_apply, map_mul, Module.End.mul_apply, ← coproduct_apply, aug_mul, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  suffices key : ∀ a b : NegativeHalf D,
      (∀ x' y, form D (b * x') y = tensorForm D (b ⊗ₜ x') (coproduct D y)) →
      ∀ x' y, form D (a * b * x') y = tensorForm D ((a * b) ⊗ₜ x') (coproduct D y) by
    simpa using key x 1 h1 x' y
  intro a
  induction a using induction with
  | algebraMap r =>
    intro b hb x' y
    rw [← Algebra.smul_def, smul_mul_assoc, map_smul, LinearMap.smul_apply, hb,
      ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply]
  | theta i =>
    intro b hb x' y
    rw [mul_assoc, form_theta_mul, hb, ← rTensor_skewDerivation_coproduct]
    induction coproduct D y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [form_theta_mul, mul_assoc]
    | add u v hu hv => simp only [map_add, mul_add, hu, hv]
  | mul a c ha hc =>
    intro b hb x' y
    rw [mul_assoc a c b]
    exact ha _ (hc _ hb) x' y
  | add a c ha hc =>
    intro b hb x' y
    simp only [add_mul, map_add, LinearMap.add_apply, TensorProduct.add_tmul, ha _ hb, hc _ hb]

end Canon.NegativeHalf

end
