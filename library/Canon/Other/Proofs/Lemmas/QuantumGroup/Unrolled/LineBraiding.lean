import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.BracketSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Line

/-!
# Braiding with the one-dimensional modules

A weight vector braids with the module of weight `k r` by a power of `q` linear in its weight. On
a module of one degree this is a constant times a sign operator, which is multiplicative on tensor
products and natural.

## Main definitions

* `Canon.UnrolledWeightModule.lineSign`

## Main results

* `Canon.UnrolledWeightModule.rMatrixBraiding_lineSign`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {X Y : UnrolledWeightModule r}

/-- A weight vector braided over the one-dimensional module. -/
theorem rMatrixBraiding_lineModule_right {μ : ℂ} {x : X.obj} (hx : x ∈ weightSpace X.obj μ)
    (k : ℤ) (z : (lineModule r k).obj) :
    rMatrixBraiding X.obj (lineModule r k).obj (x ⊗ₜ[ℂ] z) =
      qPow r (μ * (k * r) / 2) • (z ⊗ₜ[ℂ] x) := by
  rw [rMatrixBraiding_tmul hx (mem_weightSpace_lineModule k z), Finset.sum_eq_single 0]
  · simp [rMatrixCoeff]
  · intro n _ hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h : (lineModule r k).obj.action F z = 0 := by
      rw [lineModule_action, lineCharacter, lift_F, zero_smul]
    rw [pow_succ, map_mul, Module.End.mul_apply, h, map_zero, TensorProduct.zero_tmul, smul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (NeZero.pos r)) h

/-- A weight vector braided under the one-dimensional module. -/
theorem rMatrixBraiding_lineModule_left {μ : ℂ} {x : X.obj} (hx : x ∈ weightSpace X.obj μ)
    (k : ℤ) (z : (lineModule r k).obj) :
    rMatrixBraiding (lineModule r k).obj X.obj (z ⊗ₜ[ℂ] x) =
      qPow r (μ * (k * r) / 2) • (x ⊗ₜ[ℂ] z) := by
  rw [rMatrixBraiding_tmul (mem_weightSpace_lineModule k z) hx, Finset.sum_eq_single 0]
  · simp [rMatrixCoeff]; ring_nf
  · intro n _ hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ (E : UnrolledQuantumGroup.Carrier r), map_mul (lineModule r k).obj.action,
      Module.End.mul_apply, lineModule_action_E, map_zero, TensorProduct.tmul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (NeZero.pos r)) h

variable (k : ℤ) (g : ℂ) (X)

/-- The braiding with the module of weight `k r`, divided by its value at the weight `g`. -/
def lineSign : Module.End ℂ X.obj :=
  eigenMap (X.obj.action H) fun μ => qPow r ((μ - g) * (k * r) / 2)

variable {X}

theorem lineSign_apply {μ : ℂ} {x : X.obj} (hx : x ∈ weightSpace X.obj μ) :
    lineSign X k g x = qPow r ((μ - g) * (k * r) / 2) • x :=
  eigenMap_apply (mem_weightSpace.1 hx) _

theorem lineSign_pow_apply {μ : ℂ} {x : X.obj} (hx : x ∈ weightSpace X.obj μ) : ∀ e : ℕ,
    (lineSign X k g ^ e) x = qPow r ((μ - g) * (k * r) / 2) ^ e • x
  | 0 => by simp
  | e + 1 => by
    rw [pow_succ', Module.End.mul_apply, lineSign_pow_apply hx e, map_smul, lineSign_apply k g hx,
      smul_smul, pow_succ]

/-- The sign at a weight of the degree squares to one. -/
theorem qPow_lineSign_sq (hX : weightDegree (QuotientAddGroup.mk g) X) {μ : ℂ} {x : X.obj}
    (hx : x ∈ weightSpace X.obj μ) (hx0 : x ≠ 0) :
    qPow r ((μ - g) * (k * r) / 2) ^ 2 = 1 := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
    (QuotientAddGroup.eq.1 (hX μ ((Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩)))
  rw [sq, ← qPow_add, show (μ - g) * (k * r) / 2 + (μ - g) * (k * r) / 2 =
    (0 : ℂ) + 2 * r * ((-(n * k) : ℤ) : ℂ) by
      simp only [zsmul_eq_mul] at hn; push_cast; linear_combination ((k : ℂ) * r) * hn,
    qPow_add_two_mul, qPow_zero]

/-- The sign operator is an involution. -/
theorem lineSign_pow_two (hX : weightDegree (QuotientAddGroup.mk g) X) :
    lineSign X k g ^ 2 = 1 := by
  refine linearMap_ext_of_iSup X.property.1 fun μ x hx => ?_
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [lineSign_pow_apply k g hx, qPow_lineSign_sq k g hX hx hx0, one_smul, Module.End.one_apply]

/-- The sign operator is natural. -/
theorem lineSign_natural (f : X ⟶ Y) (x : X.obj) :
    linearMap f (lineSign X k g x) = lineSign Y k g (linearMap f x) := by
  refine LinearMap.congr_fun (f := linearMap f ∘ₗ lineSign X k g)
    (g := lineSign Y k g ∘ₗ linearMap f) (linearMap_ext_of_iSup X.property.1 fun μ x hx => ?_) x
  have hy : linearMap f x ∈ weightSpace Y.obj μ := by
    rw [mem_weightSpace]
    exact (FinDimModule.comm_apply f.hom H x).symm.trans
      ((congrArg (linearMap f) (mem_weightSpace.1 hx)).trans (map_smul _ _ _))
  simp only [LinearMap.comp_apply, lineSign_apply k g hx, lineSign_apply k g hy, map_smul]

/-- The sign operator of a tensor product is the product of the sign operators. -/
theorem map_lineSign (g' : ℂ) :
    TensorProduct.map (lineSign X k g) (lineSign Y k g') = lineSign (X ⊗ Y) k (g + g') := by
  refine tensor_ext_weight X.property Y.property fun μ ν x hx y hy => ?_
  refine (TensorProduct.map_tmul _ _ x y).trans (Eq.trans ?_
    (lineSign_apply (X := X ⊗ Y) k (g + g') (tmul_mem_weightSpace hx hy)).symm)
  rw [lineSign_apply k g hx, lineSign_apply k g' hy, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, ← qPow_add]
  congr 2
  ring

/-- **The braiding commutes with the powers of the sign operators on both factors.** -/
theorem rMatrixBraiding_lineSign (g' : ℂ) (e : ℕ) (x : X.obj) (y : Y.obj) :
    rMatrixBraiding X.obj Y.obj ((lineSign X k g ^ e) x ⊗ₜ[ℂ] (lineSign Y k g' ^ e) y) =
      TensorProduct.map (lineSign Y k g' ^ e) (lineSign X k g ^ e)
        (rMatrixBraiding X.obj Y.obj (x ⊗ₜ[ℂ] y)) := by
  induction e generalizing x y with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    exact (LinearMap.congr_fun TensorProduct.map_id _).symm
  | succ e ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, TensorProduct.map_mul,
      Module.End.mul_apply]
    refine congrArg _ ?_
    have h₁ : lineSign X k g x ⊗ₜ[ℂ] lineSign Y k g' y = lineSign (X ⊗ Y) k (g + g') (x ⊗ₜ y) :=
      LinearMap.congr_fun (map_lineSign k g g') (x ⊗ₜ[ℂ] y)
    rw [h₁, map_lineSign k g' g, add_comm g' g]
    exact lineSign_natural k (g + g') (β_ X Y).hom (x ⊗ₜ[ℂ] y)

/-- The trivial line braids by the flip from the left. -/
theorem rMatrixBraiding_lineModule_zero_left (z : (lineModule r 0).obj) (x : X.obj) :
    rMatrixBraiding (lineModule r 0).obj X.obj (z ⊗ₜ[ℂ] x) = x ⊗ₜ[ℂ] z :=
  LinearMap.congr_fun (f := rMatrixBraiding (lineModule r 0).obj X.obj ∘ₗ
      TensorProduct.mk ℂ (lineModule r 0).obj X.obj z)
    (g := (TensorProduct.mk ℂ X.obj (lineModule r 0).obj).flip z)
    (linearMap_ext_of_iSup X.property.1 fun μ y hy =>
      (rMatrixBraiding_lineModule_left hy 0 z).trans
        ((congrArg (· • (y ⊗ₜ[ℂ] z)) (by simp)).trans (one_smul ℂ _))) x

/-- The trivial line braids by the flip from the right. -/
theorem rMatrixBraiding_lineModule_zero_right (x : X.obj) (z : (lineModule r 0).obj) :
    rMatrixBraiding X.obj (lineModule r 0).obj (x ⊗ₜ[ℂ] z) = z ⊗ₜ[ℂ] x :=
  LinearMap.congr_fun (f := rMatrixBraiding X.obj (lineModule r 0).obj ∘ₗ
      (TensorProduct.mk ℂ X.obj (lineModule r 0).obj).flip z)
    (g := TensorProduct.mk ℂ (lineModule r 0).obj X.obj z)
    (linearMap_ext_of_iSup X.property.1 fun μ y hy =>
      (rMatrixBraiding_lineModule_right hy 0 z).trans
        ((congrArg (· • (z ⊗ₜ[ℂ] y)) (by simp)).trans (one_smul ℂ _))) x

/-- The line over a module of one degree takes away a sign operator. -/
theorem rMatrixBraiding_lineModule_lineSign_left (hX : weightDegree (QuotientAddGroup.mk g) X)
    (e : ℕ) (z : (lineModule r k).obj) (x : X.obj) :
    rMatrixBraiding (lineModule r k).obj X.obj (z ⊗ₜ[ℂ] (lineSign X k g ^ (e + 1)) x) =
      qPow r (g * (k * r) / 2) • ((lineSign X k g ^ e) x ⊗ₜ[ℂ] z) := by
  refine LinearMap.congr_fun (f := rMatrixBraiding (lineModule r k).obj X.obj ∘ₗ
      TensorProduct.mk ℂ (lineModule r k).obj X.obj z ∘ₗ (lineSign X k g ^ (e + 1)))
    (g := qPow r (g * (k * r) / 2) •
      ((TensorProduct.mk ℂ X.obj (lineModule r k).obj).flip z ∘ₗ (lineSign X k g ^ e)))
    (linearMap_ext_of_iSup X.property.1 fun μ y hy => ?_) x
  by_cases hy0 : y = 0
  · simp [hy0]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, lineSign_pow_apply k g hy, map_smul,
    rMatrixBraiding_lineModule_left hy, smul_smul]
  congr 1
  have h := qPow_lineSign_sq k g hX hy hy0
  rw [show μ * ((k : ℂ) * r) / 2 = g * (k * r) / 2 + (μ - g) * (k * r) / 2 by ring, qPow_add,
    pow_succ]
  linear_combination
    (qPow r (g * ((k : ℂ) * r) / 2) * qPow r ((μ - g) * ((k : ℂ) * r) / 2) ^ e) * h

/-- The line under a module adds a sign operator. -/
theorem rMatrixBraiding_lineModule_lineSign_right (e : ℕ) (x : X.obj)
    (z : (lineModule r k).obj) :
    rMatrixBraiding X.obj (lineModule r k).obj ((lineSign X k g ^ e) x ⊗ₜ[ℂ] z) =
      qPow r (g * (k * r) / 2) • (z ⊗ₜ[ℂ] (lineSign X k g ^ (e + 1)) x) := by
  refine LinearMap.congr_fun (f := rMatrixBraiding X.obj (lineModule r k).obj ∘ₗ
      (TensorProduct.mk ℂ X.obj (lineModule r k).obj).flip z ∘ₗ (lineSign X k g ^ e))
    (g := qPow r (g * (k * r) / 2) •
      (TensorProduct.mk ℂ (lineModule r k).obj X.obj z ∘ₗ (lineSign X k g ^ (e + 1))))
    (linearMap_ext_of_iSup X.property.1 fun μ y hy => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, lineSign_pow_apply k g hy, map_smul,
    rMatrixBraiding_lineModule_right hy, smul_smul]
  congr 1
  rw [show μ * ((k : ℂ) * r) / 2 = g * (k * r) / 2 + (μ - g) * (k * r) / 2 by ring, qPow_add,
    pow_succ]
  ring

end Canon.UnrolledWeightModule
