import Canon.RepresentationTheory.Categorification.Stendhal.ParabolicO
import Mathlib.LinearAlgebra.Multilinear.Basis

noncomputable section

universe u

open CategoryTheory TensorProduct
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QT.Witnesses.RepresentationTheory.Categorification.Stendhal.ParabolicO

open UniversalEnvelopingAlgebra

variable (K : Type u) [Field K]

section Casimir

variable {K} {N : ℕ} {E : Type*} [AddCommGroup E] [Module K E]

/-- `e_ij y = Σ_l y_jl e_il`. -/
theorem single_mul_eq_sum (i j : Fin N) (y : Matrix (Fin N) (Fin N) K) :
    Matrix.single i j 1 * y = ∑ l : Fin N, y j l • Matrix.single i l 1 := by
  ext a b
  by_cases h : i = a <;> simp [h, Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply]

/-- `y e_ji = Σ_k y_kj e_ki`. -/
theorem mul_single_eq_sum (i j : Fin N) (y : Matrix (Fin N) (Fin N) K) :
    y * Matrix.single j i 1 = ∑ k : Fin N, y k j • Matrix.single k i 1 := by
  ext a b
  by_cases h : i = b <;> simp [h, Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply]

/-- `Σ_{i,j} e_ij y ⊗ e_ji = Σ_{i,j} e_ij ⊗ y e_ji` for any bilinear map. -/
theorem casimir_mul_left (B : Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K →ₗ[K] E)
    (y : Matrix (Fin N) (Fin N) K) :
    ∑ i : Fin N, ∑ j : Fin N, B (Matrix.single i j 1 * y) (Matrix.single j i 1) =
      ∑ i : Fin N, ∑ j : Fin N, B (Matrix.single i j 1) (y * Matrix.single j i 1) := by
  simp only [single_mul_eq_sum, mul_single_eq_sum, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- `e_ji y = Σ_l y_il e_jl`. -/
theorem mul_single_eq_sum' (i j : Fin N) (y : Matrix (Fin N) (Fin N) K) :
    y * Matrix.single i j 1 = ∑ k : Fin N, y k i • Matrix.single k j 1 :=
  mul_single_eq_sum j i y

/-- `Σ_{i,j} y e_ij ⊗ e_ji = Σ_{i,j} e_ij ⊗ e_ji y` for any bilinear map. -/
theorem casimir_mul_right (B : Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K →ₗ[K] E)
    (y : Matrix (Fin N) (Fin N) K) :
    ∑ i : Fin N, ∑ j : Fin N, B (y * Matrix.single i j 1) (Matrix.single j i 1) =
      ∑ i : Fin N, ∑ j : Fin N, B (Matrix.single i j 1) (Matrix.single j i 1 * y) := by
  simp only [single_mul_eq_sum, mul_single_eq_sum', map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))

/-- `Σ_{i,j} (⁅e_ij, x⁆ ⊗ e_ji + e_ij ⊗ ⁅e_ji, x⁆) = 0` for any bilinear map. -/
theorem casimir_sum_zero (B : Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K →ₗ[K] E)
    (x : Matrix (Fin N) (Fin N) K) :
    ∑ i : Fin N, ∑ j : Fin N, (B (Matrix.single i j 1 * x - x * Matrix.single i j 1)
      (Matrix.single j i 1) + B (Matrix.single i j 1)
        (Matrix.single j i 1 * x - x * Matrix.single j i 1)) = 0 := by
  simp only [map_sub, LinearMap.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    casimir_mul_left, casimir_mul_right]
  abel

local notation "𝔢[" i "," j "]" => Matrix.single i j (1 : _)

/-- Reordering a fourfold sum. -/
theorem sum4_comm {R : Type*} [AddCommMonoid R] (f : Fin N → Fin N → Fin N → Fin N → R) :
    ∑ k, ∑ l, ∑ i, ∑ j, f k l i j = ∑ i, ∑ j, ∑ k, ∑ l, f k l i j := by
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))

/-- Termwise equality of fourfold sums. -/
theorem sum4_congr {R : Type*} [AddCommMonoid R] {f g : Fin N → Fin N → Fin N → Fin N → R}
    (h : ∀ i j k l, f i j k l = g i j k l) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, g i j k l := by
  simp only [h]

/-- `⁅Σ A(e_ij) Z₀(e_ji), Σ A(e_ij) Z₁(e_ji) + Σ Z₀(e_kl) Z₁(e_lk)⁆ = 0`. -/
theorem casimir_flip_commute {R : Type*} [Ring R] [Algebra K R]
    (A Z₀ Z₁ : Matrix (Fin N) (Fin N) K →ₗ[K] R)
    (hA₀ : ∀ y z, Commute (A y) (Z₀ z)) (hA₁ : ∀ y z, Commute (A y) (Z₁ z))
    (hZ : ∀ z w, Commute (Z₀ z) (Z₁ w)) (hA : ∀ y x, A y * A x - A x * A y = A (y * x - x * y))
    (hZ₀ : ∀ z w, Z₀ (z * w) = Z₀ z * Z₀ w) :
    Commute (∑ i, ∑ j, A (𝔢[i,j]) * Z₀ (𝔢[j,i]))
      (∑ i, ∑ j, A (𝔢[i,j]) * Z₁ (𝔢[j,i]) + ∑ k, ∑ l, Z₀ (𝔢[k,l]) * Z₁ (𝔢[l,k])) := by
  refine sub_eq_zero.mp ?_
  have h1 : (∑ i, ∑ j, A (𝔢[i,j]) * Z₀ (𝔢[j,i])) * ∑ k, ∑ l, A (𝔢[k,l]) * Z₁ (𝔢[l,k]) =
      ∑ i, ∑ j, ∑ k, ∑ l, A (𝔢[i,j]) * A (𝔢[k,l]) * (Z₀ (𝔢[j,i]) * Z₁ (𝔢[l,k])) := by
    refine Eq.trans ?_ (sum4_comm fun k l i j =>
      A (𝔢[i,j]) * A (𝔢[k,l]) * (Z₀ (𝔢[j,i]) * Z₁ (𝔢[l,k])))
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum4_congr fun k l i j => ?_
    rw [mul_assoc, (hA₀ (𝔢[k,l]) (𝔢[j,i])).symm.left_comm, ← mul_assoc]
  have h2 : (∑ k, ∑ l, A (𝔢[k,l]) * Z₁ (𝔢[l,k])) * ∑ i, ∑ j, A (𝔢[i,j]) * Z₀ (𝔢[j,i]) =
      ∑ i, ∑ j, ∑ k, ∑ l, A (𝔢[k,l]) * A (𝔢[i,j]) * (Z₀ (𝔢[j,i]) * Z₁ (𝔢[l,k])) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum4_congr fun i j k l => ?_
    rw [mul_assoc, (hA₁ (𝔢[i,j]) (𝔢[l,k])).symm.left_comm, (hZ (𝔢[j,i]) (𝔢[l,k])).symm.eq,
      ← mul_assoc]
  have h3 : (∑ i, ∑ j, A (𝔢[i,j]) * Z₀ (𝔢[j,i])) * ∑ k, ∑ l, Z₀ (𝔢[k,l]) * Z₁ (𝔢[l,k]) =
      ∑ i, ∑ j, ∑ k, ∑ l, A (𝔢[i,j]) * Z₀ (𝔢[j,i] * 𝔢[k,l]) * Z₁ (𝔢[l,k]) := by
    refine Eq.trans ?_ (sum4_comm fun k l i j =>
      A (𝔢[i,j]) * Z₀ (𝔢[j,i] * 𝔢[k,l]) * Z₁ (𝔢[l,k]))
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum4_congr fun k l i j => ?_
    simp only [hZ₀, mul_assoc]
  have h4 : (∑ k, ∑ l, Z₀ (𝔢[k,l]) * Z₁ (𝔢[l,k])) * ∑ i, ∑ j, A (𝔢[i,j]) * Z₀ (𝔢[j,i]) =
      ∑ i, ∑ j, ∑ k, ∑ l, A (𝔢[i,j]) * Z₀ (𝔢[k,l] * 𝔢[j,i]) * Z₁ (𝔢[l,k]) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum4_congr fun i j k l => ?_
    rw [mul_assoc, (hA₁ (𝔢[i,j]) (𝔢[l,k])).symm.left_comm, (hA₀ (𝔢[i,j]) (𝔢[k,l])).symm.left_comm,
      (hZ (𝔢[j,i]) (𝔢[l,k])).symm.eq]
    simp only [hZ₀, mul_assoc]
  let B : Fin N → Fin N → Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K →ₗ[K] R :=
    fun k l => ((LinearMap.mul K R).compl₁₂ A Z₀).compr₂ (LinearMap.mulRight K (Z₁ (𝔢[l,k])))
  have hB : ∀ k l u v, B k l u v = A u * Z₀ v * Z₁ (𝔢[l,k]) := fun _ _ _ _ => rfl
  rw [mul_add, add_mul, h1, h3, h2, h4]
  have h5 := Finset.sum_eq_zero (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    Finset.sum_eq_zero (s := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
      casimir_sum_zero (B k l) (𝔢[k,l])
  rw [sum4_comm] at h5
  rw [← h5]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum4_congr fun i j k l => ?_
  rw [hB, hB, ← hA, map_sub]
  noncomm_ring

end Casimir

section RingLemmas

variable {R : Type*} [Ring R]

theorem commute_sum_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (b c : ι → κ → R) (A : R)
    (h : ∀ i j, b i j * A - A * b i j = c i j) (hc : ∑ i ∈ s, ∑ j ∈ t, c i j = 0) :
    Commute (∑ i ∈ s, ∑ j ∈ t, b i j) A := by
  refine sub_eq_zero.mp ?_
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, h, hc]

theorem mul_sum_sub_sum_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → R) (c : R) (a : ι)
    (h : ∀ t, t ≠ a → c * f t = f t * c) :
    c * ∑ t, f t - (∑ t, f t) * c = c * f a - f a * c := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single a (fun t _ ht => by rw [h t ht, sub_self]) (by simp)]

end RingLemmas

section Operators

variable {N d : ℕ} (P : ModuleCat.{u} (UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)))

/-- `x ↦ x_t` as a `K`-linear map `gl_N → End(V^{⊗d})`. -/
def factorLin (t : Fin d) :
    Matrix (Fin N) (Fin N) K →ₗ[K] Module.End K (PiTensorProduct K fun _ : Fin d => Fin N → K) :=
  ((PiTensorProduct.mapMultilinear K (fun _ : Fin d => Fin N → K)
    (fun _ : Fin d => Fin N → K)).toLinearMap (fun _ => LinearMap.id) t).comp
    (Matrix.toLin' (R := K) (n := Fin N)).toLinearMap

theorem factorLin_apply (t : Fin d) (x : Matrix (Fin N) (Fin N) K) :
    factorLin K t x = glFactorMap K N d t x := by
  change PiTensorProduct.map _ = PiTensorProduct.map _
  congr 1
  funext s
  simp [Function.update_apply]

theorem glFactorMap_mul (t : Fin d) (x y : Matrix (Fin N) (Fin N) K) :
    glFactorMap K N d t (x * y) = glFactorMap K N d t x * glFactorMap K N d t y := by
  unfold glFactorMap
  rw [← PiTensorProduct.map_mul]
  congr 1
  funext s
  split_ifs
  · exact Matrix.toLin'_mul x y
  · rfl

theorem glFactorMap_commute {t a : Fin d} (h : t ≠ a) (x y : Matrix (Fin N) (Fin N) K) :
    glFactorMap K N d t x * glFactorMap K N d a y =
      glFactorMap K N d a y * glFactorMap K N d t x := by
  unfold glFactorMap
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext s
  by_cases hs : s = t
  · subst hs; simp [h]; rfl
  · by_cases hs' : s = a
    · subst hs'; simp [hs]; rfl
    · simp [hs, hs']

/-- `x ↦ x ⊗ 1` as a `K`-linear map `gl_N → End(P)`. -/
def actLin : Matrix (Fin N) (Fin N) K →ₗ[K] Module.End K P :=
  (Algebra.lsmul K K P).toLinearMap.comp (ι K).toLinearMap

theorem actLin_lie (x y : Matrix (Fin N) (Fin N) K) :
    actLin K P (x * y - y * x) = actLin K P x * actLin K P y - actLin K P y * actLin K P x := by
  have h := (ι K (L := Matrix (Fin N) (Fin N) K)).map_lie x y
  simp only [Ring.lie_def] at h
  simp [actLin, h]

/-- `(y, z) ↦ y ⊗ z_a` on `P ⊗ V^{⊗d}`. -/
def casimirBilin (a : Fin d) : Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K →ₗ[K]
    Module.End K (glTensorSpace K N d P) :=
  (TensorProduct.mapBilinear (RingHom.id K) P (PiTensorProduct K fun _ : Fin d => Fin N → K) P
    (PiTensorProduct K fun _ : Fin d => Fin N → K)).compl₁₂ (actLin K P) (factorLin K a)

theorem casimirBilin_apply (a : Fin d) (y z : Matrix (Fin N) (Fin N) K) :
    casimirBilin K P a y z =
      TensorProduct.map (Algebra.lsmul K K P (ι K y)) (glFactorMap K N d a z) := by
  simp only [casimirBilin, LinearMap.compl₁₂_apply, TensorProduct.mapBilinear_apply,
    factorLin_apply]
  rfl

theorem map_comm_rTensor {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
    [Module K M₂] (f h : Module.End K M₁) (g : Module.End K M₂) :
    (TensorProduct.map f g : Module.End K (M₁ ⊗[K] M₂)) * TensorProduct.map h LinearMap.id -
      TensorProduct.map h LinearMap.id * TensorProduct.map f g =
      TensorProduct.map (f * h - h * f) g := by
  refine TensorProduct.ext' fun m v => ?_
  simp [TensorProduct.sub_tmul]

theorem map_comm_lTensor {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
    [Module K M₂] (f : Module.End K M₁) (g k : Module.End K M₂) :
    (TensorProduct.map f g : Module.End K (M₁ ⊗[K] M₂)) * LinearMap.lTensor M₁ k -
      LinearMap.lTensor M₁ k * TensorProduct.map f g = TensorProduct.map f (g * k - k * g) := by
  refine TensorProduct.ext' fun m v => ?_
  simp [TensorProduct.tmul_sub]

theorem factor_lie_sum (a : Fin d) (z x : Matrix (Fin N) (Fin N) K) :
    glFactorMap K N d a z * (∑ t : Fin d, glFactorMap K N d t x) -
      (∑ t : Fin d, glFactorMap K N d t x) * glFactorMap K N d a z =
      glFactorMap K N d a (z * x - x * z) := by
  refine (mul_sum_sub_sum_mul (fun t => glFactorMap K N d t x) _ a
    fun t ht => (glFactorMap_commute K ht x z).symm).trans ?_
  rw [← glFactorMap_mul, ← glFactorMap_mul, ← factorLin_apply, ← factorLin_apply,
    ← factorLin_apply, map_sub]

/-- `⁅y ⊗ z_a, x ⊗ 1 + Σ_t x_t⁆ = ⁅y, x⁆ ⊗ z_a + y ⊗ ⁅z, x⁆_a`. -/
theorem comm_casimirBilin (a : Fin d) (y z x : Matrix (Fin N) (Fin N) K) :
    casimirBilin K P a y z * glTensorAction K N d P x -
      glTensorAction K N d P x * casimirBilin K P a y z =
      casimirBilin K P a (y * x - x * y) z + casimirBilin K P a y (z * x - x * z) := by
  rw [glTensorAction, mul_add, add_mul, add_sub_add_comm, casimirBilin_apply, casimirBilin_apply,
    casimirBilin_apply, map_comm_rTensor, map_comm_lTensor]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact congrArg₂ TensorProduct.map (actLin_lie K P y x).symm rfl
  · exact congrArg (TensorProduct.map _) (factor_lie_sum K a z x)

/-- The Casimir tensor `Ω_{0a}` commutes with the diagonal `gl_N`-action on `P ⊗ V^{⊗d}`. -/
theorem glTensorCasimir_commute (a : Fin d) (x : Matrix (Fin N) (Fin N) K) :
    Commute (glTensorCasimir K N d P a) (glTensorAction K N d P x) := by
  have hΩ : glTensorCasimir K N d P a = ∑ i : Fin N, ∑ j : Fin N,
      casimirBilin K P a (Matrix.single i j 1) (Matrix.single j i 1) := by
    simp only [casimirBilin_apply]; rfl
  rw [hΩ]
  exact commute_sum_sum _ _ _ _ _ (fun i j => comm_casimirBilin K P a _ _ x)
    (casimir_sum_zero (casimirBilin K P a) x)

end Operators

section Flip

variable {N : ℕ}

/-- The flip of `V ⊗ V`. -/
def flipV : Module.End K (PiTensorProduct K fun _ : Fin 2 => Fin N → K) :=
  (PiTensorProduct.reindex K (fun _ : Fin 2 => Fin N → K) (Equiv.swap 0 1)).toLinearMap

theorem flipV_mul_self : flipV K (N := N) * flipV K = 1 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp [flipV, PiTensorProduct.reindex_tprod]

theorem flipV_factor (z : Matrix (Fin N) (Fin N) K) :
    flipV K * glFactorMap K N 2 0 z = glFactorMap K N 2 1 z * flipV K := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp [flipV, glFactorMap, PiTensorProduct.reindex_tprod]
  congr 1; funext i; fin_cases i <;> simp

/-- `e_kl e_m = δ_lm e_k`. -/
theorem toLin'_single (k l m : Fin N) :
    Matrix.toLin' (Matrix.single k l (1 : K)) (Pi.single m 1) =
      (if l = m then (1 : K) else 0) • Pi.single k 1 := by
  ext r
  by_cases h : l = m <;> simp [h, Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply,
    eq_comm]

theorem factor_factor_tprod (k l : Fin N) (v : Fin 2 → Fin N) :
    (glFactorMap K N 2 0 (Matrix.single k l 1) * glFactorMap K N 2 1 (Matrix.single l k 1))
      (PiTensorProduct.tprod K fun i => Pi.single (v i) (1 : K)) =
      (if l = v 0 then (if k = v 1 then (1 : K) else 0) else 0) •
        PiTensorProduct.tprod K ![Pi.single k (1 : K), Pi.single l 1] := by
  have hf : (fun i : Fin 2 => (if i = 0 then Matrix.toLin' (Matrix.single k l (1 : K))
      else LinearMap.id) ((if i = 1 then Matrix.toLin' (Matrix.single l k (1 : K))
      else LinearMap.id) (Pi.single (v i) 1))) = fun i =>
      (![if l = v 0 then (1 : K) else 0, if k = v 1 then (1 : K) else 0] i) •
        (![Pi.single k (1 : K), Pi.single l 1] i) := by
    funext i; fin_cases i
    · simpa using toLin'_single K k l (v 0)
    · simpa using toLin'_single K l k (v 1)
  simp only [glFactorMap, Module.End.mul_apply, PiTensorProduct.map_tprod]
  rw [hf, MultilinearMap.map_smul_univ, Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite,
    mul_one, mul_zero, ite_smul, one_smul, zero_smul]
  split_ifs <;> rfl

/-- The flip is `Σ_{k,l} e_kl ⊗ e_lk`. -/
theorem flipV_eq_sum : flipV K (N := N) = ∑ k : Fin N, ∑ l : Fin N,
    glFactorMap K N 2 0 (Matrix.single k l 1) * glFactorMap K N 2 1 (Matrix.single l k 1) := by
  refine PiTensorProduct.ext (Module.Basis.ext_multilinear (fun _ => Pi.basisFun K (Fin N))
    fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Pi.basisFun_apply, LinearMap.sum_apply,
    factor_factor_tprod, ite_smul, zero_smul, one_smul]
  simp [flipV, PiTensorProduct.reindex_tprod]
  congr 1; funext i; fin_cases i <;> rfl

theorem flipV_factor' (z : Matrix (Fin N) (Fin N) K) :
    flipV K * glFactorMap K N 2 1 z = glFactorMap K N 2 0 z * flipV K := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp [flipV, glFactorMap, PiTensorProduct.reindex_tprod]
  congr 1; funext i; fin_cases i <;> simp

end Flip

section Action

variable {N : ℕ} (P : ModuleCat.{u} (UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)))

/-- The generators of `H_1`: `X_1 ↦ Ω_{01}` (there are no `T`'s). -/
def casimirGen : DegenerateAffineHecke.Gen 1 → Module.End K (glTensorSpace K N 1 P)
  | .x a => glTensorCasimir K N 1 P a
  | .t _ => 0

/-- `H_1 = K[X_1] → End(P ⊗ V)`, `X_1 ↦ Ω_{01}`. -/
def heckeOneAlgHom : DegenerateAffineHecke K 1 →ₐ[K] Module.End K (glTensorSpace K N 1 P) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (casimirGen K P), fun _ _ h => by
    cases h with
    | sq i => exact i.elim0
    | far i => exact i.elim0
    | braid i => exact i.elim0
    | comm a b => obtain rfl := Subsingleton.elim a b; rfl
    | mixed i => exact i.elim0⟩

/-- The action of `H_1` on `P ⊗ V` by `gl_N`-maps, `X_1 ↦ Ω_{01}`, for any `U(gl_N)`-module `P`. -/
def heckeOneAction : DegenerateAffineHeckeAction K N 1 P where
  toAlgHom := heckeOneAlgHom K P
  map_T i := i.elim0
  map_X a _ := by
    rw [DegenerateAffineHecke.X, heckeOneAlgHom, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
    rfl
  commute h x := by
    obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective K _ h
    rw [heckeOneAlgHom, RingQuot.liftAlgHom_mkAlgHom_apply]
    induction f using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
    | grade1 g =>
      rw [FreeAlgebra.lift_ι_apply]
      cases g with
      | x a => exact glTensorCasimir_commute K P a x
      | t i => exact i.elim0
    | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
    | add a b ha hb => rw [map_add]; exact ha.add_left hb

end Action

section ActionTwo

variable {N : ℕ} (P : ModuleCat.{u} (UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)))

/-- `y ↦ y ⊗ 1` on `P ⊗ V ⊗ V`. -/
def aOp : Matrix (Fin N) (Fin N) K →ₗ[K] Module.End K (glTensorSpace K N 2 P) :=
  LinearMap.rTensorHom (PiTensorProduct K fun _ : Fin 2 => Fin N → K) ∘ₗ actLin K P

/-- `z ↦ z_a` on `P ⊗ V ⊗ V`. -/
def zOp (a : Fin 2) : Matrix (Fin N) (Fin N) K →ₗ[K] Module.End K (glTensorSpace K N 2 P) :=
  LinearMap.lTensorHom P ∘ₗ factorLin K a

/-- The flip of the two copies of `V` on `P ⊗ V ⊗ V`. -/
def sOp : Module.End K (glTensorSpace K N 2 P) := LinearMap.lTensor P (flipV K)

theorem aOp_apply (y : Matrix (Fin N) (Fin N) K) :
    aOp K P y = TensorProduct.map (Algebra.lsmul K K P (ι K y)) LinearMap.id := rfl

theorem zOp_apply (a : Fin 2) (z : Matrix (Fin N) (Fin N) K) :
    zOp K P a z = LinearMap.lTensor P (glFactorMap K N 2 a z) := by
  simp [zOp, factorLin_apply]

theorem aOp_commute_lTensor (y : Matrix (Fin N) (Fin N) K)
    (g : Module.End K (PiTensorProduct K fun _ : Fin 2 => Fin N → K)) :
    Commute (aOp K P y) (LinearMap.lTensor P g) :=
  TensorProduct.ext' fun _ _ => by simp [aOp_apply]

theorem aOp_commute_sOp (y : Matrix (Fin N) (Fin N) K) : Commute (aOp K P y) (sOp K P) :=
  aOp_commute_lTensor K P y (flipV K)

theorem aOp_lie (y x : Matrix (Fin N) (Fin N) K) :
    aOp K P y * aOp K P x - aOp K P x * aOp K P y = aOp K P (y * x - x * y) := by
  rw [show aOp K P (y * x - x * y) = LinearMap.rTensor _ (actLin K P (y * x - x * y)) from rfl,
    actLin_lie, LinearMap.rTensor_sub, LinearMap.rTensor_mul, LinearMap.rTensor_mul]
  rfl

theorem zOp_mul (z w : Matrix (Fin N) (Fin N) K) :
    zOp K P 0 (z * w) = zOp K P 0 z * zOp K P 0 w := by
  rw [zOp_apply, zOp_apply, zOp_apply, glFactorMap_mul, LinearMap.lTensor_mul]

theorem zOp_commute (z w : Matrix (Fin N) (Fin N) K) : Commute (zOp K P 0 z) (zOp K P 1 w) := by
  change _ * _ = _ * _
  rw [zOp_apply, zOp_apply, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul,
    glFactorMap_commute K (by decide : (0 : Fin 2) ≠ 1)]

theorem casimir_eq_sum (a : Fin 2) : glTensorCasimir K N 2 P a =
    ∑ i : Fin N, ∑ j : Fin N, aOp K P (Matrix.single i j 1) * zOp K P a (Matrix.single j i 1) :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    TensorProduct.ext' fun _ _ => by simp [aOp_apply, zOp_apply]

theorem sOp_eq_sum : sOp K P =
    ∑ k : Fin N, ∑ l : Fin N,
      zOp K P 0 (Matrix.single k l 1) * zOp K P 1 (Matrix.single l k 1) := by
  refine TensorProduct.ext' fun p v => ?_
  rw [sOp, flipV_eq_sum]
  simp [zOp_apply, TensorProduct.tmul_sum]

theorem sOp_mul_self : sOp K P * sOp K P = 1 := by
  rw [sOp, ← LinearMap.lTensor_mul, flipV_mul_self]
  exact LinearMap.lTensor_id _ _

theorem sOp_zOp_zero (z : Matrix (Fin N) (Fin N) K) :
    sOp K P * zOp K P 0 z = zOp K P 1 z * sOp K P := by
  rw [sOp, zOp_apply, zOp_apply, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, flipV_factor]

theorem sOp_zOp_one (z : Matrix (Fin N) (Fin N) K) :
    sOp K P * zOp K P 1 z = zOp K P 0 z * sOp K P := by
  rw [sOp, zOp_apply, zOp_apply, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, flipV_factor']

theorem glTensorAction_two (x : Matrix (Fin N) (Fin N) K) :
    glTensorAction K N 2 P x = aOp K P x + (zOp K P 0 x + zOp K P 1 x) :=
  TensorProduct.ext' fun _ _ => by
    simp [glTensorAction, aOp_apply, zOp_apply, Fin.sum_univ_two]

/-- `Ω_{01}` and `Ω_{02} + (12)` commute (the relation `X_1 X_2 = X_2 X_1`). -/
theorem casimir_commute_two :
    Commute (glTensorCasimir K N 2 P 0) (glTensorCasimir K N 2 P 1 + sOp K P) := by
  rw [casimir_eq_sum, casimir_eq_sum, sOp_eq_sum]
  exact casimir_flip_commute (aOp K P) (zOp K P 0) (zOp K P 1)
    (fun y z => by rw [zOp_apply]; exact aOp_commute_lTensor K P y _)
    (fun y z => by rw [zOp_apply]; exact aOp_commute_lTensor K P y _)
    (zOp_commute K P) (aOp_lie K P) (zOp_mul K P)

theorem sOp_casimir_zero :
    sOp K P * glTensorCasimir K N 2 P 0 = glTensorCasimir K N 2 P 1 * sOp K P := by
  rw [casimir_eq_sum, casimir_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, (aOp_commute_sOp K P _).symm.eq, mul_assoc, sOp_zOp_zero,
    ← mul_assoc]

theorem sOp_casimir_one :
    sOp K P * glTensorCasimir K N 2 P 1 = glTensorCasimir K N 2 P 0 * sOp K P := by
  rw [casimir_eq_sum, casimir_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, (aOp_commute_sOp K P _).symm.eq, mul_assoc, sOp_zOp_one,
    ← mul_assoc]

theorem sOp_commute_action (x : Matrix (Fin N) (Fin N) K) :
    Commute (sOp K P) (glTensorAction K N 2 P x) := by
  rw [glTensorAction_two]
  refine Commute.add_right (aOp_commute_lTensor K P x (flipV K)).symm ?_
  change _ * _ = _ * _
  rw [mul_add, add_mul, sOp_zOp_zero, sOp_zOp_one, add_comm]

theorem lft_zero : QuiverHecke.lft (⟨0, by decide⟩ : Fin (2 - 1)) = 0 := rfl

theorem rgt_zero : QuiverHecke.rgt (⟨0, by decide⟩ : Fin (2 - 1)) = 1 := rfl

theorem sw_zero : QuiverHecke.sw (⟨0, by decide⟩ : Fin (2 - 1)) = Equiv.swap 0 1 := rfl

/-- The generators of `H_2`: `X_1 ↦ Ω_{01}`, `X_2 ↦ Ω_{02} + (12)`, `T_1 ↦ (12)`. -/
def casimirGenTwo : DegenerateAffineHecke.Gen 2 → Module.End K (glTensorSpace K N 2 P)
  | .x a => ![glTensorCasimir K N 2 P 0, glTensorCasimir K N 2 P 1 + sOp K P] a
  | .t _ => sOp K P

/-- `H_2 → End(P ⊗ V ⊗ V)`: `X_1 ↦ Ω_{01}`, `X_2 ↦ Ω_{02} + (12)`, `T_1 ↦ (12)`. -/
def heckeTwoAlgHom : DegenerateAffineHecke K 2 →ₐ[K] Module.End K (glTensorSpace K N 2 P) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (casimirGenTwo K P), fun _ _ h => by
    cases h with
    | sq i => simp [casimirGenTwo, sOp_mul_self]
    | far i j h => exact absurd h (by have := i.2; have := j.2; omega)
    | braid i j h => exact absurd h (by have := i.2; have := j.2; omega)
    | comm a b =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      fin_cases a <;> fin_cases b
      · rfl
      · exact (casimir_commute_two K P).eq
      · exact (casimir_commute_two K P).eq.symm
      · rfl
    | mixed i a =>
      obtain rfl : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
      rw [sw_zero, lft_zero, rgt_zero]
      simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply]
      fin_cases a
      · simp [casimirGenTwo, sOp_casimir_zero, add_mul, sOp_mul_self]
      · simp [casimirGenTwo, sOp_casimir_one, mul_add, sOp_mul_self]⟩

/-- The action of `H_2` on `P ⊗ V ⊗ V` by `gl_N`-maps, for any `U(gl_N)`-module `P`. -/
def heckeTwoAction : DegenerateAffineHeckeAction K N 2 P where
  toAlgHom := heckeTwoAlgHom K P
  map_T i := by
    obtain rfl : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
    rw [DegenerateAffineHecke.T, heckeTwoAlgHom, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
    rfl
  map_X a ha := by
    obtain rfl : a = 0 := Fin.ext ha
    rw [DegenerateAffineHecke.X, heckeTwoAlgHom, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
    rfl
  commute h x := by
    obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective K _ h
    rw [heckeTwoAlgHom, RingQuot.liftAlgHom_mkAlgHom_apply]
    induction f using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
    | grade1 g =>
      rw [FreeAlgebra.lift_ι_apply]
      cases g with
      | x a =>
        fin_cases a
        · exact glTensorCasimir_commute K P 0 x
        · exact (glTensorCasimir_commute K P 1 x).add_left (sOp_commute_action K P x)
      | t i => exact sOp_commute_action K P x
    | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
    | add a b ha hb => rw [map_add]; exact ha.add_left hb

end ActionTwo

/-- Webster's action of `H_2` by `gl_2`-maps on `P ⊗ V ⊗ V`, `V = ℚ²`: `T_1` swaps the two copies
of `V`, `X_1 ↦ Ω_{01}`, `X_2 ↦ Ω_{02} + (12)`, for `P = M^p(1,1)` the ground-state parabolic Verma
module of `π = (1,1)` (`𝔭 = 𝔟`), the module of Theorem 9.5 (Webster, *Knot invariants and higher
representation theory*, §9.1, p. 88).
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
noncomputable def groundStateHeckeAction :
    DegenerateAffineHeckeAction ℚ 2 2
      (glParabolicVerma ℚ 2 [1, 1] (Pyramid.groundState [1, 1])) :=
  heckeTwoAction ℚ _

/-- In the model, `X_2` acts by `Ω_{02} + (12)`. -/
theorem groundStateHeckeAction_X_two :
    groundStateHeckeAction.toAlgHom (DegenerateAffineHecke.X ℚ 1) =
      glTensorCasimir ℚ 2 2 (glParabolicVerma ℚ 2 [1, 1] (Pyramid.groundState [1, 1])) 1 +
        sOp ℚ (glParabolicVerma ℚ 2 [1, 1] (Pyramid.groundState [1, 1])) := by
  change heckeTwoAlgHom ℚ _ (DegenerateAffineHecke.X ℚ 1) = _
  rw [DegenerateAffineHecke.X, heckeTwoAlgHom, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  rfl

/-- The `d = 1` case: `H_1 = ℚ[X_1]` on `M^p(1,1) ⊗ ℚ²`, `X_1 ↦ Ω_{01}`. -/
noncomputable def groundStateHeckeActionOne :
    DegenerateAffineHeckeAction ℚ 2 1
      (glParabolicVerma ℚ 2 [1, 1] (Pyramid.groundState [1, 1])) :=
  heckeOneAction ℚ _

end QT.Witnesses.RepresentationTheory.Categorification.Stendhal.ParabolicO
