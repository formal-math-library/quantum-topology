import Canon.RepresentationTheory.Categorification.KLR.KlrParabolic.Defs


noncomputable section

open QuiverHecke TensorProduct

namespace SimpleGraph

section SumHom

variable {k : Type*} [CommRing k] {A B T : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

theorem sumHom_mul (F : T → A →ₐ[k] B) (S : Finset T) (e : A) (he : e * e = e)
    (hc : ∀ x, Commute e x) (horth : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → F t e * F t' e = 0) (x y : A) :
    sumHom F S e (x * y) = sumHom F S e x * sumHom F S e y := by
  rw [sumHom_apply, sumHom_apply, sumHom_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  refine Eq.trans ?_ (Finset.sum_eq_single_of_mem t ht fun t' ht' hne => ?_).symm
  · rw [← map_mul, mul_assoc x e, ← mul_assoc e y e, (hc y).eq, mul_assoc y e e, he, mul_assoc]
  · have e1 : F t (x * e) = F t (x * e) * F t e := by rw [← map_mul, mul_assoc, he]
    have e2 : F t' (y * e) = F t' e * F t' (y * e) := by
      rw [← map_mul, ← mul_assoc, (hc y).eq, mul_assoc, he]
    rw [e1, e2, mul_assoc, ← mul_assoc (F t e), horth t ht t' ht' hne.symm, zero_mul, mul_zero]

end SumHom

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k] {ν ν' μ : I →₀ ℕ}

end SimpleGraph

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]

namespace KlrParabolicInclusion


variable {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ}

theorem toHom_tmul_one_eq (ι ι' : G.KlrParabolicInclusion k ν ν' μ h)
    (x : G.KlrHull k ν.degree) : ι.toHom (x ⊗ₜ 1) = ι'.toHom (x ⊗ₜ 1) := by
  induction x using Hull.induction_gen with
  | h_alg c =>
    rw [Algebra.algebraMap_eq_smul_one, ← smul_tmul', ι.map_smul, ι'.map_smul,
      ← Algebra.TensorProduct.one_def, ι.toHom_one, ι'.toHom_one]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [ι.toHom_gen_tmul_one, ι'.toHom_gen_tmul_one]
  | h_gen g => rw [ι.toHom_gen_tmul_one, ι'.toHom_gen_tmul_one]
  | h_add a b ha hb => rw [add_tmul, map_add, map_add, ha, hb]
  | h_mul a b ha hb =>
    have e : (a * b) ⊗ₜ[k] (1 : G.KlrHull k ν'.degree) = (a ⊗ₜ 1) * (b ⊗ₜ 1) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [e, map_mul, map_mul, ha, hb]

theorem toHom_one_tmul_eq (ι ι' : G.KlrParabolicInclusion k ν ν' μ h)
    (y : G.KlrHull k ν'.degree) : ι.toHom (1 ⊗ₜ y) = ι'.toHom (1 ⊗ₜ y) := by
  induction y using Hull.induction_gen with
  | h_alg c =>
    rw [Algebra.algebraMap_eq_smul_one, tmul_smul, ι.map_smul, ι'.map_smul,
      ← Algebra.TensorProduct.one_def, ι.toHom_one, ι'.toHom_one]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [ι.toHom_gen_tmul_one, ι'.toHom_gen_tmul_one]
  | h_gen g => rw [ι.toHom_one_tmul_gen, ι'.toHom_one_tmul_gen]
  | h_add a b ha hb => rw [tmul_add, map_add, map_add, ha, hb]
  | h_mul a b ha hb =>
    have e : (1 : G.KlrHull k ν.degree) ⊗ₜ[k] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [e, map_mul, map_mul, ha, hb]

theorem toHom_eq (ι ι' : G.KlrParabolicInclusion k ν ν' μ h) : ι.toHom = ι'.toHom := by
  ext z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x y =>
    have e : x ⊗ₜ[k] y = (x ⊗ₜ 1) * (1 ⊗ₜ y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e, map_mul, map_mul, toHom_tmul_one_eq ι ι', toHom_one_tmul_eq ι ι']
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end KlrParabolicInclusion

variable (G k) in
theorem parabolicInclusion_subsingleton (ν ν' μ : I →₀ ℕ) (h : ν + ν' = μ) :
    Subsingleton (G.KlrParabolicInclusion k ν ν' μ h) := by
  refine ⟨fun ι ι' => ?_⟩
  have e := KlrParabolicInclusion.toHom_eq ι ι'
  cases ι
  cases ι'
  cases e
  rfl

end SimpleGraph
