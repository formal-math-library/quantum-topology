import Canon.NumberTheory.LocalField.TameInertia
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc

namespace RT.Witnesses.NumberTheory.LocalField.TameInertia

open PowerSeries

noncomputable section

variable (k : Type*) [Field k]

local notation "O" => PowerSeries k

/-- The ideal `(t)` of `O = k[[t]]`. -/
abbrev tIdeal : Ideal O := Ideal.span {(X : O)}

/-- The map `Ω_{O/k} → O`, `f dg ↦ f g'`, induced by the formal derivative. -/
def diffToSeries : KaehlerDifferential k O →ₗ[O] O :=
  (derivative k).liftKaehlerDifferential

/-- The map `O → Ω_{O/k}`, `a ↦ a dt`. -/
def seriesToDiff : O →ₗ[O] KaehlerDifferential k O :=
  LinearMap.toSpanSingleton O _ (KaehlerDifferential.D k O X)

theorem diffToSeries_seriesToDiff (a : O) : diffToSeries k (seriesToDiff k a) = a := by
  simp [diffToSeries, seriesToDiff, LinearMap.toSpanSingleton_apply]

/-- The derivation `f ↦ f' dt - df`; it vanishes on `X`. -/
def defect : Derivation k O (KaehlerDifferential k O) :=
  (seriesToDiff k).compDer (derivative k) - KaehlerDifferential.D k O

theorem defect_apply (f : O) :
    defect k f = seriesToDiff k (diffToSeries k (KaehlerDifferential.D k O f)) -
      KaehlerDifferential.D k O f := by
  simp [defect, diffToSeries]

theorem defect_X : defect k X = 0 := by
  simp [defect, seriesToDiff, LinearMap.toSpanSingleton_apply]

theorem defect_X_pow (n : ℕ) : defect k ((X : O) ^ n) = 0 := by
  rw [Derivation.leibniz_pow, defect_X, smul_zero, smul_zero]

theorem defect_coe (p : Polynomial k) : defect k (p : O) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, Derivation.leibniz, defect_X_pow, smul_zero,
      zero_add, ← algebraMap_eq, Derivation.map_algebraMap, smul_zero]

theorem defect_mem (f : O) (n : ℕ) :
    defect k f ∈ (tIdeal k ^ n • ⊤ : Submodule O (KaehlerDifferential k O)) := by
  obtain ⟨g, hg⟩ : (X : O) ^ n ∣ f - (trunc n f : O) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hm, sub_self]
  have hf : f = (trunc n f : O) + X ^ n * g := by rw [← hg, add_sub_cancel]
  rw [hf, map_add, defect_coe, zero_add, Derivation.leibniz, defect_X_pow, smul_zero, add_zero]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

theorem seriesToDiff_diffToSeries_sub_mem (ω : KaehlerDifferential k O) (n : ℕ) :
    seriesToDiff k (diffToSeries k ω) - ω ∈
      (tIdeal k ^ n • ⊤ : Submodule O (KaehlerDifferential k O)) := by
  have hω : ω ∈ Submodule.span O (Set.range (KaehlerDifferential.D k O)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    rw [← defect_apply]; exact defect_mem k f n
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, add_sub_add_comm]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [map_smul, map_smul, ← smul_sub]; exact Submodule.smul_mem _ a hx

/-- `ω_O → Ô`, induced by `φ`. -/
def complDiffToCompl : AdicCompletion (tIdeal k) (KaehlerDifferential k O) →ₗ[O]
    AdicCompletion (tIdeal k) O :=
  (AdicCompletion.map (tIdeal k) (diffToSeries k)).restrictScalars O

/-- `Ô → ω_O`, induced by `ψ`. -/
def complToComplDiff : AdicCompletion (tIdeal k) O →ₗ[O]
    AdicCompletion (tIdeal k) (KaehlerDifferential k O) :=
  (AdicCompletion.map (tIdeal k) (seriesToDiff k)).restrictScalars O

/-- `ω_O ≅ Ô`. -/
def complDiffEquivCompl : AdicCompletion (tIdeal k) (KaehlerDifferential k O) ≃ₗ[O]
    AdicCompletion (tIdeal k) O :=
  LinearEquiv.ofLinearMap (complDiffToCompl k) (complToComplDiff k)
    (LinearMap.ext fun x => AdicCompletion.ext fun n => by
      change (AdicCompletion.map _ (diffToSeries k)
        (AdicCompletion.map _ (seriesToDiff k) x)).val n = x.val n
      rw [AdicCompletion.map_comp_apply, AdicCompletion.map_val_apply]
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
      rw [← ha, LinearMap.reduceModIdeal_apply, LinearMap.comp_apply,
        diffToSeries_seriesToDiff])
    (LinearMap.ext fun x => AdicCompletion.ext fun n => by
      change (AdicCompletion.map _ (seriesToDiff k)
        (AdicCompletion.map _ (diffToSeries k) x)).val n = x.val n
      rw [AdicCompletion.map_comp_apply, AdicCompletion.map_val_apply]
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
      rw [← ha, LinearMap.reduceModIdeal_apply, LinearMap.comp_apply,
        Submodule.Quotient.eq]
      exact seriesToDiff_diffToSeries_sub_mem k a n)

/-- `ω_O ≅ O`: the completed differentials of `k[[t]]` are free of rank one on `dt`. -/
def complDiffEquiv : AdicCompletion (tIdeal k) (KaehlerDifferential k O) ≃ₗ[O] O :=
  (complDiffEquivCompl k).trans (AdicCompletion.ofLinearEquiv (tIdeal k) O).symm

/-- The square root `ω_O^{1/2} = O` of `ω_O` for `O = k[[t]]`, via `O ⊗_O O ≅ O ≅ ω_O`. -/
def completedDifferentialsSqrt : CompletedDifferentialsSqrt k O where
  free := inferInstance
  finrank_eq_one := Module.finrank_self O
  iso := (TensorProduct.lid O O).trans (complDiffEquiv k).symm

/-- The square root `ω_O^{1/2} = O` at `O = ℚ[[t]]`. -/
def completedDifferentialsSqrtRat : CompletedDifferentialsSqrt ℚ (PowerSeries ℚ) :=
  completedDifferentialsSqrt ℚ

end

end RT.Witnesses.NumberTheory.LocalField.TameInertia
