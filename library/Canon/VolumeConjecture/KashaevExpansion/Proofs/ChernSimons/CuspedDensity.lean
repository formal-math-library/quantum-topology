/-
The cubic density of maps of the half-space to square matrices of determinant one.
-/
import Canon.Lemmas.Ptolemy.SymPowerDerivative
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.ProductFormula

/-!
# The cubic density of a matrix-valued map

For a map `M` of the coordinates `(z, t)` to matrices of determinant one the cubic density is the
coefficient of `dx dy dt` of `-1/6 tr ((M⁻¹ dM)³)`.  It does not see a constant factor on the
left, and for the image of a map to `SL(2, ℂ)` under the symmetric square it is four times the
Chern–Simons density.

## Main definitions

* `VolumeConjecture.Expansion.leftLog`: the value of `M⁻¹ dM` on a vector.
* `VolumeConjecture.Expansion.cubicDensity`: the cubic density.

## Main results

* `VolumeConjecture.Expansion.cubicDensity_symPowerExtension_three`
-/

noncomputable section

open Filter Topology Matrix
open scoped MatrixGroups Matrix.Norms.L2Operator ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic

variable {n : ℕ}

/-- The alternated trace `tr (A₀ (A₁ A₂ - A₂ A₁))` of a triple of matrices. -/
def alternatedTrace (A B C : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (A * (B * C - C * B)).trace

/-- The value of `M⁻¹ dM` on a vector, the inverse being written as the adjugate. -/
def leftLog (M : ℂ × ℝ → Matrix (Fin n) (Fin n) ℂ) (x v : ℂ × ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (M x).adjugate * fderiv ℝ M x v

/-- The coefficient of `dx dy dt` of `-1/6 tr ((M⁻¹ dM)³)`. -/
def cubicDensity (M : ℂ × ℝ → Matrix (Fin n) (Fin n) ℂ) (x : ℂ × ℝ) : ℂ :=
  -(1 / 2) * alternatedTrace (leftLog M x (1, 0)) (leftLog M x (Complex.I, 0))
    (leftLog M x (0, 1))

/-- On combinations of three matrices the alternated trace is multiplied by the determinant. -/
theorem alternatedTrace_linearCombination (A B C : Matrix (Fin n) (Fin n) ℂ)
    (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℂ) :
    alternatedTrace (a₀ • A + (b₀ • B + c₀ • C)) (a₁ • A + (b₁ • B + c₁ • C))
        (a₂ • A + (b₂ • B + c₂ • C)) =
      (a₀ * (b₁ * c₂ - b₂ * c₁) - b₀ * (a₁ * c₂ - a₂ * c₁) + c₀ * (a₁ * b₂ - a₂ * b₁)) *
        alternatedTrace A B C := by
  have c1 : (B * (C * A)).trace = (A * (B * C)).trace := by
    rw [← mul_assoc, trace_mul_comm]
  have c2 : (C * (A * B)).trace = (A * (B * C)).trace := by
    rw [trace_mul_comm, mul_assoc]
  have c3 : (B * (A * C)).trace = (A * (C * B)).trace := by
    rw [trace_mul_comm, mul_assoc]
  have c4 : (C * (B * A)).trace = (A * (C * B)).trace := by
    rw [← mul_assoc, trace_mul_comm]
  have e1 : (A * (A * B)).trace = (A * (B * A)).trace ∧ (B * (A * A)).trace = (A * (B * A)).trace :=
    ⟨by rw [trace_mul_comm A (A * B), mul_assoc], by rw [← mul_assoc, trace_mul_comm]⟩
  have e2 : (A * (A * C)).trace = (A * (C * A)).trace ∧ (C * (A * A)).trace = (A * (C * A)).trace :=
    ⟨by rw [trace_mul_comm A (A * C), mul_assoc], by rw [← mul_assoc, trace_mul_comm]⟩
  have e3 : (B * (B * A)).trace = (B * (A * B)).trace ∧ (A * (B * B)).trace = (B * (A * B)).trace :=
    ⟨by rw [trace_mul_comm B (B * A), mul_assoc], by rw [← mul_assoc, trace_mul_comm]⟩
  have e4 : (B * (B * C)).trace = (B * (C * B)).trace ∧ (C * (B * B)).trace = (B * (C * B)).trace :=
    ⟨by rw [trace_mul_comm B (B * C), mul_assoc], by rw [← mul_assoc, trace_mul_comm]⟩
  have e5 : (C * (C * A)).trace = (C * (A * C)).trace ∧ (A * (C * C)).trace = (C * (A * C)).trace :=
    ⟨by rw [trace_mul_comm C (C * A), mul_assoc], by rw [← mul_assoc, trace_mul_comm]⟩
  have e6 : (C * (C * B)).trace = (C * (B * C)).trace ∧ (B * (C * C)).trace = (C * (B * C)).trace :=
    ⟨by rw [trace_mul_comm C (C * B), mul_assoc], by rw [← mul_assoc, trace_mul_comm]⟩
  simp only [alternatedTrace, mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, trace_add,
    trace_sub, trace_smul, smul_eq_mul, c1, c2, c3, c4, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1,
    e4.2, e5.1, e5.2, e6.1, e6.2]
  ring

/-- The inverse of a matrix of determinant one is its adjugate. -/
theorem adjugate_eq_of_mul_eq_one {A B : Matrix (Fin n) (Fin n) ℂ} (hd : A.det = 1)
    (h : B * A = 1) : A.adjugate = B := by
  calc A.adjugate = B * A * A.adjugate := by rw [h, one_mul]
    _ = B := by rw [mul_assoc, mul_adjugate, hd, one_smul, mul_one]

/-- The density only sees the germ. -/
theorem cubicDensity_congr {M N : ℂ × ℝ → Matrix (Fin n) (Fin n) ℂ} {x : ℂ × ℝ}
    (h : M =ᶠ[𝓝 x] N) : cubicDensity M x = cubicDensity N x := by
  simp only [cubicDensity, leftLog, h.fderiv_eq, h.eq_of_nhds]

/-- A constant factor on the left is not seen. -/
theorem leftLog_const_mul {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.det = 1)
    {M : ℂ × ℝ → Matrix (Fin n) (Fin n) ℂ} {x : ℂ × ℝ} (hM : DifferentiableAt ℝ M x) :
    leftLog (fun y => C * M y) x = leftLog M x := by
  funext v
  rw [leftLog, leftLog, fderiv_const_mul hM, adjugate_mul_distrib]
  show (M x).adjugate * C.adjugate * (C * fderiv ℝ M x v) = _
  rw [mul_assoc, ← mul_assoc C.adjugate, adjugate_mul, hC, one_smul, one_mul]

/-- The form of a product. -/
theorem leftLog_mul {M N : ℂ × ℝ → Matrix (Fin n) (Fin n) ℂ} {x : ℂ × ℝ}
    (hd : (M x).det = 1) (hN : DifferentiableAt ℝ N x) (hM : DifferentiableAt ℝ M x) (v : ℂ × ℝ) :
    leftLog (fun y => M y * N y) x v =
      (N x).adjugate * leftLog M x v * N x + leftLog N x v := by
  rw [leftLog, leftLog, leftLog, fderiv_fun_mul' hM hN, adjugate_mul_distrib]
  show (N x).adjugate * (M x).adjugate * (M x * fderiv ℝ N x v + fderiv ℝ M x v * N x) = _
  rw [mul_add, add_comm]
  congr 1
  · simp only [mul_assoc]
  · rw [mul_assoc, ← mul_assoc (M x).adjugate, adjugate_mul, hd, one_smul, one_mul]

/-- The derivative of a map to `SL(2, ℂ)` after its inverse has trace zero. -/
theorem trace_leftForm (g : UpperHalfSpace → SL(2, ℂ)) {x : ℂ × ℝ} (hx : 0 < x.2)
    (hg : DifferentiableAt ℝ (gaugeEntries g) x) (v : ℂ × ℝ) : (leftForm g x v).trace = 0 := by
  have h := adjugate_fderiv_gaugeEntries hx hg v
  have h1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A * of (gaugeEntries g x)).trace) h
  simp only [neg_mul, mul_assoc, (adjugate_gaugeEntries_mul g hx).1, mul_one, trace_neg] at h1
  change _ = -(leftForm g x v).trace at h1
  simp only [leftForm, trace_fin_two, mul_apply, Fin.sum_univ_two, adjugate_fin_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h1 ⊢
  linear_combination (1 / 2 : ℂ) * h1

/-- The gauge as a matrix-valued map. -/
def gaugeMatrix (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  of (gaugeEntries g x)

/-- The entries read as matrices, as a continuous linear map. -/
def ofEntries : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap (ofLinearEquiv ℝ).toLinearMap

/-- The matrix-valued map is differentiable where the entries are. -/
theorem hasFDerivAt_gaugeMatrix {g : UpperHalfSpace → SL(2, ℂ)} {x : ℂ × ℝ}
    (hg : DifferentiableAt ℝ (gaugeEntries g) x) :
    HasFDerivAt (gaugeMatrix g) (ofEntries.comp (fderiv ℝ (gaugeEntries g) x)) x :=
  ofEntries.hasFDerivAt.comp x hg.hasFDerivAt

/-- Its determinant is one in the half-space. -/
theorem det_gaugeMatrix (g : UpperHalfSpace → SL(2, ℂ)) {x : ℂ × ℝ} (hx : 0 < x.2) :
    (gaugeMatrix g x).det = 1 := by
  rw [show gaugeMatrix g x = (g (UpperHalfSpace.mk x.1 x.2 hx) : Matrix (Fin 2) (Fin 2) ℂ) from by
    ext i j; simp [gaugeMatrix, gaugeEntries, hx]]
  exact SpecialLinearGroup.det_coe _

/-- **The symmetric square multiplies the density by four.** -/
theorem cubicDensity_symPowerExtension_three (g : UpperHalfSpace → SL(2, ℂ)) {x : ℂ × ℝ}
    (hx : 0 < x.2) (hg : DifferentiableAt ℝ (gaugeEntries g) x) :
    cubicDensity (fun y => Ptolemy.symPowerExtension 3 (gaugeMatrix g y)) x =
      4 * chernSimonsDensity g x := by
  have hφ := Ptolemy.differentiable_symPowerExtension 3
  set L := Gauge.pushLie (Ptolemy.symPowerExtension 3)
  have hlog : ∀ v, leftLog (fun y => Ptolemy.symPowerExtension 3 (gaugeMatrix g y)) x v =
      L (leftForm g x v) := fun v => by
    have hd : fderiv ℝ (fun y => Ptolemy.symPowerExtension 3 (gaugeMatrix g y)) x =
        (fderiv ℝ (Ptolemy.symPowerExtension 3) (gaugeMatrix g x)).comp
          (ofEntries.comp (fderiv ℝ (gaugeEntries g) x)) :=
      ((hφ _).hasFDerivAt.comp x (hasFDerivAt_gaugeMatrix hg)).fderiv
    have h := Gauge.fderiv_apply_mul hφ (gaugeMatrix g x) (leftForm g x v) 1
    rw [map_one, mul_one, mul_one, mul_one] at h
    have e : gaugeMatrix g x * leftForm g x v = ofEntries (fderiv ℝ (gaugeEntries g) x v) := by
      show of (gaugeEntries g x) * ((of (gaugeEntries g x)).adjugate * _) = _
      rw [← mul_assoc, (adjugate_gaugeEntries_mul g hx).2.1, one_mul]
      rfl
    rw [leftLog, hd]
    show _ * fderiv ℝ (Ptolemy.symPowerExtension 3) (gaugeMatrix g x)
      (ofEntries (fderiv ℝ (gaugeEntries g) x v)) = _
    rw [← e, h, ← mul_assoc, adjugate_mul, Ptolemy.det_symPowerExtension 3 (det_gaugeMatrix g hx),
      one_smul, one_mul]
  have htr : ∀ v, (leftForm g x v).trace = 0 := trace_leftForm g hx hg
  rw [cubicDensity, hlog, hlog, hlog, alternatedTrace, ← Gauge.pushLie_bracket hφ,
    Ptolemy.trace_pushLie_mul_pushLie 3 (htr _) (by rw [trace_sub, trace_mul_comm, sub_self]),
    chernSimonsDensity_eq_tripleTrace g hx, tripleTrace, Complex.real_smul]
  norm_num [Nat.choose]
  ring

end VolumeConjecture.Expansion

end
