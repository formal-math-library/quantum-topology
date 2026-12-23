/-
The Chern–Simons density of a product of two maps to `SL(2, ℂ)`.
-/
import Canon.Hyperbolic.ChernSimons
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Chern–Simons density of a product

For maps `g, h` of `H³` to `SL(2, ℂ)` the density of `g h` is the sum of the two densities and
half of the exterior derivative of the 2-form `tr (g⁻¹ dg ∧ dh h⁻¹)`, read in the coordinates
`(x, y, t)`.  Where the values of a map are a constant matrix times upper triangular ones its
density is zero.

## Main definitions

* `VolumeConjecture.Expansion.mixedForm g h`: the 2-form `tr (g⁻¹ dg ∧ dh h⁻¹)`.
* `VolumeConjecture.Expansion.coordinateCurl η`: the coefficient of its exterior derivative.

## Main results

* `VolumeConjecture.Expansion.chernSimonsDensity_mul`
* `VolumeConjecture.Expansion.chernSimonsDensity_eq_zero_of_coset`
-/

noncomputable section

open Filter Topology Matrix
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic

/-- The value of `g⁻¹ dg` on a vector, the inverse being written as the adjugate. -/
def leftForm (g : UpperHalfSpace → SL(2, ℂ)) (x v : ℂ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (of (gaugeEntries g x)).adjugate * of (fderiv ℝ (gaugeEntries g) x v)

/-- The value of `dh h⁻¹` on a vector, the inverse being written as the adjugate. -/
def rightForm (h : UpperHalfSpace → SL(2, ℂ)) (x v : ℂ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  of (fderiv ℝ (gaugeEntries h) x v) * (of (gaugeEntries h x)).adjugate

/-- The 2-form `tr (g⁻¹ dg ∧ dh h⁻¹)`. -/
def mixedForm (g h : UpperHalfSpace → SL(2, ℂ)) (x u v : ℂ × ℝ) : ℂ :=
  (leftForm g x u * rightForm h x v - leftForm g x v * rightForm h x u).trace

/-- The coefficient of `dx dy dt` of the exterior derivative of a 2-form. -/
def coordinateCurl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℂ × ℝ → ℂ × ℝ → ℂ × ℝ → E) (x : ℂ × ℝ) : E :=
  fderiv ℝ (fun y => η y (Complex.I, 0) (0, 1)) x (1, 0) +
    fderiv ℝ (fun y => η y (0, 1) (1, 0)) x (Complex.I, 0) +
    fderiv ℝ (fun y => η y (1, 0) (Complex.I, 0)) x (0, 1)

/-- The alternated trace `tr (A (B C - C B))`. -/
def tripleTrace (A B C : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := (A * (B * C - C * B)).trace

/-- The alternated trace does not see a conjugation. -/
theorem tripleTrace_conj {P Q : Matrix (Fin 2) (Fin 2) ℂ} (h : Q * P = 1)
    (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleTrace (P * A * Q) (P * B * Q) (P * C * Q) = tripleTrace A B C := by
  have hm : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, P * X * Q * (P * Y * Q) = P * (X * Y) * Q :=
    fun X Y => by
      rw [show P * X * Q * (P * Y * Q) = P * X * (Q * P) * Y * Q by simp only [Matrix.mul_assoc],
        h, Matrix.mul_one, Matrix.mul_assoc P X Y]
  rw [tripleTrace, tripleTrace, hm B C, hm C B, ← Matrix.sub_mul, ← Matrix.mul_sub, hm,
    Matrix.trace_mul_cycle, h, Matrix.one_mul]

/-- The expansion of the alternated trace of sums. -/
theorem tripleTrace_add (A B C A' B' C' : Matrix (Fin 2) (Fin 2) ℂ) :
    tripleTrace (A + A') (B + B') (C + C') =
      tripleTrace A B C + tripleTrace A' B' C' +
        ((A * B * C').trace - (A * C * B').trace + (B * C * A').trace -
          (B * A * C').trace + (C * A * B').trace - (C * B * A').trace) +
        ((A * B' * C').trace - (A * C' * B').trace + (B * C' * A').trace -
          (B * A' * C').trace + (C * A' * B').trace - (C * B' * A').trace) := by
  simp only [tripleTrace, trace_fin_two, mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.add_apply]
  ring

section Curves

variable {a b : ℝ → Fin 2 → Fin 2 → ℂ} {a' b' : Fin 2 → Fin 2 → ℂ}

/-- The product rule for curves of matrices. -/
theorem hasDerivAt_matrixMul (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) :
    HasDerivAt (fun s => of.symm (of (a s) * of (b s)))
      (of.symm (of a' * of (b 0) + of (a 0) * of b')) 0 := by
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  have ha' := fun k l => hasDerivAt_pi.1 (hasDerivAt_pi.1 ha k) l
  have hb' := fun k l => hasDerivAt_pi.1 (hasDerivAt_pi.1 hb k) l
  have h := ((ha' i 0).mul (hb' 0 j)).add ((ha' i 1).mul (hb' 1 j))
  convert h using 1
  · funext s
    simp [mul_apply, Fin.sum_univ_two]
  · simp [mul_apply, Fin.sum_univ_two]
    ring

/-- The adjugate of a curve of matrices is differentiated entry by entry. -/
theorem hasDerivAt_adjugate (ha : HasDerivAt a a' 0) :
    HasDerivAt (fun s => of.symm (of (a s)).adjugate) (of.symm (of a').adjugate) 0 := by
  have ha' := fun k l => hasDerivAt_pi.1 (hasDerivAt_pi.1 ha k) l
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  exacts [ha' 1 1, (ha' 0 1).neg, (ha' 1 0).neg, ha' 0 0]

/-- The trace of a curve of matrices is differentiated under the trace. -/
theorem hasDerivAt_trace (ha : HasDerivAt a a' 0) :
    HasDerivAt (fun s => (of (a s)).trace) (of a').trace 0 := by
  simp only [trace_fin_two, of_apply]
  exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 ha 0) 0).add (hasDerivAt_pi.1 (hasDerivAt_pi.1 ha 1) 1)

end Curves

/-- A derivative read on the line through the point. -/
theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ × ℝ → E}
    {x : ℂ × ℝ} (hF : DifferentiableAt ℝ F x) (w : ℂ × ℝ) :
    HasDerivAt (fun s : ℝ => F (x + s • w)) (fderiv ℝ F x w) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hF' : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • w) := by simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt 0 hl

variable {g h : UpperHalfSpace → SL(2, ℂ)} {x : ℂ × ℝ}

/-- In the half-space the matrix of entries has determinant one. -/
theorem adjugate_gaugeEntries_mul (g : UpperHalfSpace → SL(2, ℂ)) {y : ℂ × ℝ} (hy : 0 < y.2) :
    (of (gaugeEntries g y)).adjugate * of (gaugeEntries g y) = 1 ∧
      of (gaugeEntries g y) * (of (gaugeEntries g y)).adjugate = 1 ∧
      (of (gaugeEntries g y))⁻¹ = (of (gaugeEntries g y)).adjugate := by
  have hd : (of (gaugeEntries g y)).det = 1 := by
    rw [show of (gaugeEntries g y) = (g (UpperHalfSpace.mk y.1 y.2 hy) : Matrix (Fin 2) (Fin 2) ℂ)
      from by ext i j; simp [gaugeEntries, hy]]
    exact SpecialLinearGroup.det_coe _
  refine ⟨by rw [adjugate_mul, hd, one_smul], by rw [mul_adjugate, hd, one_smul], ?_⟩
  rw [inv_def, hd, Ring.inverse_one, one_smul]

/-- The entries of a product of gauges are the product of the entries. -/
theorem gaugeEntries_mul (g h : UpperHalfSpace → SL(2, ℂ)) :
    gaugeEntries (fun p => g p * h p) =
      fun y => of.symm (of (gaugeEntries g y) * of (gaugeEntries h y)) := by
  funext y i j
  by_cases hy : 0 < y.2 <;> simp [gaugeEntries, hy, mul_apply]

/-- Near a point of the half-space the points are in it. -/
theorem eventually_snd_pos (hx : 0 < x.2) : ∀ᶠ y in 𝓝 x, 0 < y.2 :=
  continuous_snd.continuousAt.eventually_mem (Ioi_mem_nhds hx)

/-- The density written with the forms `g⁻¹ dg`. -/
theorem chernSimonsDensity_eq_tripleTrace (g : UpperHalfSpace → SL(2, ℂ)) (hx : 0 < x.2) :
    chernSimonsDensity g x = -(1 / 2) *
      tripleTrace (leftForm g x (1, 0)) (leftForm g x (Complex.I, 0)) (leftForm g x (0, 1)) := by
  simp only [chernSimonsDensity, tripleTrace, leftForm, (adjugate_gaugeEntries_mul g hx).2.2]

/-- The derivative of the inverse: `(g⁻¹)' = - g⁻¹ g' g⁻¹`. -/
theorem adjugate_fderiv_gaugeEntries (hx : 0 < x.2)
    (hg : DifferentiableAt ℝ (gaugeEntries g) x) (w : ℂ × ℝ) :
    (of (fderiv ℝ (gaugeEntries g) x w)).adjugate =
      -((of (gaugeEntries g x)).adjugate * of (fderiv ℝ (gaugeEntries g) x w) *
        (of (gaugeEntries g x)).adjugate) := by
  have hl := hasDerivAt_line hg w
  have hm := hasDerivAt_matrixMul (hasDerivAt_adjugate hl) hl
  have hev : (fun s : ℝ => of.symm (of (of.symm (of (gaugeEntries g (x + s • w))).adjugate) *
      of (gaugeEntries g (x + s • w)))) =ᶠ[𝓝 0]
        fun _ => of.symm (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hc : Tendsto (fun s : ℝ => x + s • w) (𝓝 0) (𝓝 x) := by
      simpa using (Continuous.tendsto (f := fun s : ℝ => x + s • w) (by fun_prop) 0)
    filter_upwards [hc.eventually (eventually_snd_pos hx)] with s hs
    rw [Equiv.apply_symm_apply, (adjugate_gaugeEntries_mul g hs).1]
  have e := hm.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev)
  have e' := congrArg of e
  simp only [Equiv.apply_symm_apply, zero_smul, add_zero] at e'
  have h0 : of (0 : Fin 2 → Fin 2 → ℂ) = 0 := rfl
  rw [h0] at e'
  rw [← Matrix.mul_one (of (fderiv ℝ (gaugeEntries g) x w)).adjugate,
    ← (adjugate_gaugeEntries_mul g hx).2.1, ← Matrix.mul_assoc, eq_neg_iff_add_eq_zero,
    ← Matrix.add_mul, e', Matrix.zero_mul]

/-- The form of a product: `(g h)⁻¹ d (g h) = h⁻¹ (g⁻¹ dg + dh h⁻¹) h`. -/
theorem leftForm_mul (hx : 0 < x.2) (hg : DifferentiableAt ℝ (gaugeEntries g) x)
    (hh : DifferentiableAt ℝ (gaugeEntries h) x) (v : ℂ × ℝ) :
    leftForm (fun p => g p * h p) x v =
      (of (gaugeEntries h x)).adjugate * (leftForm g x v + rightForm h x v) *
        of (gaugeEntries h x) := by
  have hd : DifferentiableAt ℝ (gaugeEntries fun p => g p * h p) x := by
    rw [gaugeEntries_mul]
    refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    have hg' := fun k l => differentiableAt_pi.1 (differentiableAt_pi.1 hg k) l
    have hh' := fun k l => differentiableAt_pi.1 (differentiableAt_pi.1 hh k) l
    simp only [of_symm_apply, mul_apply, Fin.sum_univ_two, of_apply]
    exact ((hg' i 0).mul (hh' 0 j)).add ((hg' i 1).mul (hh' 1 j))
  have e := (hasDerivAt_line hd v).unique
    (by simpa only [gaugeEntries_mul] using
      hasDerivAt_matrixMul (hasDerivAt_line hg v) (hasDerivAt_line hh v))
  simp only [zero_smul, add_zero] at e
  rw [leftForm, e]
  simp only [gaugeEntries_mul, Equiv.apply_symm_apply, adjugate_mul_distrib, leftForm, rightForm]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, (adjugate_gaugeEntries_mul h hx).1,
    Matrix.mul_one]
  congr 1
  · rw [← Matrix.mul_assoc (of (gaugeEntries g x)).adjugate (of (gaugeEntries g x)),
      (adjugate_gaugeEntries_mul g hx).1, Matrix.one_mul]

/-- The form `dh h⁻¹` is the conjugate of `h⁻¹ dh`. -/
theorem leftForm_eq_conj_rightForm (hx : 0 < x.2) (v : ℂ × ℝ) :
    leftForm h x v =
      (of (gaugeEntries h x)).adjugate * rightForm h x v * of (gaugeEntries h x) := by
  rw [leftForm, rightForm, Matrix.mul_assoc, Matrix.mul_assoc,
    (adjugate_gaugeEntries_mul h hx).1, Matrix.mul_one]

/-- The derivative of `tr (g⁻¹ dg (u) dh h⁻¹ (v))` along `w`. -/
theorem fderiv_trace_leftForm_mul_rightForm (hx : 0 < x.2)
    (hg : ContDiffAt ℝ 2 (gaugeEntries g) x) (hh : ContDiffAt ℝ 2 (gaugeEntries h) x)
    (u v w : ℂ × ℝ) :
    fderiv ℝ (fun y => (leftForm g y u * rightForm h y v).trace) x w =
      -(leftForm g x w * leftForm g x u * rightForm h x v).trace -
        (leftForm g x u * rightForm h x v * rightForm h x w).trace +
        ((of (gaugeEntries g x)).adjugate *
          of (fderiv ℝ (fderiv ℝ (gaugeEntries g)) x w u) * rightForm h x v).trace +
        (leftForm g x u * (of (fderiv ℝ (fderiv ℝ (gaugeEntries h)) x w v) *
          (of (gaugeEntries h x)).adjugate)).trace := by
  have dg := hg.differentiableAt (by norm_num)
  have dh := hh.differentiableAt (by norm_num)
  have d2g : DifferentiableAt ℝ (fderiv ℝ (gaugeEntries g)) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have d2h : DifferentiableAt ℝ (fderiv ℝ (gaugeEntries h)) x :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have du : DifferentiableAt ℝ (fun y => fderiv ℝ (gaugeEntries g) y u) x :=
    d2g.clm_apply (differentiableAt_const u)
  have dv : DifferentiableAt ℝ (fun y => fderiv ℝ (gaugeEntries h) y v) x :=
    d2h.clm_apply (differentiableAt_const v)
  have hgu : fderiv ℝ (fun y => fderiv ℝ (gaugeEntries g) y u) x w =
      fderiv ℝ (fderiv ℝ (gaugeEntries g)) x w u := by
    rw [fderiv_clm_apply d2g (differentiableAt_const u)]; simp
  have hhv : fderiv ℝ (fun y => fderiv ℝ (gaugeEntries h) y v) x w =
      fderiv ℝ (fderiv ℝ (gaugeEntries h)) x w v := by
    rw [fderiv_clm_apply d2h (differentiableAt_const v)]; simp
  have hd : DifferentiableAt ℝ (fun y => (leftForm g y u * rightForm h y v).trace) x := by
    have eg := fun k l => differentiableAt_pi.1 (differentiableAt_pi.1 dg k) l
    have eh := fun k l => differentiableAt_pi.1 (differentiableAt_pi.1 dh k) l
    have egu := fun k l => differentiableAt_pi.1 (differentiableAt_pi.1 du k) l
    have ehv := fun k l => differentiableAt_pi.1 (differentiableAt_pi.1 dv k) l
    simp only [leftForm, rightForm, trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply,
      adjugate_fin_two, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    fun_prop
  have hprod := hasDerivAt_trace (hasDerivAt_matrixMul
    (hasDerivAt_matrixMul (hasDerivAt_adjugate (hasDerivAt_line dg w)) (hasDerivAt_line du w))
    (hasDerivAt_matrixMul (hasDerivAt_line dv w) (hasDerivAt_adjugate (hasDerivAt_line dh w))))
  have e := (hasDerivAt_line hd w).unique
    (by simpa only [Equiv.apply_symm_apply, leftForm, rightForm] using hprod)
  rw [e]
  simp only [zero_smul, add_zero, hgu, hhv, adjugate_fderiv_gaugeEntries hx dg,
    adjugate_fderiv_gaugeEntries hx dh, leftForm, rightForm, Matrix.trace_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
  ring

/-- **The density of a product**: the two densities and half of `d tr (g⁻¹ dg ∧ dh h⁻¹)`. -/
theorem chernSimonsDensity_mul (hx : 0 < x.2) (hg : ContDiffAt ℝ 2 (gaugeEntries g) x)
    (hh : ContDiffAt ℝ 2 (gaugeEntries h) x) :
    chernSimonsDensity (fun p => g p * h p) x =
      chernSimonsDensity g x + chernSimonsDensity h x +
        1 / 2 * coordinateCurl (mixedForm g h) x := by
  have dg := hg.differentiableAt (by norm_num)
  have dh := hh.differentiableAt (by norm_num)
  have sg := hg.isSymmSndFDerivAt (by simp)
  have sh := hh.isSymmSndFDerivAt (by simp)
  have hdiff : ∀ u v, DifferentiableAt ℝ (fun y => (leftForm g y u * rightForm h y v).trace) x := by
    intro u v
    have d2g : DifferentiableAt ℝ (fun y => fderiv ℝ (gaugeEntries g) y u) x :=
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const u)
    have d2h : DifferentiableAt ℝ (fun y => fderiv ℝ (gaugeEntries h) y v) x :=
      ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const v)
    have eg := fun k l => differentiableAt_pi.1 (differentiableAt_pi.1 dg k) l
    have eh := fun k l => differentiableAt_pi.1 (differentiableAt_pi.1 dh k) l
    have egu := fun k l => differentiableAt_pi.1 (differentiableAt_pi.1 d2g k) l
    have ehv := fun k l => differentiableAt_pi.1 (differentiableAt_pi.1 d2h k) l
    simp only [leftForm, rightForm, trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply,
      adjugate_fin_two, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    fun_prop
  have hη : ∀ u v w, fderiv ℝ (fun y => mixedForm g h y u v) x w =
      fderiv ℝ (fun y => (leftForm g y u * rightForm h y v).trace) x w -
        fderiv ℝ (fun y => (leftForm g y v * rightForm h y u).trace) x w := fun u v w => by
    simp only [mixedForm, Matrix.trace_sub]
    rw [fderiv_fun_sub (hdiff u v) (hdiff v u)]
    rfl
  have hconj : (of (gaugeEntries h x)) * (of (gaugeEntries h x)).adjugate = 1 :=
    (adjugate_gaugeEntries_mul h hx).2.1
  rw [chernSimonsDensity_eq_tripleTrace _ hx, chernSimonsDensity_eq_tripleTrace g hx,
    chernSimonsDensity_eq_tripleTrace h hx, leftForm_mul hx dg dh, leftForm_mul hx dg dh,
    leftForm_mul hx dg dh, leftForm_eq_conj_rightForm (h := h) hx,
    leftForm_eq_conj_rightForm (h := h) hx,
    leftForm_eq_conj_rightForm (h := h) hx, tripleTrace_conj hconj, tripleTrace_conj hconj,
    tripleTrace_add]
  simp only [coordinateCurl, hη, fderiv_trace_leftForm_mul_rightForm hx hg hh,
    sg.eq (Complex.I, 0) (1, 0),
    sg.eq (0, 1) (1, 0), sg.eq (0, 1) (Complex.I, 0), sh.eq (Complex.I, 0) (1, 0),
    sh.eq (0, 1) (1, 0), sh.eq (0, 1) (Complex.I, 0)]
  ring

/-- Where the values of a map lie in one coset of the upper triangular group its density is
zero. -/
theorem chernSimonsDensity_eq_zero_of_coset (hx : 0 < x.2)
    (hg : DifferentiableAt ℝ (gaugeEntries g) x) (c : Matrix (Fin 2) (Fin 2) ℂ) (hc : c.det = 1)
    (h : ∀ᶠ y in 𝓝 x, (c * of (gaugeEntries g y)) 1 0 = 0) : chernSimonsDensity g x = 0 := by
  have hd : ∀ v, (c * of (fderiv ℝ (gaugeEntries g) x v)) 1 0 = 0 := fun v => by
    have hl := hasDerivAt_line hg v
    have hc0 : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa using (Continuous.tendsto (f := fun s : ℝ => x + s • v) (by fun_prop) 0)
    have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1
      (hasDerivAt_matrixMul (hasDerivAt_const (0 : ℝ) (of.symm c)) hl) 1) 0
    have h2 : (fun s : ℝ => of.symm (of (of.symm c) * of (gaugeEntries g (x + s • v))) 1 0)
        =ᶠ[𝓝 0] fun _ => (0 : ℂ) := hc0.eventually h
    have e := h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq h2)
    simpa [mul_apply, Fin.sum_univ_two] using e
  have h0 := h.self_of_nhds
  set U := c * of (gaugeEntries g x) with hU
  have hUdet : U.det = 1 := by
    have hdet : (of (gaugeEntries g x)).det = 1 := by
      rw [show of (gaugeEntries g x) = (g (UpperHalfSpace.mk x.1 x.2 hx) :
        Matrix (Fin 2) (Fin 2) ℂ) from by ext i j; simp [gaugeEntries, hx]]
      exact SpecialLinearGroup.det_coe _
    rw [hU, det_mul, hc, hdet, one_mul]
  have hA : ∀ v, leftForm g x v = U.adjugate * (c * of (fderiv ℝ (gaugeEntries g) x v)) :=
      fun v => by
    rw [hU, adjugate_mul_distrib, leftForm, Matrix.mul_assoc (of _).adjugate c.adjugate,
      ← Matrix.mul_assoc c.adjugate c, adjugate_mul, hc, one_smul, Matrix.one_mul]
  have h10 : ∀ v, leftForm g x v 1 0 = 0 := fun v => by
    rw [hA, mul_apply, Fin.sum_univ_two, hd, mul_zero, add_zero, adjugate_fin_two]
    simp [h0]
  rw [chernSimonsDensity_eq_tripleTrace g hx]
  simp only [tripleTrace, trace_fin_two, mul_apply, Fin.sum_univ_two, Matrix.sub_apply, h10]
  ring

end VolumeConjecture.Expansion

end
