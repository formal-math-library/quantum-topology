/-
Tests for the Sobolev inner products of integer order.
-/
import Canon.Gauge.DomainConnection
import Canon.Lemmas.Links3.Analysis.SobolevNorm
import Canon.Published3.Analysis.SobolevInner
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tests for the Sobolev inner products

* The inner product is the sum over the iterated partial derivatives of order at most `k`.
* On the unit interval the function `x²` has `‖x²‖² = 83/15` in `H²`.
* On the unit square the function `x y` has `‖x y‖² = 25/9` in `H²`: its mixed derivative counts
  twice.
* The inner product is symmetric and not negative on the diagonal, and the norms increase with `k`.
* The norm of class `L²_1` of a connection form comes from the inner product of order 1.
-/

namespace Published3

open MeasureTheory

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι] (μ : Measure E) (v : ι → E)

/-- The inner product is the sum over the iterated partial derivatives. -/
theorem sobolevInner_eq_sum (k : ℕ) {f h : E → F} (hf : ContDiff ℝ k f) (hh : ContDiff ℝ k h) :
    sobolevInner μ v k f h = ∑ m ∈ Finset.range (k + 1), ∑ I : Fin m → ι,
      ∫ x, inner ℝ (iteratedFDeriv ℝ m f x (v ∘ I)) (iteratedFDeriv ℝ m h x (v ∘ I)) ∂μ := by
  induction k generalizing f h with
  | zero => simp [sobolevInner]
  | succ k ih =>
    have hd : ∀ {w : E → F}, ContDiff ℝ (k + 1 : ℕ) w → ∀ i,
        ContDiff ℝ k fun x => fderiv ℝ w x (v i) :=
      fun hw i => (hw.fderiv_right (m := k) (by norm_cast)).clm_apply contDiff_const
    have h1 : ∀ {w : E → F}, ContDiff ℝ (k + 1 : ℕ) w → ∀ m ∈ Finset.range (k + 1),
        ∀ (i : ι) (I : Fin m → ι) x, iteratedFDeriv ℝ (m + 1) w x
          (v ∘ Fin.snocEquiv (fun _ => ι) (i, I)) =
          iteratedFDeriv ℝ m (fun y => fderiv ℝ w y (v i)) x (v ∘ I) := by
      intro w hw m hm i I x
      have h2 : Fin.init (v ∘ Fin.snocEquiv (fun _ => ι) (i, I)) = v ∘ I := by
        funext j
        simp [Fin.init]
      rw [iteratedFDeriv_succ_apply_right, h2,
        iteratedFDeriv_clm_apply_const_apply (hw.fderiv_right (m := k) (by norm_cast))
          (by exact_mod_cast Finset.mem_range_succ_iff.1 hm)]
      simp
    rw [sobolevInner, Finset.sum_range_succ']
    simp only [ih (hd hf _) (hd hh _)]
    rw [Finset.sum_comm, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
      simp only [h1 hf m hm, h1 hh m hm]
    · simp

/-- The inner product is symmetric. -/
theorem sobolevInner_comm (k : ℕ) (f h : E → F) :
    sobolevInner μ v k f h = sobolevInner μ v k h f := by
  induction k generalizing f h with
  | zero => simp only [sobolevInner, real_inner_comm]
  | succ k ih => simp only [sobolevInner, real_inner_comm, ih]

/-- The square of the norm is not negative. -/
theorem sobolevInner_self_nonneg (k : ℕ) (f : E → F) : 0 ≤ sobolevInner μ v k f f := by
  induction k generalizing f with
  | zero => exact integral_nonneg fun x => real_inner_self_nonneg
  | succ k ih =>
    exact add_nonneg (integral_nonneg fun x => real_inner_self_nonneg)
      (Finset.sum_nonneg fun i _ => ih _)

/-- The norms increase with the order. -/
theorem sobolevInner_self_le_succ (k : ℕ) (f : E → F) :
    sobolevInner μ v k f f ≤ sobolevInner μ v (k + 1) f f := by
  induction k generalizing f with
  | zero =>
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sobolevInner_self_nonneg _ _ _ _)
  | succ k ih => exact add_le_add_right (Finset.sum_le_sum fun i _ => ih _) _

/-- On the unit interval `‖x²‖² = 1/5 + 4/3 + 4` in `H²`. -/
theorem sobolevInner_interval : sobolevInner (volume.restrict (Set.Ioc 0 1))
    (fun _ : Unit => (1 : ℝ)) 2 (fun x => x ^ 2) (fun x => x ^ 2) = 83 / 15 := by
  have h1 : ∀ x : ℝ, fderiv ℝ (fun x : ℝ => x ^ 2) x 1 = 2 * x := by
    intro x
    rw [(hasDerivAt_pow 2 x).hasFDerivAt.fderiv]
    simp
  have h2 : ∀ x : ℝ, fderiv ℝ (fun x : ℝ => 2 * x) x 1 = 2 := by
    intro x
    rw [((hasDerivAt_id' x).const_mul 2).hasFDerivAt.fderiv]
    simp
  have h3 : ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 := fun x => by ring
  have h4 : ∀ x : ℝ, 2 * x * (2 * x) = 4 * x ^ 2 := fun x => by ring
  simp only [sobolevInner, h1, h2, Finset.univ_unique, Finset.sum_singleton, RCLike.inner_apply,
    conj_trivial, h3, h4, ← intervalIntegral.integral_of_le zero_le_one]
  norm_num

/-- On the unit square `‖x y‖² = 1/9 + 1/3 + 1/3 + 2` in `H²`: the mixed derivative counts twice. -/
theorem sobolevInner_square : sobolevInner
    ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    ![((1 : ℝ), (0 : ℝ)), (0, 1)] 2 (fun p => p.1 * p.2) (fun p => p.1 * p.2) = 25 / 9 := by
  have h1 : ∀ q v : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => p.1 * p.2) q v = q.1 * v.2 + q.2 * v.1 := by
    intro q v
    rw [(hasFDerivAt_fst.fun_mul hasFDerivAt_snd).fderiv]
    simp
  have h2 : ∫ x in Set.Ioc (0 : ℝ) 1, x ^ 2 = 1 / 3 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    norm_num
  have h3 : ∀ f g : ℝ → ℝ, ∫ p, f p.1 * g p.2
      ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      (∫ x in Set.Ioc (0 : ℝ) 1, f x) * ∫ x in Set.Ioc (0 : ℝ) 1, g x := fun f g =>
    integral_prod_mul f g
  have h4 := h3 (fun x => x ^ 2) (fun x => x ^ 2)
  have h5 := h3 (fun x => 1) (fun x => x ^ 2)
  have h6 := h3 (fun x => x ^ 2) (fun x => 1)
  have h7 := h3 (fun x => 1) (fun x => 1)
  simp only [h2] at h4 h5 h6
  simp at h5 h6 h7
  have h8 : ∀ p : ℝ × ℝ, (|p.1| * |p.2|) ^ 2 = p.1 ^ 2 * p.2 ^ 2 := fun p => by
    rw [mul_pow, sq_abs, sq_abs]
  simp [sobolevInner, h1, fderiv_fst, fderiv_snd, h8, h4, h5, h6, h7]
  norm_num

section Connection

open scoped ENNReal Matrix.Norms.L2Operator

/-- Over an open set, the square of the norm of class `L²_1` of a connection form is the sum of the
Sobolev inner products of order 1 of its components with themselves. -/
theorem sobolevNorm_sq_eq_sum {E 𝕜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [RCLike 𝕜] {N : ℕ}
    [NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜)] {G : Submonoid (Matrix (Fin N) (Fin N) 𝕜)}
    {s : Set E} (hs : IsOpen s) (A : Gauge.DomainConnection G s) (hA : A.sobolevNorm ≠ ∞) :
    A.sobolevNorm ^ 2 = ENNReal.ofReal (∑ i, ∑ p, ∑ q,
      sobolevInner (volume.restrict s) (stdOrthonormalBasis ℝ E) 1
        (fun x => A.form x (stdOrthonormalBasis ℝ E i) p q)
        (fun x => A.form x (stdOrthonormalBasis ℝ E i) p q)) :=
  sobolevNorm_sq hs A hA

end Connection

end Published3
