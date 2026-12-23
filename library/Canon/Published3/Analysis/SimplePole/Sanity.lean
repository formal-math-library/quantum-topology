/-
Tests for linear differential equations with a simple pole.
-/
import Canon.Published3.Analysis.SimplePole
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Tests for `Published3.IsNonResonant` and `Published3.IsNormalFormSolution`

* For an operator of a finite-dimensional complex vector space, non-resonance says that no two
  eigenvalues differ by a positive integer. Complex numbers are non-resonant, and the matrix
  `diag (1, 0)` is resonant.
* For a non-resonant residue two solutions in normal form agree near `0`.
* On the line, `e ^ (a t) t ^ c` is the solution in normal form of `Y' = (c / t + a) Y`; a multiple
  of it is not.
* A system of two equations whose residue and regular part do not commute has a solution in normal
  form.
* For the resonant residue `diag (1, 0)` there need not be any solution in normal form.
-/

namespace Published3
namespace SimplePoleSanity

/-- Examples: complex numbers are non-resonant; here `0` and `2`. -/
theorem isNonResonant_complex : IsNonResonant (0 : ℂ) ∧ IsNonResonant (2 : ℂ) := by
  have h : ∀ c : ℂ, IsNonResonant c := fun c m hm => by
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have : (fun x : ℂ => m • x - (c * x - x * c)) = fun x => (m : ℂ) * x := by
      funext x
      rw [nsmul_eq_mul]
      ring
    rw [this]
    exact mulLeft_bijective₀ _ hm'
  exact ⟨h 0, h 2⟩

/-- Non-example: the eigenvalues of `diag (1, 0)` differ by `1`. -/
theorem not_isNonResonant_diagonal :
    ¬ IsNonResonant (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h0 := (h 1 one_ne_zero).1 (a₁ := !![0, 1; 0, 0]) (a₂ := 0) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul_diagonal])
  simpa using congrFun (congrFun h0 0) 1

/-- For an operator of a finite-dimensional complex vector space, non-resonance says that no two
eigenvalues differ by a positive integer. -/
theorem isNonResonant_iff {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : Module.End ℂ V) : IsNonResonant C ↔
      ∀ a b : ℂ, C.HasEigenvalue a → C.HasEigenvalue b → ∀ m : ℕ, m ≠ 0 → a - b ≠ m := by
  constructor
  · rintro h a b ha hb m hm hab
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    obtain ⟨u, hu⟩ := hb.exists_hasEigenvector
    have hlt : LinearMap.range (C - algebraMap ℂ (Module.End ℂ V) b) < ⊤ := by
      rw [lt_top_iff_ne_top, Ne, LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective]
      exact fun h => hu.2 (h (by simp [hu.apply_eq_smul] : _ = (C - algebraMap ℂ _ b) 0))
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    have hφC : ∀ w, φ (C w) = b * φ w := fun w => by
      have := hle (LinearMap.mem_range_self _ w)
      simpa [sub_eq_zero] using this
    have h0 := (h m hm).1 (a₁ := φ.smulRight v) (a₂ := 0) (by
      ext w
      have hCv : C v = a • v := hv.apply_eq_smul
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        Module.End.mul_apply, map_smul, hφC, hCv, mul_zero, zero_mul, sub_self, smul_zero,
        LinearMap.zero_apply]
      rw [← Nat.cast_smul_eq_nsmul ℂ, ← hab]
      module)
    obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
      by_contra! hw
      exact hφ (LinearMap.ext hw)
    have := LinearMap.congr_fun h0 w
    simp [hw, hv.2] at this
  · intro h m hm
    let L : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V :=
      (m : ℂ) • LinearMap.id - (LinearMap.mulLeft ℂ C - LinearMap.mulRight ℂ C)
    have hL : (fun x : Module.End ℂ V => m • x - (C * x - x * C)) = L := by
      funext x
      simp [L, Nat.cast_smul_eq_nsmul]
    rw [hL]
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      rcases subsingleton_or_nontrivial V with hV | hV
      · exact Subsingleton.elim _ _
      set D : Module.End ℂ V := C + algebraMap ℂ _ (m : ℂ) with hD
      have hx' : (m : ℂ) • x = C * x - x * C := sub_eq_zero.1 hx
      have hcomm : SemiconjBy x D C := by
        rw [SemiconjBy, hD, mul_add, ← Algebra.commutes, ← Algebra.smul_def, hx', add_sub_cancel]
      have hpoly : ∀ p : Polynomial ℂ, x * Polynomial.aeval D p = Polynomial.aeval C p * x := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
        | monomial n a =>
          rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← mul_assoc,
            ← Algebra.commutes, mul_assoc, mul_assoc, (hcomm.pow_right n).eq]
      have hunit : IsUnit (Polynomial.aeval D (minpoly ℂ C)) := by
        rw [← spectrum.zero_notMem_iff ℂ, spectrum.map_polynomial_aeval_of_degree_pos _ _
          (minpoly.degree_pos (Algebra.IsIntegral.isIntegral C))]
        rintro ⟨k, hk, hk0⟩
        refine h k (k - m) (Module.End.hasEigenvalue_iff_isRoot.2 hk0)
          (Module.End.hasEigenvalue_iff_mem_spectrum.2 ?_) m hm (sub_sub_cancel _ _)
        exact (spectrum.add_mem_add_iff (s := (m : ℂ))).1 (by rwa [sub_add_cancel, add_comm _ C])
      have h0 := hpoly (minpoly ℂ C)
      rw [minpoly.aeval, zero_mul] at h0
      exact hunit.mul_left_eq_zero.1 h0
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

open Filter Topology NormedSpace in
/-- The equation for the analytic part `H` of a solution in normal form:
`H' = (C H - H C) / t + R H`. -/
theorem hasDerivAt_analyticPart {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {C : A} {R Y H : ℝ → A} (hH : AnalyticAt ℝ H 0) {r : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Set.Ioo 0 r, Y t = H t * exp (Real.log t • C) ∧
      HasDerivAt Y ((t⁻¹ • C + R t) * Y t) t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv H t = t⁻¹ • (C * H t - H t * C) + R t * H t := by
  filter_upwards [Ioo_mem_nhdsGT hr, nhdsWithin_le_nhds hH.eventually_analyticAt] with t ht hHt
  have hexp : HasDerivAt (fun s : ℝ => exp (Real.log s • C)) (t⁻¹ • (exp (Real.log t • C) * C)) t :=
    (hasDerivAt_exp_smul_const C (Real.log t)).scomp t (Real.hasDerivAt_log ht.1.ne')
  have hY : HasDerivAt Y (deriv H t * exp (Real.log t • C) +
      H t * (t⁻¹ • (exp (Real.log t • C) * C))) t := by
    refine (hHt.differentiableAt.hasDerivAt.mul hexp).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (h s hs).1
  have hcomm : exp (Real.log t • C) * C = C * exp (Real.log t • C) :=
    (((Commute.refl C).smul_left (Real.log t)).exp_left).eq
  have huniq := hY.unique (h t ht).2
  rw [(h t ht).1, hcomm, ← smul_mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul] at huniq
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have := (isUnit_exp (Real.log t • C)).mul_left_inj.1 huniq
  rw [eq_sub_of_add_eq this, smul_sub, add_mul, smul_mul_assoc, mul_smul_comm]
  abel

open Filter Topology in
/-- **Uniqueness.**  If the residue is non-resonant, two solutions in normal form agree near `0`. -/
theorem eventuallyEq_of_isNonResonant {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {C : A} {R Y Y' : ℝ → A} (hC : IsNonResonant C) (hR : ContinuousAt R 0)
    (hY : IsNormalFormSolution C R Y) (hY' : IsNormalFormSolution C R Y') :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Y t = Y' t := by
  obtain ⟨H, hH, hH0, r, hr, h⟩ := hY
  obtain ⟨H', hH', hH0', r', hr', h'⟩ := hY'
  have hzero : ∀ᶠ t in 𝓝 (0 : ℝ), (H - H') t = 0 := by
    by_contra hne
    obtain ⟨n, g, hg, hg0, heq⟩ := ((hH.sub hH').exists_eventuallyEq_pow_smul_nonzero_iff).2 hne
    have hn : n ≠ 0 := by
      rintro rfl
      have := heq.self_of_nhds
      simp [hH0, hH0'] at this
      exact hg0 this.symm
    have hlim : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        n • g t + t • deriv g t - (C * g t - g t * C) - t • (R t * g t) = 0 := by
      filter_upwards [hasDerivAt_analyticPart hH hr h, hasDerivAt_analyticPart hH' hr' h',
        nhdsWithin_le_nhds heq.eventually_nhds, nhdsWithin_le_nhds hg.eventually_analyticAt,
        nhdsWithin_le_nhds hH.eventually_analyticAt, nhdsWithin_le_nhds hH'.eventually_analyticAt,
        self_mem_nhdsWithin] with t h1 h2 h3 h4 h5 h6 ht
      have ht0 : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have e1 : H t - H' t = t ^ (m + 1) • g t := by simpa using h3.self_of_nhds
      have e2 : deriv H t - deriv H' t = t ^ (m + 1) • deriv g t + ((m + 1 : ℕ) * t ^ m) • g t := by
        have hd := (h5.differentiableAt.hasDerivAt.sub h6.differentiableAt.hasDerivAt)
        have hp : HasDerivAt (fun s : ℝ => (s - 0) ^ (m + 1)) ((m + 1 : ℕ) * t ^ m) t := by
          simpa using hasDerivAt_pow (m + 1) t
        have hs := hp.smul h4.differentiableAt.hasDerivAt
        rw [sub_zero] at hs
        exact hd.unique (hs.congr_of_eventuallyEq h3)
      have e3 : deriv H t - deriv H' t =
          t⁻¹ • (C * (H t - H' t) - (H t - H' t) * C) + R t * (H t - H' t) := by
        rw [h1, h2, mul_sub, sub_mul, mul_sub, smul_sub, smul_sub, smul_sub, smul_sub, smul_sub]
        abel
      rw [e1, e2, mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul,
        pow_succ' t m, inv_mul_cancel_left₀ ht0] at e3
      have e4 : t ^ m • ((m + 1) • g t + t • deriv g t - (C * g t - g t * C) - t • (R t * g t)) =
          0 := by
        rw [← sub_eq_zero] at e3
        rw [← e3, ← Nat.cast_smul_eq_nsmul ℝ]
        module
      exact (smul_eq_zero.1 e4).resolve_left (pow_ne_zero m ht0)
    have hcont : Tendsto (fun t : ℝ => n • g t + t • deriv g t - (C * g t - g t * C) -
        t • (R t * g t)) (𝓝[>] 0) (𝓝 (n • g 0 + (0 : ℝ) • deriv g 0 - (C * g 0 - g 0 * C) -
          (0 : ℝ) • (R 0 * g 0))) := by
      have hg' : ContinuousAt (deriv g) 0 := hg.deriv.continuousAt
      have hgc : ContinuousAt g 0 := hg.continuousAt
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact ((((hgc.const_smul n).add (continuousAt_id.smul hg')).sub
        ((continuousAt_const.mul hgc).sub (hgc.mul continuousAt_const))).sub
          (continuousAt_id.smul (hR.mul hgc)))
    have h0 := tendsto_nhds_unique_of_eventuallyEq hcont tendsto_const_nhds hlim
    rw [zero_smul, zero_smul, add_zero, sub_zero] at h0
    exact hg0 ((hC n hn).1 (by simpa using h0))
  filter_upwards [Ioo_mem_nhdsGT hr, Ioo_mem_nhdsGT hr', nhdsWithin_le_nhds hzero] with t ht ht' h0
  rw [(h t ht).1, (h' t ht').1, sub_eq_zero.1 h0]

open Filter Topology in
/-- The first coefficient `h` of the analytic part of a solution in normal form satisfies
`h - (C h - h C) = R 0`. -/
theorem exists_firstCoefficient {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {C : A} {R Y : ℝ → A} (hR : ContinuousAt R 0) (hY : IsNormalFormSolution C R Y) :
    ∃ h : A, h - (C * h - h * C) = R 0 := by
  obtain ⟨H, hH, hH0, r, hr, h⟩ := hY
  refine ⟨deriv H 0, ?_⟩
  have h1 : Tendsto (fun t : ℝ => t⁻¹ • (H t - 1)) (𝓝[>] 0) (𝓝 (deriv H 0)) := by
    simpa [hH0] using hH.differentiableAt.hasDerivAt.tendsto_slope_zero_right
  have h2 : Tendsto (fun t : ℝ => R t * H t) (𝓝[>] 0) (𝓝 (R 0 * H 0)) :=
    (hR.mul hH.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have h3 := ((h1.const_mul C).sub (h1.mul_const C)).add h2
  have h4 : Tendsto (deriv H) (𝓝[>] 0) (𝓝 (deriv H 0)) :=
    hH.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h5 := tendsto_nhds_unique_of_eventuallyEq h4 h3 (by
    filter_upwards [hasDerivAt_analyticPart hH hr h] with t ht
    rw [ht, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← smul_sub]
    simp)
  rw [hH0, mul_one] at h5
  rw [sub_eq_iff_eq_add', ← h5]

/-- Example: on the real line `Y' = (c / t + a) Y` has the normal form solution `e ^ (a t) t ^ c`,
for every `c`. -/
theorem isNormalFormSolution_line (a c : ℝ) :
    IsNormalFormSolution c (fun _ => a) fun t => Real.exp (a * t) * t ^ c := by
  refine ⟨fun t => Real.exp (a * t), by fun_prop, by simp, 1, one_pos, fun t ht => ⟨?_, ?_⟩⟩
  · change Real.exp (a * t) * t ^ c = Real.exp (a * t) * NormedSpace.exp (Real.log t • c)
    rw [Real.rpow_def_of_pos ht.1, Real.exp_eq_exp_ℝ, smul_eq_mul]
  · have h1 := ((hasDerivAt_id' t).const_mul a).exp.mul
      (Real.hasDerivAt_rpow_const (p := c) (.inl ht.1.ne'))
    refine h1.congr_deriv ?_
    rw [Real.rpow_sub_one ht.1.ne', smul_eq_mul]
    field_simp
    ring

/-- Non-example: the constant `2` solves `Y' = 0`, but it is not in normal form, the analytic part
having to be `1` at the origin. -/
theorem not_isNormalFormSolution_two : ¬ IsNormalFormSolution (0 : ℝ) (fun _ => 0) fun _ => 2 := by
  rintro ⟨H, hH, hH0, r, hr, h⟩
  have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), H t = 2 := by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    simpa using (h t ht).1.symm
  have := tendsto_nhds_unique_of_eventuallyEq
    (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds h2
  rw [hH0] at this
  norm_num at this

open scoped Matrix.Norms.Operator in
/-- Example with matrices that do not commute: for the residue `diag (1/2, 0)` the equation
`Y' = (C / t + E₀₁) Y` has the normal form solution with the columns `(√t, 0)` and `(2 t, 1)`. -/
theorem isNormalFormSolution_matrix :
    IsNormalFormSolution (Matrix.diagonal ![1 / 2, 0]) (fun _ => !![0, 1; 0, 0])
      fun t => !![√t, 2 * t; 0, 1] := by
  refine ⟨fun t => 1 + t • !![0, 2; 0, 0], by fun_prop, by simp, 1, one_pos, fun t ht => ⟨?_, ?_⟩⟩
  · have hexp : NormedSpace.exp (Real.log t • Matrix.diagonal ![(1 / 2 : ℝ), 0]) =
        Matrix.diagonal ![√t, 1] := by
      rw [← Matrix.diagonal_smul]
      refine (Matrix.exp_diagonal (𝔸 := ℝ) (Real.log t • ![1 / 2, 0])).trans ?_
      congr 1
      funext i
      rw [Pi.coe_exp]
      fin_cases i
      · simp [← Real.exp_eq_exp_ℝ, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht.1]
      · simp
    refine Eq.trans ?_ (congrArg (fun E => (1 + t • !![(0 : ℝ), 2; 0, 0]) * E) hexp.symm)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm]
  · have h1 : HasDerivAt (fun t : ℝ => √t • !![(1 : ℝ), 0; 0, 0] + t • !![0, 2; 0, 0] + !![0, 0; 0, 1])
      ((1 / (2 * √t)) • !![(1 : ℝ), 0; 0, 0] + (1 : ℝ) • !![0, 2; 0, 0]) t :=
      (((Real.hasDerivAt_sqrt ht.1.ne').smul_const _).add ((hasDerivAt_id t).smul_const _)).add_const _
    refine (h1.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_comm]
    · have h0 : t ≠ 0 := ht.1.ne'
      have h2 : √t ≠ 0 := (Real.sqrt_pos.2 ht.1).ne'
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply]
      · field_simp
        exact (Real.sq_sqrt ht.1.le).symm
      · field_simp
        norm_num

open scoped Matrix.Norms.Operator in
/-- Non-example: for the resonant residue `diag (1, 0)` the equation `Y' = (C / t + E₀₁) Y` has no
solution in normal form (its solutions contain `t log t`). -/
theorem not_isNormalFormSolution_resonant (Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    ¬ IsNormalFormSolution (Matrix.diagonal ![1, 0]) (fun _ => !![0, 1; 0, 0]) Y := by
  intro hY
  obtain ⟨h, hh⟩ := exists_firstCoefficient continuousAt_const hY
  have := congrFun (congrFun hh 0) 1
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at this

end SimplePoleSanity
end Published3
