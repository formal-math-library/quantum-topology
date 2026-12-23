/-
Tests for the formal adjoint of a differential operator in local coordinates.
-/
import Canon.Published.DifferentialOperator.FormalAdjoint
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The formal adjoint of a differential operator: tests

* `integral_inner_formalAdjoint`: the defining identity `∫ ⟪P u, w⟫ ρ = ∫ ⟪u, Pᵗ w⟫ ρ`.
* `eq_formalAdjoint`: no other continuous function satisfies it.
* `formalAdjoint_firstOrder`: the coefficients of the formal adjoint of an operator of first order.
* Examples on the line: `x d/dx`, `d/dx` for the measure `eˣ dx`, `d²/dx²`, and the multiplication
  by `i`.
-/

namespace Published.DifferentialOperator

open scoped InnerProduct InnerProductSpace ContDiff
open MeasureTheory

set_option maxSynthPendingDepth 3

variable {𝕜 E F G ι : Type*} [RCLike 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G]

/-! ### Iterated derivatives -/

section Derivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_fderiv_apply {g : E → F} (hg : ContDiff ℝ ∞ g) (a : E) :
    ContDiff ℝ ∞ fun y => fderiv ℝ g y a :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

theorem contDiff_iteratedFDeriv_apply {g : E → F} (hg : ContDiff ℝ ∞ g) {n : ℕ} (m : Fin n → E) :
    ContDiff ℝ ∞ fun y => iteratedFDeriv ℝ n g y m := by
  have h : ContDiff ℝ ∞ (iteratedFDeriv ℝ n g) := hg.iteratedFDeriv_right (m := ∞) (by norm_cast)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F m).contDiff.comp h

theorem iteratedFDeriv_succ_apply {g : E → F} (hg : ContDiff ℝ ∞ g) {n : ℕ} (m : Fin (n + 1) → E)
    (x : E) : iteratedFDeriv ℝ (n + 1) g x m =
      fderiv ℝ (fun y => iteratedFDeriv ℝ n g y (Fin.tail m)) x (m 0) := by
  have h : ContDiff ℝ ∞ (iteratedFDeriv ℝ n g) := hg.iteratedFDeriv_right (m := ∞) (by norm_cast)
  exact (h.differentiable (by simp) x).iteratedFDeriv_succ_apply_left'

/-- The order of the derivatives does not matter. -/
theorem fderiv_iteratedFDeriv_apply {n : ℕ} : ∀ {g : E → F} (_ : ContDiff ℝ ∞ g) (m : Fin n → E)
    (a x : E), fderiv ℝ (fun y => iteratedFDeriv ℝ n g y m) x a =
      iteratedFDeriv ℝ n (fun y => fderiv ℝ g y a) x m := by
  induction n with
  | zero => intro g hg m a x; simp
  | succ n ih =>
    intro g hg m a x
    have h := contDiff_iteratedFDeriv_apply hg (Fin.tail m)
    have hs (b c : E) :
        fderiv ℝ (fun y => fderiv ℝ (fun z => iteratedFDeriv ℝ n g z (Fin.tail m)) y b) x c =
          fderiv ℝ (fderiv ℝ fun z => iteratedFDeriv ℝ n g z (Fin.tail m)) x c b := by
      rw [fderiv_clm_apply ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
        (differentiableAt_const _)]
      simp
    simp only [iteratedFDeriv_succ_apply hg, iteratedFDeriv_succ_apply (contDiff_fderiv_apply hg a),
      ← ih hg, hs]
    exact (h.contDiffAt.isSymmSndFDerivAt (by simpa using ENat.LEInfty.out)).eq _ _

end Derivatives

/-! ### Integration by parts -/

/-- The integral of a derivative of a function of compact support vanishes. -/
theorem integral_fderiv_eq_zero [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {φ : E → 𝕜} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (v : E) : ∫ x, fderiv ℝ φ x v ∂μ = 0 := by
  have hd : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ φ x v := hc.fderiv_apply ℝ v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (𝕜 := 𝕜) (f := φ)
    (g := fun _ => 1) (v := v) (by simpa using hd.integrable_of_hasCompactSupport hdc)
    (by simp) (by simpa using hφ.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => differentiableAt_const _)
  simpa using h

omit [CompleteSpace F] [IsScalarTower ℝ 𝕜 F] in
/-- Integration by parts for an inner product. -/
theorem integral_inner_fderiv [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f g : E → F} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (v : E) :
    ∫ x, ⟪fderiv ℝ f x v, g x⟫_𝕜 ∂μ = -∫ x, ⟪f x, fderiv ℝ g x v⟫_𝕜 ∂μ := by
  have hd {h : E → F} (hh : ContDiff ℝ ∞ h) : Continuous fun x => fderiv ℝ h x v :=
    (contDiff_fderiv_apply hh v).continuous
  have h1 : Integrable (fun x => ⟪f x, fderiv ℝ g x v⟫_𝕜) μ :=
    (hf.continuous.inner (hd hg)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hfc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have h2 : Integrable (fun x => ⟪fderiv ℝ f x v, g x⟫_𝕜) μ :=
    ((hd hf).inner hg.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hfc.fderiv_apply ℝ v) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ f x v) hx, inner_zero_left])
  have hφ : ContDiff ℝ 1 fun x => ⟪f x, g x⟫_𝕜 := (hf.inner 𝕜 hg).of_le (by simp)
  have h := integral_fderiv_eq_zero (μ := μ) hφ
    (HasCompactSupport.intro hfc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) v
  simp only [fderiv_inner_apply 𝕜 (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
    at h
  rw [integral_add h1 h2] at h
  exact eq_neg_of_add_eq_zero_right h

omit [CompleteSpace F] [IsScalarTower ℝ 𝕜 F] in
/-- Integration by parts for derivatives of any order. -/
theorem integral_inner_iteratedFDeriv [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {n : ℕ} : ∀ {g : E → F} (_ : ContDiff ℝ ∞ g) (m : Fin n → E),
    ∫ x, ⟪iteratedFDeriv ℝ n f x m, g x⟫_𝕜 ∂μ =
      (-1) ^ n * ∫ x, ⟪f x, iteratedFDeriv ℝ n g x m⟫_𝕜 ∂μ := by
  induction n with
  | zero => intro g _ m; simp
  | succ n ih =>
    intro g hg m
    have hc : HasCompactSupport fun x => iteratedFDeriv ℝ n f x (Fin.tail m) :=
      (hfc.iteratedFDeriv (𝕜 := ℝ) n).comp_left (g := fun A : E [×n]→L[ℝ] F => A (Fin.tail m)) rfl
    simp only [iteratedFDeriv_succ_apply hf, iteratedFDeriv_succ_apply hg]
    rw [integral_inner_fderiv (contDiff_iteratedFDeriv_apply hf _) hc hg,
      ih (contDiff_fderiv_apply hg (m 0)), pow_succ]
    simp only [fderiv_iteratedFDeriv_apply hg]
    ring

/-! ### The formal adjoint -/

variable {v : ι → List E} {ρ : E → ℝ} {a : ι → E → F →L[𝕜] G}

/-- Real multiples are multiples by the same number of `𝕜`. -/
theorem real_smul_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F]
    [IsScalarTower ℝ 𝕜 F] (r : ℝ) (y : F) : r • y = (r : 𝕜) • y := by
  rw [← smul_one_smul 𝕜 r y, RCLike.real_smul_eq_coe_mul, mul_one]

variable (𝕜 F G) in
/-- The adjoint of linear maps, as a linear map over the real numbers. -/
noncomputable def adjointL : (F →L[𝕜] G) →L[ℝ] (G →L[𝕜] F) where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add _
  map_smul' r A := ContinuousLinearMap.ext fun y => ext_inner_left 𝕜 fun z => by
    simp only [ContinuousLinearMap.adjoint_inner_right, smul_apply, real_smul_eq (𝕜 := 𝕜),
      inner_smul_left, inner_smul_right, RingHom.id_apply, RCLike.conj_ofReal]
  cont := ContinuousLinearMap.adjoint.continuous

theorem contDiff_smul_adjoint_apply {w : E → G} {a : E → F →L[𝕜] G} (hρ : ContDiff ℝ ∞ ρ)
    (ha : ContDiff ℝ ∞ a) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ fun y => ρ y • ((a y)†) (w y) := by
  let R : (G →L[𝕜] F) →L[ℝ] (G →L[ℝ] F) := ContinuousLinearMap.restrictScalarsL 𝕜 G F ℝ ℝ
  exact hρ.smul (((R ∘L adjointL 𝕜 F G).contDiff.comp ha).clm_apply hw)

/-- **The defining identity of the formal adjoint.** -/
theorem integral_inner_formalAdjoint [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → F} {w : E → G} (hρ : ∀ x, ρ x ≠ 0)
    (hρ' : ContDiff ℝ ∞ ρ) (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) (hw : ContDiff ℝ ∞ w) :
    ∫ x, (ρ x : 𝕜) * ⟪∑ i, a i x (iteratedFDeriv ℝ (v i).length u x (v i).get), w x⟫_𝕜 ∂μ =
      ∫ x, (ρ x : 𝕜) * ⟪u x, formalAdjoint ρ v a w x⟫_𝕜 ∂μ := by
  have hW (i : ι) := contDiff_smul_adjoint_apply hρ' (ha i) hw
  have h1 (x : E) : (ρ x : 𝕜) * ⟪∑ i, a i x (iteratedFDeriv ℝ (v i).length u x (v i).get), w x⟫_𝕜 =
      ∑ i, ⟪iteratedFDeriv ℝ (v i).length u x (v i).get, ρ x • ((a i x)†) (w x)⟫_𝕜 := by
    simp only [sum_inner, Finset.mul_sum, real_smul_eq (𝕜 := 𝕜), inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
  have h2 (x : E) : (ρ x : 𝕜) * ⟪u x, formalAdjoint ρ v a w x⟫_𝕜 =
      ∑ i, (-1) ^ (v i).length *
        ⟪u x, iteratedFDeriv ℝ (v i).length (fun y => ρ y • ((a i y)†) (w y)) x (v i).get⟫_𝕜 := by
    have hx : (ρ x : 𝕜) ≠ 0 := by exact_mod_cast hρ x
    simp only [formalAdjoint, real_smul_eq (𝕜 := 𝕜), inner_smul_right, inner_sum, Finset.mul_sum]
    simp [hx]
  simp only [h1, h2]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_inner_iteratedFDeriv hu huc (hW i), integral_const_mul]
  · exact fun i _ => (continuous_const.mul (hu.continuous.inner
      (contDiff_iteratedFDeriv_apply (hW i) (v i).get).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro huc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  · exact fun i _ => ((contDiff_iteratedFDeriv_apply hu (v i).get).continuous.inner
      (hW i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (huc.iteratedFDeriv (𝕜 := ℝ) (v i).length) fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])

/-- The formal adjoint of a smooth function is continuous. -/
theorem continuous_formalAdjoint {w : E → G} (hρ : ∀ x, ρ x ≠ 0) (hρ' : ContDiff ℝ ∞ ρ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hw : ContDiff ℝ ∞ w) :
    Continuous (formalAdjoint ρ v a w) := by
  have hW (i : ι) := contDiff_smul_adjoint_apply hρ' (ha i) hw
  exact (hρ'.continuous.inv₀ hρ).smul (continuous_finsetSum _ fun i _ => continuous_const.smul
    (contDiff_iteratedFDeriv_apply (hW i) (v i).get).continuous)

/-- **The defining identity determines the formal adjoint.** -/
theorem eq_formalAdjoint [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (hρ : ∀ x, ρ x ≠ 0) (hρ' : ContDiff ℝ ∞ ρ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) {w : E → G} (hw : ContDiff ℝ ∞ w) {q : E → F}
    (hq : Continuous q)
    (h : ∀ u : E → F, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∫ x, (ρ x : 𝕜) * ⟪∑ i, a i x (iteratedFDeriv ℝ (v i).length u x (v i).get), w x⟫_𝕜 ∂μ =
        ∫ x, (ρ x : 𝕜) * ⟪u x, q x⟫_𝕜 ∂μ) : q = formalAdjoint ρ v a w := by
  have hq₀ := continuous_formalAdjoint (v := v) hρ hρ' ha hw
  have hρc : Continuous fun x => (ρ x : 𝕜) := RCLike.continuous_ofReal.comp hρ'.continuous
  have key (f : F) (x : E) : (ρ x : 𝕜) * ⟪f, q x - formalAdjoint ρ v a w x⟫_𝕜 = 0 := by
    have hcont : Continuous fun x => (ρ x : 𝕜) * ⟪f, q x - formalAdjoint ρ v a w x⟫_𝕜 :=
      hρc.mul (continuous_const.inner (hq.sub hq₀))
    have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ) hcont.locallyIntegrable
      fun φ hφ hφc => ?_
    · exact congrFun ((hcont.ae_eq_iff_eq μ continuous_const).1 h0) x
    · have hu : ContDiff ℝ ∞ fun x => φ x • f := hφ.smul contDiff_const
      have h1 := h _ hu hφc.smul_right
      rw [integral_inner_formalAdjoint hρ hρ' ha hu hφc.smul_right hw] at h1
      have hi {d : E → F} (hd : Continuous d) :
          Integrable (fun x => φ x • ((ρ x : 𝕜) * ⟪f, d x⟫_𝕜)) μ :=
        Continuous.integrable_of_hasCompactSupport (hφ.continuous.smul (hρc.mul
          (continuous_const.inner hd))) hφc.smul_right
      have h2 (d : F) (x : E) : (ρ x : 𝕜) * ⟪φ x • f, d⟫_𝕜 = φ x • ((ρ x : 𝕜) * ⟪f, d⟫_𝕜) := by
        simp only [real_smul_eq (𝕜 := 𝕜) (φ x) f, inner_smul_left, RCLike.conj_ofReal,
          RCLike.real_smul_eq_coe_mul]
        ring
      simp only [h2] at h1
      simp only [inner_sub_right, mul_sub, smul_sub]
      rw [integral_sub (hi hq) (hi hq₀), h1, sub_self]
  funext x
  have := key (q x - formalAdjoint ρ v a w x) x
  simpa [hρ x, sub_eq_zero] using this

omit [CompleteSpace F] [CompleteSpace G] in
/-- The product rule for a linear map applied to a vector. -/
theorem fderiv_clm_apply' {A : E → F →L[𝕜] G} {u : E → F} {x : E}
    (hA : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ u x) (v : E) :
    fderiv ℝ (fun y => A y (u y)) x v = fderiv ℝ A x v (u x) + A x (fderiv ℝ u x v) := by
  let R : (F →L[𝕜] G) →L[ℝ] (F →L[ℝ] G) := ContinuousLinearMap.restrictScalarsL 𝕜 F G ℝ ℝ
  have h1 : HasFDerivAt (fun y => R (A y)) (R ∘L fderiv ℝ A x) x :=
    R.hasFDerivAt.comp x hA.hasFDerivAt
  have h2 := h1.clm_apply hu.hasFDerivAt
  have h3 : (fun y => R (A y) (u y)) = fun y => A y (u y) := rfl
  rw [h3] at h2
  rw [h2.fderiv]
  simp [R, add_comm]

/-- **Operators of first order.** The formal adjoint of `∑ i, a i ∂_{v i} + b` is
`-∑ i, (a i)† ∂_{v i} + c`, with the coefficient `c = b† - ρ⁻¹ ∑ i, (∂_{v i} (ρ a i))†`. -/
theorem formalAdjoint_firstOrder (v : ι → E) (b : E → F →L[𝕜] G) {w : E → G} {x : E}
    (hρ : ρ x ≠ 0) (hρ' : DifferentiableAt ℝ ρ x) (ha : ∀ i, DifferentiableAt ℝ (a i) x)
    (hw : DifferentiableAt ℝ w x) :
    formalAdjoint ρ (fun j : Option ι => j.elim [] fun i => [v i]) (fun j => j.elim b a) w x =
      -∑ i, ((a i x)†) (fderiv ℝ w x (v i)) +
        ((b x)† - (ρ x)⁻¹ • ∑ i, (fderiv ℝ (fun y => ρ y • a i y) x (v i))†) (w x) := by
  have h (i : ι) : fderiv ℝ (fun y => ρ y • ((a i y)†) (w y)) x (v i) =
      ((fderiv ℝ (fun y => ρ y • a i y) x (v i))†) (w x) +
        ρ x • ((a i x)†) (fderiv ℝ w x (v i)) := by
    have hd : HasFDerivAt (fun y => adjointL 𝕜 F G (ρ y • a i y))
        (adjointL 𝕜 F G ∘L fderiv ℝ (fun y => ρ y • a i y) x) x :=
      (adjointL 𝕜 F G).hasFDerivAt.comp x (hρ'.fun_smul (ha i)).hasFDerivAt
    have h1 := fderiv_clm_apply' hd.differentiableAt hw (v i)
    rw [hd.fderiv] at h1
    simp only [map_smul] at h1
    exact h1
  have h0 : iteratedFDeriv ℝ 0 (fun y => ρ y • ((b y)†) (w y)) x [].get =
      ρ x • ((b x)†) (w x) := iteratedFDeriv_zero_apply _
  have h1 (i : ι) : iteratedFDeriv ℝ 1 (fun y => ρ y • ((a i y)†) (w y)) x [v i].get =
      fderiv ℝ (fun y => ρ y • ((a i y)†) (w y)) x (v i) := iteratedFDeriv_one_apply _
  rw [formalAdjoint, Fintype.sum_option]
  refine (congrArg ((ρ x)⁻¹ • ·) (congrArg₂ (· + ·) (congrArg _ h0)
    (Finset.sum_congr rfl fun i _ => congrArg _ ((h1 i).trans (h i))))).trans ?_
  simp only [Option.elim, List.length_nil, List.length_cons, zero_add, pow_zero, pow_one, one_smul,
    neg_smul, Finset.sum_neg_distrib, Finset.sum_add_distrib, sub_apply, smul_apply, sum_apply,
    smul_add, smul_neg, ← Finset.smul_sum, inv_smul_smul₀ hρ]
  abel

/-! ### Examples on the line -/

/-- The formal adjoint of `x d/dx` is `-x d/dx - 1`. -/
theorem formalAdjoint_mul_deriv {w : ℝ → ℝ} {x : ℝ} (hw : DifferentiableAt ℝ w x) :
    formalAdjoint (fun _ => 1) (fun _ : Unit => [(1 : ℝ)])
      (fun _ y => y • ContinuousLinearMap.id ℝ ℝ) w x = -x * deriv w x - w x := by
  have h : deriv (fun y => y * w y) x = 1 * w x + x * deriv w x :=
    ((hasDerivAt_id x).mul hw.hasDerivAt).deriv
  simp [formalAdjoint, ContinuousLinearMap.adjoint_id, h]
  ring

/-- For the measure `eˣ dx` the formal adjoint of `d/dx` is `-d/dx - 1`. -/
theorem formalAdjoint_exp {w : ℝ → ℝ} {x : ℝ} (hw : DifferentiableAt ℝ w x) :
    formalAdjoint Real.exp (fun _ : Unit => [(1 : ℝ)])
      (fun _ _ => ContinuousLinearMap.id ℝ ℝ) w x = -deriv w x - w x := by
  have h : deriv (fun y => Real.exp y * w y) x = Real.exp x * w x + Real.exp x * deriv w x :=
    ((Real.hasDerivAt_exp x).mul hw.hasDerivAt).deriv
  simp [formalAdjoint, ContinuousLinearMap.adjoint_id, h]
  field_simp
  ring

/-- The operator `d²/dx²` is its own formal adjoint. -/
theorem formalAdjoint_deriv_deriv (w : ℝ → ℝ) (x : ℝ) :
    formalAdjoint (fun _ => 1) (fun _ : Unit => [(1 : ℝ), 1])
      (fun _ _ => ContinuousLinearMap.id ℝ ℝ) w x = deriv (deriv w) x := by
  have h : [(1 : ℝ), 1].get = fun _ => 1 := by
    funext i
    fin_cases i <;> rfl
  simp [formalAdjoint, ContinuousLinearMap.adjoint_id, h, ← iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_succ]

/-- The formal adjoint of the multiplication by `i` is the multiplication by `-i`. -/
theorem formalAdjoint_I (w : ℝ → ℂ) (x : ℝ) :
    formalAdjoint (fun _ => 1) (fun _ : Unit => [])
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℂ ℂ) w x = -Complex.I * w x := by
  simp [formalAdjoint, map_smulₛₗ, ContinuousLinearMap.adjoint_id]

end Published.DifferentialOperator
