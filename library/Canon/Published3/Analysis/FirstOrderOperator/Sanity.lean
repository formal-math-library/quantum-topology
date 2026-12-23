/-
Tests for first-order operators, operators with a pole at the boundary and formal adjoints.
-/
import Canon.Gauge.NahmPole.UniformlyDegenerate
import Canon.Published3.Analysis.FirstOrderOperator
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tests for first-order operators

* The Euler operator on the powers of a variable, and the Cauchy–Riemann operator, whose zeros are
  the functions with a complex derivative.
* An operator with a pole at the boundary: `y` times it is the uniformly degenerate operator of the
  library, it is homogeneous under dilations for constant coefficients, and on powers of `y` it is
  the indicial family.
* The defining identity `∫ ⟪L u, w⟫ = ∫ ⟪u, L* w⟫` of the formal adjoint, for `u` with compact
  support in an open set, and its uniqueness.
* The formal adjoint of `∂_y + B`, with `B` formally self-adjoint, is `-∂_y + B`, and that of
  `x d/dx` is `-x d/dx - 1`.
-/

noncomputable section

namespace Published3.FirstOrderOperatorSanity

open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-! ### Operators -/

/-- **The Euler operator** `x d/dx` multiplies a power of `x` by its exponent. -/
theorem firstOrderOperator_euler (n : ℕ) (x : ℝ) :
    firstOrderOperator (ι := Fin 1) (fun _ => (1 : ℝ)) (fun _ z => z • ContinuousLinearMap.id ℝ ℝ) 0
      (fun z => z ^ n) x = n * x ^ n := by
  cases n with
  | zero => simp [firstOrderOperator]
  | succ n =>
    simp [firstOrderOperator]
    ring

/-- **The Cauchy–Riemann operator** `∂_x + i ∂_y` on the complex plane vanishes just where the
function has a complex derivative. -/
theorem firstOrderOperator_cauchyRiemann {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    firstOrderOperator ![1, Complex.I] ![fun _ => ContinuousLinearMap.id ℝ ℂ,
      fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ] 0 f z = 0 ↔ DifferentiableAt ℂ f z := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  have h : firstOrderOperator ![1, Complex.I] ![fun _ => ContinuousLinearMap.id ℝ ℂ,
      fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ] 0 f z =
      fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I := by
    simp [firstOrderOperator]
  rw [h, smul_eq_mul]
  exact ⟨fun h => ⟨hf, by
      linear_combination -Complex.I * h + fderiv ℝ f z Complex.I * Complex.I_mul_I⟩,
    fun h => by linear_combination Complex.I * h.2 + fderiv ℝ f z 1 * Complex.I_mul_I⟩

/-! ### Operators with a pole -/

section Pole

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **`y L` is uniformly degenerate**: each derivative comes with a factor `y`, and the coefficients
are the given ones. -/
theorem smul_edgeOperator {y : E → ℝ} (v : ι → E) (A : ι → E → V →L[ℝ] F) (B : E → V →L[ℝ] F)
    (u : E → V) {x : E} (hx : 0 < y x) :
    y x • edgeOperator y v A B u x = ∑ i, A i x (y x • fderiv ℝ u x (v i)) + B x (u x) := by
  simp only [edgeOperator, firstOrderOperator, smul_add, Finset.smul_sum, map_smul, smul_apply,
    smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

/-- **The library's elliptic uniformly degenerate operators** on a four-manifold with boundary are,
in the coordinates of a chart, `y` times an operator with a pole whose leading coefficients are
smooth up to the boundary and have an invertible symbol, and whose other coefficient is smooth
inside and continuous up to the boundary. -/
theorem isEllipticUniformlyDegenerateOn_iff {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (modelWithCornersEuclideanHalfSpace 4) ∞ W]
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanHalfSpace 4) ∞ W)
    (L : (KapustinWitten.Coord → V) → KapustinWitten.Coord → F) :
    KapustinWitten.IsEllipticUniformlyDegenerateOn φ L ↔
      ∃ (A : Fin 4 → KapustinWitten.Coord → V →L[ℝ] F) (B : KapustinWitten.Coord → V →L[ℝ] F),
        (∀ μ, ContDiffOn ℝ ∞ (A μ) (KapustinWitten.domain φ)) ∧
        ContinuousOn B (KapustinWitten.domain φ) ∧
        ContDiffOn ℝ ∞ B (KapustinWitten.domain φ ∩ {z : KapustinWitten.Coord | 0 < z 3}) ∧
        (∀ u : KapustinWitten.Coord → V, ∀ z ∈ KapustinWitten.domain φ, 0 < z 3 →
          DifferentiableAt ℝ u z →
            L u z = z 3 • edgeOperator (fun w => w 3) (fun μ => Pi.single μ 1) A B u z) ∧
        ∀ z ∈ KapustinWitten.domain φ, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 →
          Function.Bijective fun p => ∑ μ, ξ μ • A μ z p := by
  refine ⟨fun ⟨_, A, B, hA, hB, hB', hL, hs⟩ =>
      ⟨A, B, hA, contDiffOn_zero.1 hB, hB', fun u z hz h3 hu => ?_, hs⟩,
    fun ⟨A, B, hA, hB, hB', hL, hs⟩ =>
      ⟨hφ, A, B, hA, contDiffOn_zero.2 hB, hB', fun u z hz h3 hu => ?_, hs⟩⟩
  · rw [hL u z hz h3 hu, smul_edgeOperator (y := fun w : KapustinWitten.Coord => w 3) _ A B u h3]
  · rw [hL u z hz h3 hu, smul_edgeOperator (y := fun w : KapustinWitten.Coord => w 3) _ A B u h3]

/-- **Dilations** multiply an operator with constant coefficients by their factor: the pole has the
same order as a derivative. -/
theorem edgeOperator_dilate (y : E →L[ℝ] ℝ) (v : ι → E) (A : ι → V →L[ℝ] F) (B : V →L[ℝ] F)
    (u : E → V) {c : ℝ} (hc : 0 < c) (x : E) :
    edgeOperator y v (fun i _ => A i) (fun _ => B) (fun z => u (c • z)) x =
      c • edgeOperator y v (fun i _ => A i) (fun _ => B) u (c • x) := by
  simp only [edgeOperator, firstOrderOperator, fderiv_comp_smul, smul_apply, map_smul, smul_add,
    Finset.smul_sum, smul_eq_mul, smul_smul, mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- **The indicial family**: on `y ^ r` times a fixed vector, an operator whose first coefficient
belongs to the normal direction and the others to directions along the boundary is the linear
polynomial `r A + B` of the exponent, times `y ^ (r - 1)`. -/
theorem edgeOperator_rpow (y : E →L[ℝ] ℝ) {n : ℕ} {v : Fin (n + 1) → E} (h0 : y (v 0) = 1)
    (hv : ∀ i : Fin n, y (v i.succ) = 0) (A : Fin (n + 1) → E → V →L[ℝ] F) (B : E → V →L[ℝ] F)
    (r : ℝ) (p : V) {x : E} (hx : 0 < y x) :
    edgeOperator y v A B (fun z => y z ^ r • p) x =
      y x ^ (r - 1) • (r • A 0 x p + B x p) := by
  have hd : HasFDerivAt (fun z : E => y z ^ r • p) (((r * y x ^ (r - 1)) • y).smulRight p) x := by
    have h := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).comp_hasFDerivAt x
      (y.hasFDerivAt (x := x))
    exact h.smul_const p
  rw [edgeOperator, firstOrderOperator, hd.fderiv, Fin.sum_univ_succ]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, h0, hv, smul_eq_mul, mul_one,
    mul_zero, zero_smul, map_zero, Finset.sum_const_zero, add_zero, map_smul, smul_add, smul_smul]
  rw [Real.rpow_sub_one hx.ne', mul_comm r, div_eq_mul_inv]

/-- A value: `L = 3 ∂_s + 5 / s` on the half-line sends `s ^ 2` to `11 s`. -/
theorem edgeOperator_value {s : ℝ} (hs : 0 < s) :
    edgeOperator (ι := Fin 1) (fun s : ℝ => s) (fun _ => 1)
      (fun _ _ => (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (fun _ => (5 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (fun s => s ^ 2) s = 11 * s := by
  simp only [edgeOperator, firstOrderOperator, Fin.sum_univ_one]
  simp
  field_simp
  ring

end Pole

/-! ### Formal adjoints -/

section Adjoint

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace V] [CompleteSpace F] in
/-- The derivative of a fixed operator applied to a function. -/
theorem fderiv_apply_const (T : V →L[ℝ] F) {w : E → V} {x : E} (hw : DifferentiableAt ℝ w x)
    (e : E) : fderiv ℝ (fun z => T (w z)) x e = T (fderiv ℝ w x e) := by
  have := (T.hasFDerivAt.comp x hw.hasFDerivAt).fderiv
  simp only [Function.comp_def] at this
  rw [this]
  rfl

/-- **An operator `∂_y + B` with `B` formally self-adjoint**: for `B = ∑ S i ∂_{v i} + M` over the
other directions, with constant skew-adjoint `S i` and self-adjoint `M`, the formal adjoint is
`-∂_y + B`. -/
theorem formalAdjoint_normal_add_selfAdjoint {n : ℕ} (v : Fin (n + 1) → E)
    {S : Fin (n + 1) → V →L[ℝ] V} (h0 : S 0 = ContinuousLinearMap.id ℝ V)
    (hS : ∀ i : Fin n, (S i.succ).adjoint = -S i.succ) {M : E → V →L[ℝ] V}
    (hM : ∀ x, (M x).adjoint = M x) {w : E → V} {x : E} (hw : DifferentiableAt ℝ w x) :
    formalAdjoint v (fun i _ => S i) M w x = -fderiv ℝ w x (v 0) +
      firstOrderOperator (fun i : Fin n => v i.succ) (fun i _ => S i.succ) M w x := by
  have h1 : (ContinuousLinearMap.id ℝ V).adjoint = ContinuousLinearMap.id ℝ V :=
    ContinuousLinearMap.adjoint_id
  rw [formalAdjoint, firstOrderOperator, hM, Fin.sum_univ_succ]
  simp only [fderiv_apply_const _ hw]
  simp only [h0, hS, h1, neg_apply, Finset.sum_neg_distrib, ContinuousLinearMap.id_apply]
  abel

/-- **The formal adjoint of the formal adjoint** is the operator, here for constant leading
coefficients. -/
theorem formalAdjoint_formalAdjoint (v : ι → E) (S : ι → V →L[ℝ] F) (B : E → V →L[ℝ] F) {u : E → V}
    {x : E} (hu : DifferentiableAt ℝ u x) :
    formalAdjoint v (fun i _ => -(S i).adjoint) (fun z => (B z).adjoint) u x =
      firstOrderOperator v (fun i _ => S i) B u x := by
  have h : ∀ i, fderiv ℝ (fun z => (-(S i).adjoint).adjoint (u z)) x (v i) =
      -S i (fderiv ℝ u x (v i)) := fun i => by
    rw [fderiv_apply_const _ hu, map_neg, ContinuousLinearMap.adjoint_adjoint]
    rfl
  simp only [formalAdjoint, firstOrderOperator, h, ContinuousLinearMap.adjoint_adjoint,
    Finset.sum_neg_distrib]
  abel

/-- **The formal adjoint of `x d/dx` is `-x d/dx - 1`**: the derivative of the coefficient
counts. -/
theorem formalAdjoint_euler {w : ℝ → ℝ} {x : ℝ} (hw : DifferentiableAt ℝ w x) :
    formalAdjoint (ι := Fin 1) (fun _ => (1 : ℝ)) (fun _ z => z • ContinuousLinearMap.id ℝ ℝ) 0 w
      x = -(x * deriv w x) - w x := by
  have h : HasFDerivAt (fun z : ℝ => z * w z) _ x := (hasFDerivAt_id x).mul hw.hasFDerivAt
  have e : (fun z : ℝ => (z • ContinuousLinearMap.id ℝ ℝ).adjoint (w z)) = fun z => z * w z := by
    funext z
    have : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.adjoint_id
    rw [map_smulₛₗ, this]
    simp
  rw [formalAdjoint, Fin.sum_univ_one, e, h.fderiv]
  simp
  ring

omit [NormedSpace ℝ E] in
/-- A function that is continuous on an open set and vanishes off a compact subset of it is
integrable. -/
theorem integrable_of_compact [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {W : Type*} [NormedAddCommGroup W] {U K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) {f : E → W} (hf : ContinuousOn f U) (h0 : ∀ x ∉ K, f x = 0) :
    Integrable f μ := by
  have h := (hf.mono hKU).integrableOn_compact (μ := μ) hK
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h
  by_contra hxK
  exact hx (h0 x hxK)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- **The defining identity of the formal adjoint.** -/
theorem integral_inner_formalAdjoint {U : Set E} (hU : IsOpen U) (v : ι → E)
    {A : ι → E → V →L[ℝ] F} {B : E → V →L[ℝ] F} {u : E → V} {w : E → F} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ U)
    (hA : ∀ i, ContDiffOn ℝ 1 (fun z => (A i z).adjoint (w z)) U)
    (hB : ContinuousOn (fun z => (B z).adjoint (w z)) U) :
    ∫ x, ⟪firstOrderOperator v A B u x, w x⟫ ∂μ = ∫ x, ⟪u x, formalAdjoint v A B w x⟫ ∂μ := by
  have hu0 : ∀ x ∉ tsupport u, u x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdu0 : ∀ x ∉ tsupport u, fderiv ℝ u x = 0 := fun x hx => by
    rw [(notMem_tsupport_iff_eventuallyEq.1 hx).fderiv_eq]
    simp
  have hdu : ∀ i, Continuous fun x => fderiv ℝ u x (v i) := fun i =>
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdw : ∀ i, ContinuousOn
      (fun x => fderiv ℝ (fun z => (A i z).adjoint (w z)) x (v i)) U := fun i =>
    ((hA i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have i1 : ∀ i, Integrable (fun x => ⟪fderiv ℝ u x (v i), (A i x).adjoint (w x)⟫) μ :=
    fun i => integrable_of_compact hc hs ((hdu i).continuousOn.inner (hA i).continuousOn)
      fun x hx => by simp [hdu0 x hx]
  have i2 : ∀ i, Integrable (fun x =>
      ⟪u x, fderiv ℝ (fun z => (A i z).adjoint (w z)) x (v i)⟫) μ := fun i =>
    integrable_of_compact hc hs (hu.continuous.continuousOn.inner (hdw i))
      fun x hx => by simp [hu0 x hx]
  have i3 : ∀ i, Integrable (fun x => ⟪u x, (A i x).adjoint (w x)⟫) μ := fun i =>
    integrable_of_compact hc hs (hu.continuous.continuousOn.inner (hA i).continuousOn)
      fun x hx => by simp [hu0 x hx]
  have i4 : Integrable (fun x => ⟪u x, (B x).adjoint (w x)⟫) μ :=
    integrable_of_compact hc hs (hu.continuous.continuousOn.inner hB)
      fun x hx => by simp [hu0 x hx]
  have parts : ∀ i, ∫ x, ⟪u x, fderiv ℝ (fun z => (A i z).adjoint (w z)) x (v i)⟫ ∂μ =
      -∫ x, ⟪fderiv ℝ u x (v i), (A i x).adjoint (w x)⟫ ∂μ := fun i =>
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := innerSL ℝ)
      (i1 i) (i2 i) (i3 i) (fun x _ => (hu.differentiable one_ne_zero) x)
      fun x hx => ((hA i).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hs hx))
  have e1 : ∀ x, ⟪firstOrderOperator v A B u x, w x⟫ =
      ∑ i, ⟪fderiv ℝ u x (v i), (A i x).adjoint (w x)⟫ + ⟪u x, (B x).adjoint (w x)⟫ :=
    fun x => by
      simp only [firstOrderOperator, inner_add_left, sum_inner,
        ContinuousLinearMap.adjoint_inner_right]
  have e2 : ∀ x, ⟪u x, formalAdjoint v A B w x⟫ = ⟪u x, (B x).adjoint (w x)⟫ -
      ∑ i, ⟪u x, fderiv ℝ (fun z => (A i z).adjoint (w z)) x (v i)⟫ := fun x => by
    rw [formalAdjoint, inner_sub_right, inner_sum]
  simp only [e1, e2]
  rw [integral_add (integrable_finsetSum _ fun i _ => i1 i) i4,
    integral_sub i4 (integrable_finsetSum _ fun i _ => i2 i),
    integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i]
  simp only [parts, Finset.sum_neg_distrib, sub_neg_eq_add]
  exact add_comm _ _

/-- **Uniqueness**: a continuous function with the defining property is the formal adjoint. -/
theorem eqOn_formalAdjoint {U : Set E} (hU : IsOpen U) (v : ι → E) {A : ι → E → V →L[ℝ] F}
    {B : E → V →L[ℝ] F} {w : E → F}
    (hA : ∀ i, ContDiffOn ℝ 1 (fun z => (A i z).adjoint (w z)) U)
    (hB : ContinuousOn (fun z => (B z).adjoint (w z)) U) {w' : E → V} (hw' : ContinuousOn w' U)
    (h : ∀ u : E → V, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ U →
      ∫ x, ⟪firstOrderOperator v A B u x, w x⟫ ∂μ = ∫ x, ⟪u x, w' x⟫ ∂μ) :
    EqOn w' (formalAdjoint v A B w) U := by
  have hL : ContinuousOn (formalAdjoint v A B w) U := hB.sub (continuousOn_finsetSum _ fun i _ =>
    ((hA i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  have key : ∀ e : V, EqOn (fun x => ⟪e, w' x - formalAdjoint v A B w x⟫) (fun _ => 0) U := by
    intro e
    have hcont : ContinuousOn (fun x => ⟪e, w' x - formalAdjoint v A B w x⟫) U :=
      continuousOn_const.inner (hw'.sub hL)
    refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hU hcont continuousOn_const
    refine (ae_restrict_iff' hU.measurableSet).2 (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont.locallyIntegrableOn hU.measurableSet) fun g hg hgc hgs => ?_)
    have hu : ContDiff ℝ ∞ fun x => g x • e := hg.smul contDiff_const
    have hsub : tsupport (fun x => g x • e) ⊆ tsupport g := closure_mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      exact fun h0 => hx (by rw [h0, zero_smul])
    have huc : HasCompactSupport fun x => g x • e := hgc.of_isClosed_subset isClosed_closure hsub
    have h1 := h _ hu huc (hsub.trans hgs)
    rw [integral_inner_formalAdjoint μ hU v (hu.of_le (by simp)) huc (hsub.trans hgs) hA hB] at h1
    have h0 : ∀ x ∉ tsupport g, g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    have i1 : Integrable (fun x => ⟪g x • e, w' x⟫) μ :=
      integrable_of_compact hgc hgs (hu.continuous.continuousOn.inner hw') fun x hx => by
        simp [h0 x hx]
    have i2 : Integrable (fun x => ⟪g x • e, formalAdjoint v A B w x⟫) μ :=
      integrable_of_compact hgc hgs (hu.continuous.continuousOn.inner hL) fun x hx => by
        simp [h0 x hx]
    have e1 : ∀ x, g x • ⟪e, w' x - formalAdjoint v A B w x⟫ =
        ⟪g x • e, w' x⟫ - ⟪g x • e, formalAdjoint v A B w x⟫ := fun x => by
      rw [← inner_sub_right, real_inner_smul_left, smul_eq_mul]
    simp only [e1]
    rw [integral_sub i1 i2, h1, sub_self]
  intro x hx
  have := key (w' x - formalAdjoint v A B w x) hx
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

end Adjoint

end Published3.FirstOrderOperatorSanity

end
