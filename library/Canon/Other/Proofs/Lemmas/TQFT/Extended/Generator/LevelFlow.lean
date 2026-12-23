import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Isotopies from paths of regular functions

Along a path `G τ`, `0 ≤ τ ≤ 1`, of functions on a finite-dimensional space whose differentials
vanish at no zero, the flow of a field along the gradient moves the zero set and keeps all signs.
It is wanted also on unbounded zero sets, so the moving part need only repeat, up to translation,
what happens in some compact set.

## Main results

* `LevelPath.exists_diffeo`: the diffeomorphism from `G 0` to `G 1` and its properties.
-/

open Set Filter Topology Module MeasureTheory
open scoped ContDiff NNReal

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- A path of functions with a basis, a cutoff which is one near the zeros and a compact set in
which all the motion is seen up to translation. -/
structure LevelPath (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  /-- The basis in which gradients are taken. -/
  basis : Basis (Fin n) ℝ E
  /-- The path, on time and space together. -/
  fn : ℝ × E → ℝ
  /-- The cutoff. -/
  cutoff : E → ℝ
  contDiff_fn : ContDiff ℝ ∞ fn
  contDiff_cutoff : ContDiff ℝ ∞ cutoff
  fderiv_ne_zero : ∀ τ x, fn (τ, x) = 0 → ∃ v : E, fderiv ℝ fn (τ, x) (0, v) ≠ 0
  cutoff_eq_one : ∀ τ x, fn (τ, x) = 0 → ∀ᶠ y in 𝓝 x, cutoff y = 1
  exists_isCompact : ∃ C : Set (ℝ × E), IsCompact C ∧ ∀ q : ℝ × E,
    (∀ᶠ h in 𝓝 (0 : ℝ × E), fderiv ℝ fn (q + h) (1, 0) * cutoff (q + h).2 = 0) ∨
      ∃ c : ℝ × E, q + c ∈ C ∧ ∀ᶠ h in 𝓝 (0 : ℝ × E),
        fn (q + h + c) = fn (q + h) ∧ cutoff (q + h + c).2 = cutoff (q + h).2

/-- The inverse of a diffeomorphism of positive determinant has positive determinant. -/
theorem det_fderiv_symm_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (θ : V ≃ₜ V)
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ.symm)
    (h : ∀ x, 0 < LinearMap.det (fderiv ℝ θ x).toLinearMap) (x : V) :
    0 < LinearMap.det (fderiv ℝ θ.symm x).toLinearMap := by
  have h1 := (hθ.differentiable (by simp) (θ.symm x)).hasFDerivAt.comp x
    (hθ'.differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (θ ∘ θ.symm) (ContinuousLinearMap.id ℝ V) x := by
    rw [θ.self_comp_symm]
    exact hasFDerivAt_id x
  have h3 : LinearMap.det (fderiv ℝ θ (θ.symm x)).toLinearMap *
      LinearMap.det (fderiv ℝ θ.symm x).toLinearMap = 1 := by
    rw [← LinearMap.det_comp, ← LinearMap.det_id (M := V) (A := ℝ)]
    exact congrArg (fun A : V →L[ℝ] V ↦ LinearMap.det A.toLinearMap) (h1.unique h2)
  exact pos_of_mul_pos_right (h3.symm ▸ zero_lt_one) (h _).le

namespace LevelPath

variable (P : LevelPath E n)

/-- The time derivative of the path. -/
def rate (q : ℝ × E) : ℝ := fderiv ℝ P.fn q (1, 0)

/-- The partial derivative along a basis vector. -/
def partialAt (i : Fin n) (q : ℝ × E) : ℝ := fderiv ℝ P.fn q (0, P.basis i)

/-- The square of the gradient. -/
def gradSq (q : ℝ × E) : ℝ := ∑ i, P.partialAt i q ^ 2

/-- The denominator of the field. -/
def weight (q : ℝ × E) : ℝ := P.gradSq q + P.fn q ^ 2

/-- The speed in space: along the gradient, so as to undo the change of the function. -/
def velocity (q : ℝ × E) : E :=
  (-(P.rate q * P.cutoff q.2) / P.weight q) • ∑ i, P.partialAt i q • P.basis i

/-- The field on time and space together. -/
def field (q : ℝ × E) : ℝ × E := (1, P.velocity q)

omit [FiniteDimensional ℝ E] in
theorem gradSq_nonneg (q : ℝ × E) : 0 ≤ P.gradSq q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [FiniteDimensional ℝ E] in
theorem fderiv_zero_prod (q : ℝ × E) (v : E) :
    fderiv ℝ P.fn q (0, v) = ∑ i, P.basis.repr v i * P.partialAt i q := by
  have h : ((0 : ℝ), v) = ∑ i, P.basis.repr v i • ((0 : ℝ), P.basis i) := by
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum, P.basis.sum_repr]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul (fderiv ℝ P.fn q) _ _

omit [FiniteDimensional ℝ E] in
theorem weight_pos (q : ℝ × E) : 0 < P.weight q := by
  have h := P.gradSq_nonneg q
  rcases eq_or_ne (P.fn q) 0 with h0 | h0
  · obtain ⟨v, hv⟩ := P.fderiv_ne_zero q.1 q.2 h0
    rw [Prod.mk.eta, P.fderiv_zero_prod] at hv
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    have : 0 < P.gradSq q := (sq_pos_of_ne_zero (right_ne_zero_of_mul hi)).trans_le
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (P.partialAt j q)) (Finset.mem_univ i))
    simp only [weight]
    positivity
  · simp only [weight]
    positivity

omit [FiniteDimensional ℝ E] in
theorem contDiff_fderiv_apply (w : ℝ × E) : ContDiff ℝ ∞ fun q ↦ fderiv ℝ P.fn q w :=
  (P.contDiff_fn.fderiv_right (by simp)).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
theorem contDiff_field : ContDiff ℝ ∞ P.field := by
  refine contDiff_const.prodMk (((((P.contDiff_fderiv_apply _).mul
    (P.contDiff_cutoff.comp contDiff_snd)).neg).div ?_ fun q ↦ (P.weight_pos q).ne').smul
      (ContDiff.sum fun i _ ↦ (P.contDiff_fderiv_apply _).smul contDiff_const))
  exact (ContDiff.sum fun i _ ↦ (P.contDiff_fderiv_apply _).pow 2).add (P.contDiff_fn.pow 2)

omit [FiniteDimensional ℝ E] in
theorem eventuallyEq_zero {q : ℝ × E}
    (h : ∀ᶠ k in 𝓝 (0 : ℝ × E), P.rate (q + k) * P.cutoff (q + k).2 = 0) :
    P.field =ᶠ[𝓝 q] fun _ ↦ ((1 : ℝ), (0 : E)) := by
  have ht : Tendsto (fun x ↦ x - q) (𝓝 q) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto q (f := fun x : ℝ × E ↦ x - q)
  filter_upwards [ht.eventually h] with x hx
  rw [add_sub_cancel] at hx
  simp [field, velocity, hx]

omit [FiniteDimensional ℝ E] in
theorem eventuallyEq_translate {q c : ℝ × E}
    (h : ∀ᶠ k in 𝓝 (0 : ℝ × E),
      P.fn (q + k + c) = P.fn (q + k) ∧ P.cutoff (q + k + c).2 = P.cutoff (q + k).2) :
    P.field =ᶠ[𝓝 q] fun x ↦ P.field (x + c) := by
  have ht : Tendsto (fun x ↦ x - q) (𝓝 q) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto q (f := fun x : ℝ × E ↦ x - q)
  filter_upwards [ht.eventually (eventually_eventually_nhds.2 h)] with x hx
  have hx' : ∀ᶠ y in 𝓝 x, P.fn (y + c) = P.fn y := by
    have ht' : Tendsto (fun y ↦ y - q) (𝓝 x) (𝓝 (x - q)) :=
      (continuous_id.sub continuous_const).tendsto x
    filter_upwards [ht'.eventually hx] with y hy
    rw [add_sub_cancel] at hy
    exact hy.1
  have hd : fderiv ℝ P.fn (x + c) = fderiv ℝ P.fn x := by
    rw [← fderiv_comp_add_right, Filter.EventuallyEq.fderiv_eq hx']
  obtain ⟨h1, h2⟩ := hx.self_of_nhds
  rw [add_sub_cancel] at h1 h2
  simp only [field, velocity, rate, weight, gradSq, partialAt, hd, h1, h2]

omit [FiniteDimensional ℝ E] in
theorem exists_bounds :
    ∃ L K : ℝ≥0, (∀ q, ‖P.field q‖ ≤ L) ∧ LipschitzWith K P.field := by
  obtain ⟨C, hC, h⟩ := P.exists_isCompact
  obtain ⟨A, hA⟩ := hC.exists_bound_of_continuousOn P.contDiff_field.continuous.continuousOn
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn
    (P.contDiff_field.continuous_fderiv (by simp)).continuousOn
  have key : ∀ q, ‖P.field q‖ ≤ max A 1 ∧ ‖fderiv ℝ P.field q‖ ≤ max B 0 := by
    intro q
    rcases h q with h0 | ⟨c, hc, hh⟩
    · have he := P.eventuallyEq_zero h0
      rw [he.eq_of_nhds, he.fderiv_eq]
      simp [Prod.norm_def]
    · have he := P.eventuallyEq_translate hh
      refine ⟨by rw [he.eq_of_nhds]; exact (hA _ hc).trans (le_max_left _ _), ?_⟩
      rw [he.fderiv_eq, fderiv_comp_add_right]
      exact (hB _ hc).trans (le_max_left _ _)
  refine ⟨⟨max A 1, zero_le_one.trans (le_max_right _ _)⟩, ⟨max B 0, le_max_right _ _⟩,
    fun q ↦ (key q).1, ?_⟩
  exact lipschitzWith_of_nnnorm_fderiv_le (P.contDiff_field.differentiable (by simp))
    fun q ↦ (key q).2

/-- A curve killing a factor of the derivative of a function keeps its sign. -/
theorem sign_eq_of_hasDerivAt_mul {g a : ℝ → ℝ} (ha : Continuous a)
    (hg : ∀ u, HasDerivAt g (a u * g u) u) (u : ℝ) :
    SignType.sign (g u) = SignType.sign (g 0) := by
  set A : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, a s
  have hA : ∀ u, HasDerivAt A (a u) u := fun u ↦ intervalIntegral.integral_hasDerivAt_right
    (ha.intervalIntegrable _ _) (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  have hh : ∀ u, HasDerivAt (fun u ↦ g u * Real.exp (-A u)) 0 u := fun u ↦ by
    refine ((hg u).fun_mul (hA u).fun_neg.exp).congr_deriv ?_
    ring
  have he : g u * Real.exp (-A u) = g 0 * Real.exp (-A 0) :=
    is_const_of_deriv_eq_zero (fun u ↦ (hh u).differentiableAt) (fun u ↦ (hh u).deriv) u 0
  have := congrArg SignType.sign he
  rwa [sign_mul, sign_mul, sign_pos (Real.exp_pos _), sign_pos (Real.exp_pos _), mul_one,
    mul_one] at this

/-- The factor by which the function changes along the field. -/
def growth (q : ℝ × E) : ℝ :=
  P.rate q * P.fn q / P.weight q + (1 - P.cutoff q.2) * P.rate q * P.gradSq q /
    (P.weight q * P.fn q)

omit [FiniteDimensional ℝ E] in
theorem continuous_growth : Continuous P.growth := by
  have hr : Continuous P.rate := (P.contDiff_fderiv_apply _).continuous
  have hg : Continuous P.gradSq :=
    continuous_finsetSum _ fun i _ ↦ ((P.contDiff_fderiv_apply _).continuous).pow 2
  have hw : Continuous P.weight := hg.add (P.contDiff_fn.continuous.pow 2)
  refine ((hr.mul P.contDiff_fn.continuous).div hw fun q ↦ (P.weight_pos q).ne').add
    (continuous_iff_continuousAt.2 fun q ↦ ?_)
  rcases eq_or_ne (P.fn q) 0 with h0 | h0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (P.cutoff_eq_one q.1 q.2 h0)] with x hx
    simp [hx]
  · exact ((((continuous_const.sub (P.contDiff_cutoff.continuous.comp continuous_snd)).mul hr).mul
      hg).continuousAt).div (hw.mul P.contDiff_fn.continuous).continuousAt
        (mul_ne_zero (P.weight_pos q).ne' h0)

omit [FiniteDimensional ℝ E] in
/-- Along the field the function changes by the factor of growth. -/
theorem fderiv_field (q : ℝ × E) :
    fderiv ℝ P.fn q (P.field q) = P.growth q * P.fn q := by
  have hv : fderiv ℝ P.fn q (0, P.velocity q) =
      -(P.rate q * P.cutoff q.2) / P.weight q * P.gradSq q := by
    rw [velocity, show ((0 : ℝ), (-(P.rate q * P.cutoff q.2) / P.weight q) •
      ∑ i, P.partialAt i q • P.basis i) = (-(P.rate q * P.cutoff q.2) / P.weight q) •
        ((0 : ℝ), ∑ i, P.partialAt i q • P.basis i) by simp, map_smul, smul_eq_mul]
    congr 1
    rw [show ((0 : ℝ), ∑ i, P.partialAt i q • P.basis i) =
      ∑ i, P.partialAt i q • ((0 : ℝ), P.basis i) by
        refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul (fderiv ℝ P.fn q) _ _).trans (sq _).symm
  have hsplit : P.field q = ((1 : ℝ), (0 : E)) + (0, P.velocity q) := by simp [field]
  rw [hsplit, map_add, hv]
  show P.rate q + _ = _
  have hw := P.weight_pos q
  rcases eq_or_ne (P.fn q) 0 with h0 | h0
  · have hc : P.cutoff q.2 = 1 := (P.cutoff_eq_one q.1 q.2 h0).self_of_nhds
    have hgr : P.gradSq q = P.weight q := by simp [weight, h0]
    rw [hc, hgr, h0, mul_zero, mul_one, div_mul_cancel₀ _ hw.ne', add_neg_cancel]
  · simp only [growth]
    field_simp
    rw [weight]
    ring

variable {Φ : ℝ → ℝ × E → ℝ × E}

omit [FiniteDimensional ℝ E] in
/-- The flow keeps clocks. -/
theorem fst_flow (h0 : ∀ q, Φ 0 q = q)
    (hΦ : ∀ q u, HasDerivAt (fun u ↦ Φ u q) (P.field (Φ u q)) u) (u : ℝ) (q : ℝ × E) :
    (Φ u q).1 = q.1 + u := by
  have h : ∀ u, HasDerivAt (fun u ↦ (Φ u q).1 - u) 0 u := fun u ↦ by
    simpa [field] using (((hΦ q u).hasFDerivAt.fst).hasDerivAt).fun_sub (hasDerivAt_id' u)
  have := is_const_of_deriv_eq_zero (fun u ↦ (h u).differentiableAt) (fun u ↦ (h u).deriv) u 0
  simp [h0] at this
  linarith

/-- **Isotopy along a path of regular functions**: a diffeomorphism of positive determinant carries
the sign of `G 0` to that of `G 1`. It fixes the points at which the path is at rest, and in a
translation-invariant subspace it restricts to the motion of any curves of the field. -/
theorem exists_diffeo : ∃ θ : E ≃ₜ E, ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
    (∀ x, SignType.sign (P.fn (1, θ x)) = SignType.sign (P.fn (0, x))) ∧
    (∀ x, 0 < LinearMap.det (fderiv ℝ θ x).toLinearMap) ∧
    (∀ γ : ℝ → E, (∀ u, HasDerivAt γ (P.velocity (u, γ u)) u) → θ (γ 0) = γ 1) ∧
    ∀ x, ∃ γ : ℝ → E, γ 0 = x ∧ ∀ u, HasDerivAt γ (P.velocity (u, γ u)) u := by
  obtain ⟨L, K, hL, hK⟩ := P.exists_bounds
  obtain ⟨Φ, hΦs, h0, hadd, hΦ⟩ := exists_smoothFlow hK hL P.contDiff_field
  have hfst := P.fst_flow h0 hΦ
  have hsmooth : ∀ a u, ContDiff ℝ ∞ fun x ↦ (Φ u (a, x)).2 := fun a u ↦
    (hΦs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).snd
  have hinv : ∀ a u x, (Φ (-u) (a + u, (Φ u (a, x)).2)).2 = x := fun a u x ↦ by
    rw [show (a + u, (Φ u (a, x)).2) = Φ u (a, x) from Prod.ext (by rw [hfst]) rfl, ← hadd,
      neg_add_cancel, h0]
  set θ : E ≃ₜ E := {
    toFun := fun x ↦ (Φ 1 (0, x)).2
    invFun := fun x ↦ (Φ (-1) (1, x)).2
    left_inv := fun x ↦ by simpa using hinv 0 1 x
    right_inv := fun x ↦ by simpa using hinv 1 (-1) x
    continuous_toFun := (hsmooth 0 1).continuous
    continuous_invFun := (hsmooth 1 (-1)).continuous }
  refine ⟨θ, hsmooth 0 1, hsmooth 1 (-1), fun x ↦ ?_, fun x ↦ ?_, fun γ hγ ↦ ?_,
    fun x ↦ ⟨fun u ↦ (Φ u (0, x)).2, by simp [h0], fun u ↦ ?_⟩⟩
  · have hd : ∀ u, HasDerivAt (fun u ↦ P.fn (Φ u (0, x)))
        (P.growth (Φ u (0, x)) * P.fn (Φ u (0, x))) u := fun u ↦ by
      rw [← P.fderiv_field]
      exact (P.contDiff_fn.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u (hΦ (0, x) u)
    have h := sign_eq_of_hasDerivAt_mul (P.continuous_growth.comp
      (hΦs.continuous.comp (Continuous.prodMk_left (0, x)))) hd 1
    rw [h0, show Φ 1 (0, x) = (1, θ x) from Prod.ext (by rw [hfst]; simp) rfl] at h
    exact h
  · set D : ℝ → ℝ := fun u ↦ LinearMap.det (fderiv ℝ (fun y ↦ (Φ u (0, y)).2) x).toLinearMap
    have hD0 : D 0 = 1 := by
      simp only [D, h0]
      rw [show (fun y : E ↦ y) = id from rfl, fderiv_id]
      exact LinearMap.det_id
    have hDne : ∀ u, D u ≠ 0 := fun u ↦ by
      have hc : (fun y ↦ (Φ (-u) (u, (Φ u (0, y)).2)).2) = id := funext fun y ↦ by
        simpa using hinv 0 u y
      have h := congrArg (fun f ↦ fderiv ℝ f x) hc
      simp only [fderiv_id] at h
      rw [fderiv_fun_comp x ((hsmooth u (-u)).differentiable (by simp) _)
        ((hsmooth 0 u).differentiable (by simp) x)] at h
      have h' := congrArg (fun A : E →L[ℝ] E ↦ LinearMap.det A.toLinearMap) h
      rw [show ∀ A B : E →L[ℝ] E, LinearMap.det (A.comp B).toLinearMap =
        LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap from
          fun A B ↦ LinearMap.det_comp _ _] at h'
      rw [show LinearMap.det (ContinuousLinearMap.id ℝ E).toLinearMap = 1 from LinearMap.det_id]
        at h'
      exact right_ne_zero_of_mul (h'.trans_ne one_ne_zero)
    have hDc : Continuous D := by
      have hf : ContDiff ℝ ∞ (Function.uncurry fun u y ↦ (Φ u (0, y)).2) :=
        (hΦs.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).snd
      exact (ContinuousLinearMap.continuous_det).comp
        ((hf.fderiv (g := fun _ ↦ x) (n := 0) contDiff_const (by simp)).continuous)
    by_contra! hle
    obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ 1) (mem_univ 0)
      hDc.continuousOn (show (0 : ℝ) ∈ Icc (D 1) (D 0) from ⟨hle, hD0 ▸ zero_le_one⟩)
    exact hDne u hu
  · have h := congrFun (integralCurve_unique hK (γ := fun u ↦ ((u : ℝ), γ u))
      (δ := fun u ↦ Φ u (0, γ 0)) (fun u ↦ (hasDerivAt_id' u).prodMk (hγ u)) (hΦ _)
      (t₀ := 0) (by simp [h0])) 1
    exact (congrArg Prod.snd h).symm
  · rw [show (u, (Φ u (0, x)).2) = Φ u (0, x) from Prod.ext (by rw [hfst]; simp) rfl]
    exact (hΦ (0, x) u).hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp [field])

end LevelPath

end Canon
