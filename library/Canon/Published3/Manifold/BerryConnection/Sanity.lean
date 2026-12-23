/-
Tests for the Berry connection.
-/
import Canon.Published3.Complex.ConjugateDifferential.Sanity
import Canon.Published3.Manifold.BerryConnection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

namespace Published3.BerryConnectionSanity

open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {v : M → V} {x : M}

/-- The value on a vector, for a map with a given derivative. -/
theorem apply_of_hasMFDerivAt {v' : TangentSpace J x →L[ℝ] V} (h : HasMFDerivAt J 𝓘(ℝ, V) v x v')
    (ξ : TangentSpace J x) :
    berryConnection J v x ![ξ] = -((‖v x‖ ^ 2)⁻¹ * (⟪v x, v' ξ⟫_ℂ).im) := by
  rw [← h.mfderiv, ← neg_mul]
  rfl

/-- Value: the form is `0` where the map vanishes, and where it has no derivative. -/
theorem eq_zero_of_eq_zero_or (h : v x = 0 ∨ ¬ MDifferentiableAt J 𝓘(ℝ, V) v x) :
    berryConnection J v x = 0 := by
  refine ContinuousAlternatingMap.ext fun ξ => ?_
  rcases h with h | h
  · refine (congrArg (· * (⟪v x, mfderiv J 𝓘(ℝ, V) v x (ξ 0)⟫_ℂ).im) ?_).trans (zero_mul _)
    rw [h, norm_zero, zero_pow two_ne_zero, inv_zero, neg_zero]
  · refine (congrArg (fun L : TangentSpace J x →L[ℝ] V => -(‖v x‖ ^ 2)⁻¹ * (⟪v x, L (ξ 0)⟫_ℂ).im)
      (mfderiv_zero_of_not_mdifferentiableAt h)).trans ?_
    change -(‖v x‖ ^ 2)⁻¹ * (⟪v x, (0 : V)⟫_ℂ).im = 0
    rw [inner_zero_right, Complex.zero_im, mul_zero]

/-- The derivative of the map that divides a vector by its length, paired with the vector. -/
theorem inner_fderiv_normalise {w : V} (hw : w ≠ 0) (η : V) :
    ⟪w, fderiv ℝ (fun y : V => ‖y‖⁻¹ • y) w η⟫_ℂ = (‖w‖⁻¹ * (⟪w, η⟫_ℂ).im : ℝ) * I := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h1 : DifferentiableAt ℝ (fun y : V => ‖y‖⁻¹) w :=
    ((contDiffAt_norm ℂ hw).differentiableAt one_ne_zero).inv hw'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, fderiv ℝ (fun y : V => ‖y‖⁻¹ • y) w η = ‖w‖⁻¹ • η + c • w :=
    ⟨fderiv ℝ (fun y : V => ‖y‖⁻¹) w η, congrArg (fun L : V →L[ℝ] V => L η)
      (h1.hasFDerivAt.smul (hasFDerivAt_id w)).fderiv⟩
  have h2 : HasFDerivAt (fun y : V => ‖‖y‖⁻¹ • y‖ ^ 2) (2 • (innerSL ℝ (‖w‖⁻¹ • w) ∘L
      fderiv ℝ (fun y : V => ‖y‖⁻¹ • y) w)) w :=
    HasFDerivAt.norm_sq (h1.fun_smul differentiableAt_id).hasFDerivAt
  have h3 : HasFDerivAt (fun y : V => ‖‖y‖⁻¹ • y‖ ^ 2) (0 : V →L[ℝ] ℝ) w := by
    refine (hasFDerivAt_const (1 : ℝ) w).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with y hy
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy), one_pow]
  have h4 : 2 • ⟪‖w‖⁻¹ • w, fderiv ℝ (fun y : V => ‖y‖⁻¹ • y) w η⟫_ℝ = 0 :=
    congrArg (fun L : V →L[ℝ] ℝ => L η) (h2.unique h3)
  rw [hc] at h4 ⊢
  rw [real_inner_smul_left, smul_eq_zero_iff_right two_ne_zero, mul_eq_zero,
    or_iff_right (inv_ne_zero hw')] at h4
  have h5 : (⟪w, ‖w‖⁻¹ • η + c • w⟫_ℂ).re = 0 := h4
  refine Complex.ext ?_ ?_
  · rw [h5]
    simp
  · simp [inner_add_right, inner_smul_right_eq_smul, ← Complex.ofReal_pow]

/-- The projection of this derivative to the line spanned by the vector. -/
theorem starProjection_fderiv_normalise {w : V} (hw : w ≠ 0) (η : V) :
    (ℂ ∙ w).starProjection (fderiv ℝ (fun y : V => ‖y‖⁻¹ • y) w η) =
      (((‖w‖ ^ 2)⁻¹ * (⟪w, η⟫_ℂ).im : ℝ) * I) • (‖w‖⁻¹ • w) := by
  rw [Submodule.starProjection_singleton, inner_fderiv_normalise hw, ← Complex.coe_smul, smul_smul]
  refine congrArg (fun c : ℂ => c • w) (?_ : _ / ((‖w‖ ^ 2 : ℝ) : ℂ) = _)
  push_cast
  ring

/-- Comparison: the orthogonal projection to the line spanned by `v` makes the derivative of the
vector `v / ‖v‖` of length one `-i A` times this vector. -/
theorem starProjection_mfderiv (hv : MDifferentiableAt J 𝓘(ℝ, V) v x) (h0 : v x ≠ 0)
    (ξ : TangentSpace J x) :
    (ℂ ∙ v x).starProjection (mfderiv J 𝓘(ℝ, V) (fun y => ‖v y‖⁻¹ • v y) x ξ) =
      -(berryConnection J v x ![ξ] * I) • (‖v x‖⁻¹ • v x) := by
  have h1 : DifferentiableAt ℝ (fun y : V => ‖y‖⁻¹ • y) (v x) :=
    (((contDiffAt_norm ℂ h0).differentiableAt one_ne_zero).inv (norm_ne_zero_iff.2 h0)).smul
      differentiableAt_id
  have h2 : mfderiv J 𝓘(ℝ, V) (fun y => ‖v y‖⁻¹ • v y) x =
      fderiv ℝ (fun y : V => ‖y‖⁻¹ • y) (v x) ∘L mfderiv J 𝓘(ℝ, V) v x :=
    (h1.hasFDerivAt.hasMFDerivAt.comp x hv.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace J x →L[ℝ] V => (ℂ ∙ v x).starProjection (L ξ)) h2).trans
    ((starProjection_fderiv_normalise h0 _).trans ?_)
  rw [apply_of_hasMFDerivAt hv.hasMFDerivAt, Complex.ofReal_neg, neg_mul, neg_neg]
  rfl

/-- The connection of a multiple of a vector, in terms of the derivatives of both. -/
theorem inner_smul_add_smul {a : ℂ} {w : V} (ha : a ≠ 0) (hw : w ≠ 0) (b : ℂ) (η : V) :
    (‖a • w‖ ^ 2)⁻¹ * (⟪a • w, a • η + b • w⟫_ℂ).im =
      (‖w‖ ^ 2)⁻¹ * (⟪w, η⟫_ℂ).im + (b / a).im := by
  have h1 : ((‖a‖ ^ 2 : ℝ) : ℂ) = conj a * a := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ⟪a • w, a • η + b • w⟫_ℂ =
      (‖a‖ ^ 2 : ℝ) * ⟪w, η⟫_ℂ + (‖a‖ ^ 2 * ‖w‖ ^ 2 : ℝ) * (b / a) := by
    rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, h1]
    field_simp
    push_cast
    rfl
  have h3 : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have h4 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [h2, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, norm_smul]
  field_simp

/-- Property: multiplication of `v` by a function `f` without zeros diminishes the connection by the
differential of the argument of `f`. -/
theorem berryConnection_smul {f : M → ℂ} {f' : TangentSpace J x →L[ℝ] ℂ}
    (hf : HasMFDerivAt J 𝓘(ℝ, ℂ) f x f') (hv : MDifferentiableAt J 𝓘(ℝ, V) v x) (hf0 : f x ≠ 0)
    (hv0 : v x ≠ 0) (ξ : TangentSpace J x) :
    berryConnection J (fun y => f y • v y) x ![ξ] =
      berryConnection J v x ![ξ] - (f' ξ / f x).im := by
  have h1 : HasFDerivAt (fun p : ℂ × V => p.1 • p.2)
      (f x • ContinuousLinearMap.snd ℝ ℂ V + (ContinuousLinearMap.fst ℝ ℂ V).smulRight (v x))
      (f x, v x) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := V) (p := (f x, v x))).fun_smul hasFDerivAt_snd
  obtain ⟨v', hv'⟩ : ∃ v' : TangentSpace J x →L[ℝ] V, HasMFDerivAt J 𝓘(ℝ, V) v x v' :=
    ⟨_, hv.hasMFDerivAt⟩
  have h2 : HasMFDerivAt J 𝓘(ℝ, ℂ × V) (fun y => (f y, v y)) x (f'.prod v') :=
    ⟨hf.1.prodMk hv'.1, hf.2.prodMk hv'.2⟩
  rw [apply_of_hasMFDerivAt hv']
  have h3 : HasMFDerivAt J 𝓘(ℝ, V) (fun y => f y • v y) x
      ((f x • ContinuousLinearMap.snd ℝ ℂ V + (ContinuousLinearMap.fst ℝ ℂ V).smulRight (v x)) ∘L
        f'.prod v') := h1.hasMFDerivAt.comp x h2
  refine (apply_of_hasMFDerivAt h3 ξ).trans
    ((congrArg Neg.neg (inner_smul_add_smul hf0 hv0 (f' ξ) (v' ξ))).trans ?_)
  rw [neg_add, sub_eq_add_neg]

/-- Property (Berry's phase): along a path the phase `φ` keeps the vector `exp (i φ) v / ‖v‖` of
length one parallel exactly when its derivative is the connection, so that the phase after a loop is
the integral of the connection. -/
theorem starProjection_deriv_phase {v : ℝ → V} {φ : ℝ → ℝ} {t : ℝ} (hv : DifferentiableAt ℝ v t)
    (hφ : DifferentiableAt ℝ φ t) (h0 : v t ≠ 0) :
    (ℂ ∙ v t).starProjection (deriv (fun s => Complex.exp (φ s * I) • ‖v s‖⁻¹ • v s) t) = 0 ↔
      deriv φ t = berryConnection 𝓘(ℝ) v t ![(1 : ℝ)] := by
  have h1 : DifferentiableAt ℝ (fun s => ‖v s‖⁻¹ • v s) t :=
    ((((contDiffAt_norm ℂ h0).differentiableAt one_ne_zero).comp t hv).inv
      (norm_ne_zero_iff.2 h0)).smul hv
  have h2 : HasDerivAt (fun s => Complex.exp (φ s * I))
      (Complex.exp (φ t * I) * (deriv φ t * I)) t :=
    (hφ.hasDerivAt.ofReal_comp.mul_const I).cexp
  have h3 : (ℂ ∙ v t).starProjection (deriv (fun s => ‖v s‖⁻¹ • v s) t) =
      -(berryConnection 𝓘(ℝ) v t ![(1 : ℝ)] * I) • (‖v t‖⁻¹ • v t) := by
    refine Eq.trans ?_ (starProjection_mfderiv hv.mdifferentiableAt h0 (1 : ℝ))
    rw [mfderiv_eq_fderiv]
    rfl
  have h4 : (ℂ ∙ v t).starProjection (‖v t‖⁻¹ • v t) = ‖v t‖⁻¹ • v t :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.smul_of_tower_mem _ _
      (Submodule.mem_span_singleton_self _))
  rw [(h2.fun_smul h1.hasDerivAt).deriv, map_add, map_smul, map_smul, h3, h4, smul_smul, ← add_smul,
    smul_eq_zero, or_iff_left (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h0)) h0), ← mul_add,
    mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), neg_add_eq_zero,
    mul_left_inj' Complex.I_ne_zero, Complex.ofReal_inj, eq_comm]

/-- Property: the connection vanishes if all inner products of the vectors are real. -/
theorem eq_zero_of_real (hv : MDifferentiable J 𝓘(ℝ, V) v) (h : ∀ x y, (⟪v x, v y⟫_ℂ).im = 0) :
    berryConnection J v = 0 := by
  funext x
  refine ContinuousAlternatingMap.ext fun ξ => ?_
  have h1 : HasMFDerivAt J 𝓘(ℝ, ℝ) (fun y => (⟪v x, v y⟫_ℂ).im) x
      ((Complex.imCLM ∘L (innerSL ℂ (v x)).restrictScalars ℝ) ∘L mfderiv J 𝓘(ℝ, V) v x) :=
    (Complex.imCLM ∘L (innerSL ℂ (v x)).restrictScalars ℝ).hasFDerivAt.hasMFDerivAt.comp x
      (hv x).hasMFDerivAt
  have h2 : HasMFDerivAt J 𝓘(ℝ, ℝ) (fun y => (⟪v x, v y⟫_ℂ).im) x
      (0 : TangentSpace J x →L[ℝ] ℝ) :=
    (funext (h x) : (fun y => (⟪v x, v y⟫_ℂ).im) = fun _ => 0) ▸ hasMFDerivAt_const 0 x
  have h3 := congrArg (fun L : TangentSpace J x →L[ℝ] ℝ => L (ξ 0))
    (h1.mfderiv.symm.trans h2.mfderiv)
  exact (congrArg (-(‖v x‖ ^ 2)⁻¹ * ·) h3).trans (mul_zero _)

/-- Value: for the vector `2 exp (i t)` of the complex plane the connection is `-dt`. -/
theorem exp_apply (t : ℝ) :
    berryConnection 𝓘(ℝ) (fun t : ℝ => 2 * Complex.exp (t * I)) t ![(1 : ℝ)] = -1 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * Complex.exp (t * I))
      (2 * (Complex.exp (t * I) * I)) t := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).cexp.const_mul (2 : ℂ)
    simpa using this
  refine (apply_of_hasMFDerivAt h1.hasFDerivAt.hasMFDerivAt (1 : ℝ)).trans ?_
  have h2 : ‖2 * Complex.exp (t * I)‖ = 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_two]
  have h3 : ⟪2 * Complex.exp (t * I), 2 * (Complex.exp (t * I) * I)⟫_ℂ = (2 ^ 2 : ℝ) * I := by
    rw [← h2, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.inner_apply]
    ring
  refine (congrArg (fun c : ℂ => -((‖2 * Complex.exp (t * I)‖ ^ 2)⁻¹ * c.im))
    ((congrArg _ (one_smul ℝ _)).trans h3)).trans ?_
  rw [h2, Complex.im_ofReal_mul, Complex.I_im]
  norm_num

/-- Value: for the vector `(1, z)`, which depends on a complex number `z`, the connection is
`-Im (z̄ dz) / (1 + |z|²)`. -/
theorem line_apply (z w : ℂ) :
    berryConnection 𝓘(ℝ, ℂ) (fun z : ℂ => !₂[1, z]) z ![w] =
      -(conj z * w).im / (1 + ‖z‖ ^ 2) := by
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun z : ℂ => !₂[1, z]) 
    (LinearMap.toContinuousLinearMap
      { toFun := fun w : ℂ => !₂[0, w]
        map_add' := fun a b => by ext i; fin_cases i <;> simp
        map_smul' := fun a b => by ext i; fin_cases i <;> simp }) z := by
    refine HasStrictFDerivAt.hasFDerivAt ((hasStrictFDerivAt_piLp 2).2 fun i => ?_)
    fin_cases i
    · exact (hasStrictFDerivAt_const 1 z).congr_fderiv (by ext; simp)
    · exact (hasStrictFDerivAt_id z).congr_fderiv (by ext; simp)
  refine (apply_of_hasMFDerivAt h1.hasMFDerivAt w).trans ?_
  change -((‖!₂[1, z]‖ ^ 2)⁻¹ * (⟪!₂[1, z], !₂[0, w]⟫_ℂ).im) = _
  simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  ring

/-- Comparison: for a holomorphic map twice the connection is `-d^c log ‖v‖²`. -/
theorem dc_log_norm_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {v : F → V} {x : F}
    (hv : DifferentiableAt ℂ v x) (h0 : v x ≠ 0) (ξ : F) :
    dc (fun y : F => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, F) y) (Fin 0)
      (Real.log (‖v y‖ ^ 2))) x ![ξ] = -2 * berryConnection 𝓘(ℝ, F) v x ![ξ] := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  have h1 : HasFDerivAt v ((fderiv ℂ v x).restrictScalars ℝ) x := hv.hasFDerivAt.restrictScalars ℝ
  have h2 := (h1.norm_sq).log (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
  refine (dc_function _ x h2.differentiableAt.mdifferentiableAt ξ).trans ?_
  rw [mfderiv_eq_fderiv, h2.fderiv]
  refine Eq.trans ?_ (congrArg (-2 * ·) (apply_of_hasMFDerivAt h1.hasMFDerivAt ξ)).symm
  change -((‖v x‖ ^ 2)⁻¹ * (2 • (⟪v x, fderiv ℂ v x (I • ξ)⟫_ℂ).re)) =
    -2 * -((‖v x‖ ^ 2)⁻¹ * (⟪v x, fderiv ℂ v x ξ⟫_ℂ).im)
  rw [map_smul, inner_smul_right, Complex.I_mul_re]
  ring

end

end Published3.BerryConnectionSanity
