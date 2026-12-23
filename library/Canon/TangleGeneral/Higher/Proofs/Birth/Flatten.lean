import Canon.Lemmas.CobordismGeneral.Sites.AxisFunction
import Mathlib.Analysis.Convex.Topology

/-!
# Flattening the profile of a birth

Adding a multiple `Λ ≥ 0` of the part across the axis to a function with a fold along the axis
keeps the fold and the profile on the axis, and on the axis its Hessian is `1 + Λ` times the one
whose second derivative along the axis is divided by `1 + Λ`.  So data which allow no second
derivative along the axis allow, after a large enough multiple, any bounded one on a compact part
of the axis; the large enough multiples are open, convex and exist.

## Main definitions

* `TangleGeneral.Higher.flatten f p Λ`: the function with the part across the axis magnified.
* `TangleGeneral.Higher.IsFlatEnough U lo hi b s Λ`: the multiples bringing bounded second
  derivatives into `U`.

## Main results

* `TangleGeneral.Higher.isAxisFunction_flatten`: it keeps the fold.
* `TangleGeneral.Higher.hessian_flatten`: its Hessian.
* `TangleGeneral.Higher.isOpen_setOf_isFlatEnough`, `convex_setOf_isFlatEnough`,
  `exists_isFlatEnough`: large enough multiples can be chosen smoothly.
-/

open Set Filter CobordismGeneral
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ} {p : Fin N} {f : (Fin N → ℝ) → ℝ} {Λ : ℝ}

/-- The function with `Λ` times its part across the axis of `p` added. -/
def flatten (f : (Fin N → ℝ) → ℝ) (p : Fin N) (Λ : ℝ) (x : Fin N → ℝ) : ℝ :=
  f x + Λ * (f x - axisRestriction f p (x p))

/-- The profile on the axis is kept. -/
theorem axisRestriction_flatten : axisRestriction (flatten f p Λ) p = axisRestriction f p :=
  funext fun X ↦ by simp [flatten, axisRestriction]

/-- A smooth family flattens by smooth multiples to a smooth family. -/
theorem contDiff_flatten {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin N → ℝ) × E → ℝ} (hF : ContDiff ℝ ∞ F) {a : E → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ fun q : (Fin N → ℝ) × E ↦ flatten (fun x ↦ F (x, q.2)) p (a q.2) q.1 :=
  hF.add ((ha.comp contDiff_snd).mul (hF.sub (hF.comp (((contDiff_single (𝕜 := ℝ)
    (F' := fun _ : Fin N ↦ ℝ) ∞ p).comp ((contDiff_apply ℝ ℝ p).comp contDiff_fst)).prodMk
      contDiff_snd))))

/-- The derivative of the flattened function. -/
theorem fderiv_flatten (hf : ContDiff ℝ 2 f) (x : Fin N → ℝ) :
    fderiv ℝ (flatten f p Λ) x = (1 + Λ) • fderiv ℝ f x -
      (Λ * deriv (axisRestriction f p) (x p)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p := by
  have hd := ((hf.differentiable two_ne_zero) x).hasFDerivAt
  have hg := (((contDiff_axisRestriction (p := p) hf).differentiable two_ne_zero)
    (x p)).hasDerivAt.comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p).hasFDerivAt
  refine (hd.add ((hd.sub hg).const_mul Λ)).fderiv.trans (ContinuousLinearMap.ext fun v ↦ ?_)
  simp
  ring

/-- Its second derivative. -/
theorem hessian_flatten (hf : ContDiff ℝ 2 f) (x v w : Fin N → ℝ) :
    fderiv ℝ (fderiv ℝ (flatten f p Λ)) x v w = (1 + Λ) * fderiv ℝ (fderiv ℝ f) x v w -
      Λ * deriv (deriv (axisRestriction f p)) (x p) * (v p * w p) := by
  have hd := (((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x).hasFDerivAt
  have hg := (((ContDiff.deriv' (n := 1) (f := axisRestriction f p)
    (by rw [one_add_one_eq_two]; exact contDiff_axisRestriction hf)).differentiable one_ne_zero)
    (x p)).hasDerivAt.comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p).hasFDerivAt
  rw [show fderiv ℝ (flatten f p Λ) = fun y ↦ (1 + Λ) • fderiv ℝ f y -
    (Λ * deriv (axisRestriction f p) (y p)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p from
    funext (fderiv_flatten hf)]
  refine (DFunLike.congr_fun (DFunLike.congr_fun ((hd.const_smul (1 + Λ)).sub
    ((hg.const_mul Λ).smul_const _)).fderiv v) w).trans ?_
  simp
  ring

/-- **The fold is kept.** -/
theorem isAxisFunction_flatten (h : IsAxisFunction f p) (hf : ContDiff ℝ 2 f) (hΛ : 0 ≤ Λ) :
    IsAxisFunction (flatten f p Λ) p where
  neg x v hv hvi := by
    rw [hessian_flatten hf, hvi p le_rfl]
    simpa using mul_neg_of_pos_of_neg (by linarith : 0 < 1 + Λ) (h.neg x v hv hvi)
  pos x v hv hvi := by
    rw [hessian_flatten hf, hvi p le_rfl]
    simpa using mul_pos (by linarith : 0 < 1 + Λ) (h.pos x v hv hvi)
  axis X v hv := by
    rw [fderiv_flatten hf]
    simp [h.axis X v hv, hv]
  third X := by
    rw [axisRestriction_flatten]
    exact h.third X

section Large

variable {S : Type*}

/-- `Λ` is positive and on the axis between `lo s` and `hi s` brings the second derivatives up to
`b s` into `U`, when they are divided by `1 + Λ`. -/
def IsFlatEnough (U : Set ((S × ℝ) × ℝ)) (lo hi b : S → ℝ) (s : S) (Λ : ℝ) : Prop :=
  0 < Λ ∧ ∀ X ∈ uIcc (lo s) (hi s), ∀ u ∈ Icc (-1 : ℝ) 1, ((s, X), u * b s / (1 + Λ)) ∈ U

variable {U : Set ((S × ℝ) × ℝ)} {lo hi b : S → ℝ}

/-- A larger multiple is enough. -/
theorem IsFlatEnough.mono {s : S} {Λ' : ℝ} (h : IsFlatEnough U lo hi b s Λ) (hle : Λ ≤ Λ') :
    IsFlatEnough U lo hi b s Λ' := by
  have hΛ := h.1
  refine ⟨hΛ.trans_le hle, fun X hX u hu ↦ ?_⟩
  have hq : |(1 + Λ) / (1 + Λ')| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_one (by linarith)]
    linarith
  have hu' : u * ((1 + Λ) / (1 + Λ')) ∈ Icc (-1 : ℝ) 1 := by
    refine abs_le.1 ?_
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 hu) (abs_nonneg _) hq
  have e : u * ((1 + Λ) / (1 + Λ')) * b s / (1 + Λ) = u * b s / (1 + Λ') := by
    field_simp
  exact e ▸ h.2 X hX _ hu'

/-- The multiples which are enough form a convex set. -/
theorem convex_setOf_isFlatEnough (s : S) : Convex ℝ {Λ | IsFlatEnough U lo hi b s Λ} :=
  OrdConnected.convex ⟨fun _ ha _ _ _ hc ↦ IsFlatEnough.mono ha hc.1⟩

variable [TopologicalSpace S]

/-- Being enough is open. -/
theorem isOpen_setOf_isFlatEnough (hU : IsOpen U) (hlo : Continuous lo) (hhi : Continuous hi)
    (hb : Continuous b) : IsOpen {q : S × ℝ | IsFlatEnough U lo hi b q.1 q.2} := by
  refine isOpen_iff_eventually.2 fun q hq ↦ ?_
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  have hin : ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ᶠ z : (S × ℝ) × ℝ × ℝ in 𝓝 (q, y),
      ((z.1.1, lo z.1.1 + z.2.1 * (hi z.1.1 - lo z.1.1)), z.2.2 * b z.1.1 / (1 + z.1.2)) ∈ U := by
    intro y hy
    refine ContinuousAt.eventually_mem ?_ (hU.mem_nhds (hq.2 _ ?_ _ hy.2))
    · refine ContinuousAt.prodMk (by fun_prop) (ContinuousAt.div₀ (by fun_prop) (by fun_prop) ?_)
      have := hq.1
      linarith
    · rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨y.1, hy.1, by simp⟩
  filter_upwards [hK.eventually_forall_of_forall_eventually (P := fun (z : S × ℝ) (y : ℝ × ℝ) ↦
      ((z.1, lo z.1 + y.1 * (hi z.1 - lo z.1)), y.2 * b z.1 / (1 + z.2)) ∈ U) hin,
    continuous_snd.continuousAt.eventually (isOpen_Ioi.mem_nhds hq.1)] with z hz hz0
  refine ⟨hz0, fun X hX u hu ↦ ?_⟩
  rw [← segment_eq_uIcc, segment_eq_image'] at hX
  obtain ⟨t, ht, rfl⟩ := hX
  simpa using hz (t, u) ⟨ht, hu⟩

/-- **Some multiple is enough** when no second derivative is allowed all along the part. -/
theorem exists_isFlatEnough (hU : IsOpen U) {s : S}
    (h0 : ∀ X ∈ uIcc (lo s) (hi s), ((s, X), (0 : ℝ)) ∈ U) :
    ∃ Λ, IsFlatEnough U lo hi b s Λ := by
  have hK := (isCompact_uIcc (a := lo s) (b := hi s)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  have hin : ∀ y ∈ uIcc (lo s) (hi s) ×ˢ Icc (-1 : ℝ) 1, ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, y),
      ((s, z.2.1), z.2.2 * b s * z.1) ∈ U := fun y hy ↦
    ContinuousAt.eventually_mem (by fun_prop) (hU.mem_nhds (by simpa using h0 _ hy.1))
  obtain ⟨ε, hε, hmem⟩ := ((hK.eventually_forall_of_forall_eventually
      (P := fun (z : ℝ) (y : ℝ × ℝ) ↦ ((s, y.1), y.2 * b s * z) ∈ U) hin).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))) |>.exists
  refine ⟨ε⁻¹ - 1, by linarith [(one_lt_inv₀ hmem.1).2 hmem.2], fun X hX u hu ↦ ?_⟩
  rw [add_sub_cancel, div_inv_eq_mul]
  exact hε (X, u) ⟨hX, hu⟩

end Large

end TangleGeneral.Higher
