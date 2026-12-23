import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.SheetCells

/-!
# Monotone functions between two bands

A function of height and time which is monotone in height over an interval interpolates with the
band between its two ends: the convex combinations have `0` as a regular value.

## Main results

* `Bord2.isRegularFunction_of_eventuallyEq`, `Bord2.isRegularFunction_birth`.
* `Bord2.isRegularFunction_combination_band`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

open Real (smoothTransition)

/-- A function which near each of its zeros is a regular function is regular. -/
theorem isRegularFunction_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (h : ∀ x, F x = 0 → ∃ G, IsRegularFunction G ∧ F =ᶠ[𝓝 x] G) : IsRegularFunction F :=
  ⟨hF, fun x hx ↦ by
    obtain ⟨G, hG, he⟩ := h x hx
    rw [he.fderiv_eq]
    exact hG.fderiv_ne_zero x (he.self_of_nhds ▸ hx)⟩

theorem deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv smoothTransition x :=
  smoothTransition.monotone.deriv_nonneg

/-- The derivatives along the two axes of a function of two variables. -/
theorem hasDerivAt_slices {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (s t : ℝ) :
    HasDerivAt (fun s' ↦ F (s', t)) (fderiv ℝ F (s, t) (1, 0)) s ∧
      HasDerivAt (fun t' ↦ F (s, t')) (fderiv ℝ F (s, t) (0, 1)) t :=
  ⟨(hF.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)),
    (hF.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))⟩

/-- A function growing from a non-zero constant in the shape of another is regular. -/
theorem isRegularFunction_birth {c : ℝ} (hc : c ≠ 0) {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (h : ∀ t, P t = -c → deriv P t ≠ 0) :
    IsRegularFunction fun x : ℝ × ℝ ↦ c + smoothTransition x.1 * P x.2 := by
  have hF : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ c + smoothTransition x.1 * P x.2 :=
    contDiff_const.add ((smoothTransition.contDiff.comp contDiff_fst).mul (hP.comp contDiff_snd))
  refine ⟨hF, fun ⟨s, t⟩ hx h0 ↦ ?_⟩
  obtain ⟨hs, ht⟩ := hasDerivAt_slices hF s t
  rw [h0] at hs ht
  have hσ := (smoothTransition.contDiff (n := ⊤)).differentiable (by simp) s
  have e₁ := hs.unique ((hσ.hasDerivAt.mul_const (P t)).const_add c)
  have e₂ := ht.unique (((hP.differentiable (by simp) t).hasDerivAt.const_mul
    (smoothTransition s)).const_add c)
  simp only [zero_apply] at e₁ e₂
  simp only at hx
  by_cases hs' : s ∈ Ioo (0 : ℝ) 1
  · rcases mul_eq_zero.1 e₁.symm with e | e
    · exact (deriv_smoothTransition_pos hs'.1 hs'.2).ne' e
    · rw [e] at hx
      exact hc (by linarith)
  · rcases not_and_or.1 hs' with h' | h' <;> rw [not_lt] at h'
    · rw [smoothTransition.zero_of_nonpos h'] at hx
      exact hc (by linarith)
    · rw [smoothTransition.one_of_one_le h'] at hx e₂
      exact h t (by linarith) (by linarith)

variable {F Z : ℝ × ℝ → ℝ} {g₀ g₁ : ℝ → ℝ} {a b κ : ℝ}

/-- A monotone function and the band between its ends have regular convex combinations. -/
theorem isRegularFunction_combination_band (hF : IsRegularFunction F) (hZ : ContDiff ℝ ∞ Z)
    (hg₀ : ContDiff ℝ ∞ g₀) (hg₁ : ContDiff ℝ ∞ g₁) (hab : a < b)
    (hin : ∀ s ∈ Icc a b, ∀ t,
      Z (s, t) = g₀ t + smoothTransition ((s - a) / (b - a)) * (g₁ t - g₀ t))
    (hout : ∀ s ∉ Ioo a b, ∀ t, F (s, t) = Z (s, t))
    (hκ : κ ≠ 0) (hmono : ∀ s ∈ Ioo a b, ∀ t, 0 ≤ κ * fderiv ℝ F (s, t) (1, 0))
    (hr₀ : ∀ t, g₀ t = 0 → deriv g₀ t ≠ 0) (hr₁ : ∀ t, g₁ t = 0 → deriv g₁ t ≠ 0)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsRegularFunction fun x ↦ (1 - c) * F x + c * Z x := by
  set K := fun x ↦ (1 - c) * F x + c * Z x
  have hK : ContDiff ℝ ∞ K := (contDiff_const.mul hF.contDiff).add (contDiff_const.mul hZ)
  refine ⟨hK, fun ⟨s, t⟩ hx h0 ↦ ?_⟩
  by_cases hsI : s ∈ Icc a b
  swap
  · have he : K =ᶠ[𝓝 (s, t)] F := by
      filter_upwards [(continuous_fst.tendsto (s, t)).eventually
        (isClosed_Icc.isOpen_compl.mem_nhds hsI)] with y hy
      show (1 - c) * F y + c * Z y = F y
      rw [← hout y.1 (fun h ↦ hy ⟨h.1.le, h.2.le⟩) y.2]
      ring
    exact hF.fderiv_ne_zero (s, t) (he.self_of_nhds.symm.trans hx)
      ((he.fderiv_eq (𝕜 := ℝ)).symm.trans h0)
  have hKt : HasDerivAt (fun t' ↦ K (s, t')) 0 t := by
    simpa [h0] using (hasDerivAt_slices hK s t).2
  have hend : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∀ t, g t = 0 → deriv g t ≠ 0) →
      (∀ t', F (s, t') = g t' ∧ Z (s, t') = g t') → False := fun g hg hr e ↦ by
    have e' : (fun t' ↦ K (s, t')) = g := funext fun t' ↦ by
      simp only [K, (e t').1, (e t').2]
      ring
    rw [e'] at hKt
    exact hr t ((congrFun e' t).symm.trans hx) hKt.deriv
  rcases hsI.1.eq_or_lt with rfl | hsa
  · refine hend g₀ hg₀ hr₀ fun t' ↦ ?_
    have e := hin a hsI t'
    simp only [sub_self, zero_div, smoothTransition.zero, zero_mul, add_zero] at e
    exact ⟨(hout a (fun h ↦ h.1.false) t').trans e, e⟩
  rcases hsI.2.eq_or_lt with rfl | hsb
  · refine hend g₁ hg₁ hr₁ fun t' ↦ ?_
    have e := hin s hsI t'
    rw [div_self (sub_ne_zero.2 hab.ne'), smoothTransition.one] at e
    exact ⟨(hout s (fun h ↦ h.2.false) t').trans (e.trans (by ring)), e.trans (by ring)⟩
  have hmon : ∀ t', κ * g₀ t' ≤ κ * F (s, t') ∧ κ * F (s, t') ≤ κ * g₁ t' := fun t' ↦ by
    have hm : MonotoneOn (fun s' ↦ κ * F (s', t')) (Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun s' _ ↦
          ((hasDerivAt_slices hF.contDiff s' t').1.const_mul κ).continuousAt.continuousWithinAt)
        (fun s' _ ↦
          ((hasDerivAt_slices hF.contDiff s' t').1.const_mul κ).differentiableAt
            |>.differentiableWithinAt)
        (fun s' hs' ↦ by
          rw [interior_Icc] at hs'
          rw [((hasDerivAt_slices hF.contDiff s' t').1.const_mul κ).deriv]
          exact hmono s' hs' t')
    have h₁ := hm (left_mem_Icc.2 hab.le) ⟨hsa.le, hsb.le⟩ hsa.le
    have h₂ := hm ⟨hsa.le, hsb.le⟩ (right_mem_Icc.2 hab.le) hsb.le
    simp only at h₁ h₂
    rw [hout a (fun h ↦ h.1.false), hin a (left_mem_Icc.2 hab.le)] at h₁
    rw [hout b (fun h ↦ h.2.false), hin b (right_mem_Icc.2 hab.le)] at h₂
    simp only [sub_self, zero_div, smoothTransition.zero, zero_mul, add_zero] at h₁
    rw [div_self (sub_ne_zero.2 hab.ne'), smoothTransition.one] at h₂
    exact ⟨h₁, h₂.trans_eq (by ring)⟩
  have hZs : HasDerivAt (fun s' ↦ Z (s', t))
      (deriv smoothTransition ((s - a) / (b - a)) * (1 / (b - a)) * (g₁ t - g₀ t)) s := by
    have := ((((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt).comp s
      (((hasDerivAt_id s).sub_const a).div_const (b - a))).mul_const (g₁ t - g₀ t)
      |>.const_add (g₀ t)
    exact this.congr_of_eventuallyEq (((eventually_gt_nhds hsa).and (eventually_lt_nhds hsb)).mono
      fun s' hs' ↦ hin s' ⟨hs'.1.le, hs'.2.le⟩ t)
  by_cases hΔ : g₁ t = g₀ t
  · have eF : F (s, t) = g₀ t := mul_left_cancel₀ hκ
      (le_antisymm ((hmon t).2.trans_eq (by rw [hΔ])) (hmon t).1)
    have ht₀ := (hg₀.differentiable (by simp) t).hasDerivAt
    have hF' := (hasDerivAt_slices hF.contDiff s t).2
    have m₁ : IsLocalMin (fun t' ↦ κ * (F (s, t') - g₀ t')) t :=
      Eventually.of_forall fun t' ↦ by simp only [eF, sub_self, mul_zero]; nlinarith [(hmon t').1]
    have d₁ := m₁.hasDerivAt_eq_zero ((hF'.sub ht₀).const_mul κ)
    have hg' := (hg₁.differentiable (by simp) t).hasDerivAt
    have m₂ : IsLocalMin (fun t' ↦ κ * (g₁ t' - g₀ t')) t :=
      Eventually.of_forall fun t' ↦ by
        simp only [hΔ, sub_self, mul_zero]; nlinarith [(hmon t').1, (hmon t').2]
    have d₂ := m₂.hasDerivAt_eq_zero ((hg'.sub ht₀).const_mul κ)
    have hZt : HasDerivAt (fun t' ↦ Z (s, t'))
        (deriv g₀ t + smoothTransition ((s - a) / (b - a)) * (deriv g₁ t - deriv g₀ t)) t :=
      (ht₀.add ((hg'.sub ht₀).const_mul _)).congr_of_eventuallyEq
        (Eventually.of_forall fun t' ↦ hin s hsI t')
    have e := hKt.unique ((hF'.const_mul (1 - c)).add (hZt.const_mul c))
    rw [sub_eq_zero.1 ((mul_eq_zero.1 d₁).resolve_left hκ),
      sub_eq_zero.1 ((mul_eq_zero.1 d₂).resolve_left hκ)] at e
    refine hr₀ t ?_ (by linarith)
    simp only [K, eF, hin s hsI t, hΔ, sub_self, mul_zero, add_zero] at hx
    linarith
  · rcases eq_or_lt_of_le hc.1 with rfl | hc0
    · have eK : K = F := funext fun y ↦ by simp [K]
      exact hF.fderiv_ne_zero (s, t) (eK ▸ hx) (eK ▸ h0)
    · have e := ((hasDerivAt_slices hK s t).1).unique
        (((hasDerivAt_slices hF.contDiff s t).1.const_mul (1 - c)).add (hZs.const_mul c))
      simp only [h0, zero_apply] at e
      have hpos : 0 < κ * (g₁ t - g₀ t) := by
        have h' : κ * g₀ t ≤ κ * g₁ t := (hmon t).1.trans (hmon t).2
        have hne : κ * (g₁ t - g₀ t) ≠ 0 := mul_ne_zero hκ (sub_ne_zero.2 hΔ)
        exact lt_of_le_of_ne (by linarith) hne.symm
      have hw : 0 < deriv smoothTransition ((s - a) / (b - a)) * (1 / (b - a)) :=
        mul_pos (deriv_smoothTransition_pos (div_pos (by linarith) (by linarith))
          ((div_lt_one (by linarith)).2 (by linarith))) (one_div_pos.2 (by linarith))
      have h1 := mul_nonneg (sub_nonneg.2 hc.2) (hmono s ⟨hsa, hsb⟩ t)
      have h2 := mul_pos hc0 (mul_pos hw hpos)
      have := congrArg (κ * ·) e
      simp only [mul_zero] at this
      linarith

/-- The combination of two bands is the band of the combination. -/
theorem sheet_combination (F Z : ℝ × ℝ → ℝ) (c : ℝ) :
    (fun x ↦ (1 - c) * sheet F x + c * sheet Z x) = sheet fun x ↦ (1 - c) * F x + c * Z x :=
  funext fun x ↦ by unfold sheet; ring

end Canon.Bord2
