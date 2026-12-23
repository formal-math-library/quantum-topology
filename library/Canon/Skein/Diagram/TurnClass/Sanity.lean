import Canon.Skein.Diagram.Taut
import Canon.Skein.Diagram.Taut.Sanity

namespace CurveDiagram

open Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P}

/-- The closed disc of radius `r > 0` about `c ∈ ℂ` is a closed disc: the image of the unit disc
under `z ↦ c + z r`. -/
theorem isClosedDisc_closedBall_complex (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsClosedDisc ℂ (Metric.closedBall c r) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨fun z ↦ c + (z : ℂ) * r, ?_, ?_⟩
  · convert ((Homeomorph.addLeft c).isEmbedding.comp
      (Homeomorph.mulRight₀ (r : ℂ) hr').isEmbedding).comp IsEmbedding.subtypeVal using 1
    exact funext fun z ↦ rfl
  · ext w
    simp only [mem_range, Subtype.exists, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith [norm_nonneg z]
    · intro hw
      refine ⟨(w - c) / r, ?_, by rw [div_mul_cancel₀ _ hr', add_sub_cancel]⟩
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact (div_le_one hr).2 hw

/-- The closed disc of radius `3/4` about the mark `1` of that plane meets the marks `{0, 1}` in
`1` alone. -/
theorem marks_inter_closedBall_one_threeQuarters :
    ↑({0, 1} : Finset ℂ) ∩ Metric.closedBall (1 : ℂ) (3 / 4) =
      {straightArc.curve straightArcFwd.comp straightArcFwd.tgt} := by
  change _ = {straightArc.curve (.inl (0 : Fin 1)) 1}
  rw [curve_straightArc_one]
  ext w
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_insert_iff,
    mem_singleton_iff, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨rfl | rfl, hw⟩
    · norm_num at hw
    · rfl
  · rintro rfl
    norm_num

/-- A path of `ℂ` that avoids `1`, moved by `-1` into `ℂ \ {0}`. -/
noncomputable def shiftPath {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ 1) :
    Path (⟨x - 1, sub_ne_zero.2 fun h ↦ hγ 0 (γ.source.trans h)⟩ : {z : ℂ // z ≠ 0})
      ⟨y - 1, sub_ne_zero.2 fun h ↦ hγ 1 (γ.target.trans h)⟩ where
  toFun t := ⟨γ t - 1, sub_ne_zero.2 (hγ t)⟩
  continuous_toFun := (γ.continuous.sub continuous_const).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- Moving by `-1` commutes with concatenation. -/
theorem shiftPath_trans {x y z : ℂ} (γ : Path x y) (γ' : Path y z) (h : ∀ t, γ t ≠ 1)
    (h' : ∀ t, γ' t ≠ 1) (h'' : ∀ t, (γ.trans γ') t ≠ 1) :
    shiftPath (γ.trans γ') h'' = (shiftPath γ h).trans (shiftPath γ' h') := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change (γ.trans γ') t - 1 = (((shiftPath γ h).trans (shiftPath γ' h')) t : ℂ)
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- A logarithm of `z - 1`, continuous on the half-plane `re z < 1`. -/
noncomputable def logShift (z : ℂ) : ℂ := Complex.log (1 - z) + Real.pi * Complex.I

/-- `logShift z` is a logarithm of `z - 1`. -/
theorem exp_logShift {z : ℂ} (hz : z ≠ 1) : Complex.exp (logShift z) = z - 1 := by
  rw [logShift, Complex.exp_add, Complex.exp_log (sub_ne_zero.2 hz.symm), Complex.exp_pi_mul_I]
  ring

/-- The end of the lift through `exp` of a path `ρ` of `ℂ \ {0}`, started at `e`. -/
noncomputable def liftEnd {a b : {z : ℂ // z ≠ 0}} (ρ : Path a b) (e : ℂ)
    (he : Complex.exp e = a) : ℂ :=
  Complex.isCoveringMap_exp.liftPath ρ e (ρ.source.trans (Subtype.ext he.symm)) 1

/-- The end of a lift lies over the end of the path. -/
theorem exp_liftEnd {a b : {z : ℂ // z ≠ 0}} (ρ : Path a b) (e : ℂ) (he : Complex.exp e = a) :
    Complex.exp (liftEnd ρ e he) = b := by
  have h := congrArg Subtype.val (congr_fun (Complex.isCoveringMap_exp.liftPath_lifts
    (ρ : C(unitInterval, {z : ℂ // z ≠ 0})) e (ρ.source.trans (Subtype.ext he.symm))) 1)
  exact h.trans (congrArg Subtype.val ρ.target)

/-- The end of a lift depends on the starting point only. -/
theorem liftEnd_congr {a b : {z : ℂ // z ≠ 0}} (ρ : Path a b) {e e' : ℂ}
    (he : Complex.exp e = a) (he' : Complex.exp e' = a) (h : e = e') :
    liftEnd ρ e he = liftEnd ρ e' he' := by
  subst h
  rfl

/-- Equal paths have lifts with the same end. -/
theorem liftEnd_congr_path {a b : {z : ℂ // z ≠ 0}} {ρ ρ' : Path a b} (h : ρ = ρ') (e : ℂ)
    (he : Complex.exp e = a) : liftEnd ρ e he = liftEnd ρ' e he := by
  subst h
  rfl

/-- The lift of a concatenation ends where the lift of the second path, started at the end of the
lift of the first, ends. -/
theorem liftEnd_trans {a b c : {z : ℂ // z ≠ 0}} (ρ : Path a b) (ρ' : Path b c) (e : ℂ)
    (he : Complex.exp e = a) :
    liftEnd (ρ.trans ρ') e he = liftEnd ρ' (liftEnd ρ e he) (exp_liftEnd ρ e he) := by
  have key := Complex.isCoveringMap_exp.liftPath_trans (e := e)
    (Subtype.ext he.symm : a = ⟨Complex.exp e, Complex.exp_ne_zero e⟩) ρ ρ'
  exact (congrArg (fun P : C(unitInterval, ℂ) ↦ P 1) key).trans (Path.target _)

/-- Starting the lift at `e + c` with `exp c = 1` moves its end by `c`. -/
theorem liftEnd_add {a b : {z : ℂ // z ≠ 0}} (ρ : Path a b) (e c : ℂ) (he : Complex.exp e = a)
    (hc : Complex.exp c = 1) (he' : Complex.exp (e + c) = a) :
    liftEnd ρ (e + c) he' = liftEnd ρ e he + c := by
  have P : (ρ : C(unitInterval, {z : ℂ // z ≠ 0})) 0 =
      ⟨Complex.exp e, Complex.exp_ne_zero _⟩ := ρ.source.trans (Subtype.ext he.symm)
  have P' : (ρ : C(unitInterval, {z : ℂ // z ≠ 0})) 0 =
      ⟨Complex.exp (e + c), Complex.exp_ne_zero _⟩ := ρ.source.trans (Subtype.ext he'.symm)
  have hl : (fun t ↦ Complex.isCoveringMap_exp.liftPath (ρ : C(unitInterval, _)) e P t + c) =
      Complex.isCoveringMap_exp.liftPath (ρ : C(unitInterval, _)) (e + c) P' := by
    rw [Complex.isCoveringMap_exp.eq_liftPath_iff]
    refine ⟨(ContinuousMap.continuous _).add continuous_const,
      funext fun t ↦ Subtype.ext ?_, ?_⟩
    · change Complex.exp (Complex.isCoveringMap_exp.liftPath (ρ : C(unitInterval, _)) e P t + c) =
        ((ρ : C(unitInterval, {z : ℂ // z ≠ 0})) t : ℂ)
      rw [Complex.exp_add, hc, mul_one]
      exact congrArg Subtype.val
        (congr_fun (Complex.isCoveringMap_exp.liftPath_lifts (ρ : C(unitInterval, _)) e P) t)
    · rw [Complex.isCoveringMap_exp.liftPath_zero]
  exact (congr_fun hl 1).symm

/-- On the half-plane `re z < 1` the lift of `γ - 1` is `logShift ∘ γ`. -/
theorem liftEnd_shiftPath_of_re_lt {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ 1)
    (hre : ∀ t, (γ t).re < 1) (he : Complex.exp (logShift x) = x - 1) :
    liftEnd (shiftPath γ hγ) (logShift x) he = logShift y := by
  have h0 : ((shiftPath γ hγ : Path _ _) : C(unitInterval, {z : ℂ // z ≠ 0})) 0 =
      ⟨Complex.exp (logShift x), Complex.exp_ne_zero _⟩ :=
    (shiftPath γ hγ).source.trans (Subtype.ext he.symm)
  have hl : (fun t ↦ logShift (γ t)) =
      Complex.isCoveringMap_exp.liftPath (shiftPath γ hγ) (logShift x) h0 := by
    rw [Complex.isCoveringMap_exp.eq_liftPath_iff]
    refine ⟨?_, funext fun t ↦ Subtype.ext ?_, ?_⟩
    · show Continuous fun t ↦ Complex.log (1 - γ t) + Real.pi * Complex.I
      refine (Continuous.clog (continuous_const.sub γ.continuous) fun t ↦ ?_).add
        continuous_const
      have h1 : 0 < (1 - γ t).re := by
        rw [Complex.sub_re, Complex.one_re]
        linarith [hre t]
      exact Complex.mem_slitPlane_iff.2 (Or.inl h1)
    · exact exp_logShift (hγ t)
    · rw [γ.source]
  have h1 := congr_fun hl 1
  change logShift (γ 1) = liftEnd (shiftPath γ hγ) (logShift x) he at h1
  rw [← h1, γ.target]

/-- Homotopic paths avoiding `1` (the homotopy avoiding `1`) have lifts with the same end. -/
theorem liftEnd_shiftPath_eq_of_homotopy {x y : ℂ} {γ₁ γ₂ : Path x y}
    (F : Path.Homotopy γ₁ γ₂) (hF : ∀ p, F p ≠ 1) (h₁ : ∀ t, γ₁ t ≠ 1) (h₂ : ∀ t, γ₂ t ≠ 1)
    (e : ℂ) (he : Complex.exp e = x - 1) :
    liftEnd (shiftPath γ₁ h₁) e he = liftEnd (shiftPath γ₂ h₂) e he := by
  let G : ContinuousMap.HomotopyRel (shiftPath γ₁ h₁ : C(unitInterval, {z : ℂ // z ≠ 0}))
      (shiftPath γ₂ h₂) {0, 1} :=
    { toFun := fun p ↦ ⟨F p - 1, sub_ne_zero.2 (hF p)⟩
      continuous_toFun := (F.continuous.sub continuous_const).subtype_mk _
      map_zero_left := fun t ↦ Subtype.ext (congrArg (· - 1) (F.apply_zero t))
      map_one_left := fun t ↦ Subtype.ext (congrArg (· - 1) (F.apply_one t))
      prop' := fun t s hs ↦ by
        rcases hs with rfl | rfl
        · exact Subtype.ext (congrArg (· - 1) ((F.source t).trans γ₁.source.symm))
        · exact Subtype.ext (congrArg (· - 1) ((F.target t).trans γ₁.target.symm)) }
  exact Complex.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel ⟨G⟩ e _ _

/-- The winding of a path that avoids `1`: the end of the lift of `γ - 1` through `exp` from
`logShift x`, less `logShift y`. -/
noncomputable def wind {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ 1) : ℂ :=
  liftEnd (shiftPath γ hγ) (logShift x) (exp_logShift (by simpa using hγ 0)) - logShift y

/-- The winding is a multiple of `2πi`: its exponential is `1`. -/
theorem exp_wind {x y : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ 1) :
    Complex.exp (wind γ hγ) = 1 := by
  have hy : y ≠ 1 := by simpa using hγ 1
  rw [wind, Complex.exp_sub, exp_liftEnd, exp_logShift hy]
  exact div_self (sub_ne_zero.2 hy)

/-- A point left of the line `re z = 1` is not `1`. -/
theorem ne_one_of_re_lt {z : ℂ} (h : z.re < 1) : z ≠ 1 := fun e ↦ by
  rw [e, Complex.one_re] at h
  exact lt_irrefl _ h

/-- The winding is unchanged by a homotopy, avoiding `1`, to a path run along two tails left of
`1` and another path. -/
theorem wind_eq_of_homotopy_trans {x₀ x₁ y₁ y₀ : ℂ} (γ : Path x₀ y₀) (γ' : Path x₁ y₁)
    (t₁ : Path x₀ x₁) (t₂ : Path y₁ y₀) (hγ : ∀ t, γ t ≠ 1) (hγ' : ∀ t, γ' t ≠ 1)
    (r₁ : ∀ t, (t₁ t).re < 1) (r₂ : ∀ t, (t₂ t).re < 1)
    (F : Path.Homotopy γ (t₁.trans (γ'.trans t₂))) (hF : ∀ p, F p ≠ 1) :
    wind γ hγ = wind γ' hγ' := by
  have n₁ : ∀ t, t₁ t ≠ 1 := fun t ↦ ne_one_of_re_lt (r₁ t)
  have n₂ : ∀ t, t₂ t ≠ 1 := fun t ↦ ne_one_of_re_lt (r₂ t)
  have nQ' : ∀ t, (γ'.trans t₂) t ≠ 1 := fun t ↦ by
    rw [Path.trans_apply]
    split_ifs
    exacts [hγ' _, n₂ _]
  have nQ : ∀ t, (t₁.trans (γ'.trans t₂)) t ≠ 1 := fun t ↦ by
    rw [Path.trans_apply]
    split_ifs
    exacts [n₁ _, nQ' _]
  have hx₀ : x₀ ≠ 1 := by simpa using hγ 0
  have hx₁ : x₁ ≠ 1 := by simpa using hγ' 0
  have hy₁ : y₁ ≠ 1 := by simpa using hγ' 1
  have e₀ := exp_logShift hx₀
  have s1 : liftEnd (shiftPath γ hγ) (logShift x₀) e₀ =
      liftEnd (shiftPath (t₁.trans (γ'.trans t₂)) nQ) (logShift x₀) e₀ :=
    liftEnd_shiftPath_eq_of_homotopy F hF _ _ _ e₀
  have s2 : liftEnd (shiftPath (t₁.trans (γ'.trans t₂)) nQ) (logShift x₀) e₀ =
      liftEnd (shiftPath t₂ n₂) (liftEnd (shiftPath γ' hγ')
        (liftEnd (shiftPath t₁ n₁) (logShift x₀) e₀) (exp_liftEnd _ _ _))
        (exp_liftEnd _ _ _) := by
    rw [liftEnd_congr_path (shiftPath_trans t₁ _ n₁ nQ' nQ), liftEnd_trans,
      liftEnd_congr_path (shiftPath_trans γ' t₂ hγ' n₂ nQ'), liftEnd_trans]
  have s3 : liftEnd (shiftPath t₁ n₁) (logShift x₀) e₀ = logShift x₁ :=
    liftEnd_shiftPath_of_re_lt t₁ n₁ r₁ e₀
  have s4 : liftEnd (shiftPath γ' hγ') (liftEnd (shiftPath t₁ n₁) (logShift x₀) e₀)
      (exp_liftEnd _ _ _) = logShift y₁ + wind γ' hγ' :=
    (liftEnd_congr (shiftPath γ' hγ') _ (exp_logShift hx₁) s3).trans
      (add_sub_cancel (logShift y₁) _).symm
  have hy₁' : Complex.exp (logShift y₁ + wind γ' hγ') = y₁ - 1 := by
    rw [Complex.exp_add, exp_logShift hy₁, exp_wind, mul_one]
  have s5 := (liftEnd_congr (shiftPath t₂ n₂) (exp_liftEnd _ _ _) hy₁' s4).trans
    ((liftEnd_add (shiftPath t₂ n₂) (logShift y₁) _ (exp_logShift hy₁) (exp_wind γ' hγ')
      hy₁').trans (congrArg (· + wind γ' hγ')
        (liftEnd_shiftPath_of_re_lt t₂ n₂ r₂ (exp_logShift hy₁))))
  change liftEnd (shiftPath γ hγ) (logShift x₀) e₀ - logShift y₀ = wind γ' hγ'
  rw [s1, s2, s5]
  ring

/-- Before the parameter `1` the straight arc lies left of the mark `1`. -/
theorem re_curve_straightArc_lt {s : ℝ} (hs : s < 1) :
    (straightArc.curve (.inl (0 : Fin 1)) s).re < 1 := by
  change ((projIcc 0 1 zero_le_one s : ℝ) : ℂ).re < 1
  rw [Complex.ofReal_re, coe_projIcc]
  exact max_lt zero_lt_one (min_lt_of_right_lt hs)

/-- The lift of the spiral: `log (1/8) + t log 2 + (π + 2πt) i`. -/
noncomputable def spiralLift (t : ℝ) : ℂ :=
  ((Real.log (1 / 8) + t * Real.log 2 : ℝ) : ℂ) +
    ((Real.pi + 2 * Real.pi * t : ℝ) : ℂ) * Complex.I

/-- The spiral from `7/8` to `3/4` once round the mark `1`: `1 + exp (spiralLift t)`. -/
noncomputable def spiral : Path (straightArc.curve (.inl (0 : Fin 1)) (7 / 8))
    (straightArc.curve (.inl (0 : Fin 1)) (3 / 4)) where
  toFun t := 1 + Complex.exp (spiralLift t)
  continuous_toFun := by unfold spiralLift; fun_prop
  source' := by
    rw [curve_straightArc ⟨by norm_num, by norm_num⟩]
    rw [Set.Icc.coe_zero, spiralLift, zero_mul, add_zero, mul_zero, add_zero, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 8), Complex.exp_pi_mul_I]
    push_cast
    ring
  target' := by
    rw [curve_straightArc ⟨by norm_num, by norm_num⟩]
    have h3 : ((Real.pi + 2 * Real.pi * 1 : ℝ) : ℂ) * Complex.I =
        Real.pi * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [Set.Icc.coe_one, spiralLift, one_mul, h3, Complex.exp_add, Complex.exp_add,
      Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, ← Complex.ofReal_exp, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 1 / 8), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    push_cast
    ring

/-- The spiral is `1 + exp (spiralLift t)`. -/
theorem spiral_apply (t : unitInterval) : spiral t = 1 + Complex.exp (spiralLift t) := rfl

/-- The spiral's distance from the mark `1` grows from `1/8` to `1/4`. -/
theorem norm_spiral_sub_one (t : unitInterval) :
    ‖spiral t - 1‖ = Real.exp (Real.log (1 / 8) + t * Real.log 2) := by
  rw [spiral_apply, add_sub_cancel_left, Complex.norm_exp, spiralLift, Complex.add_re,
    Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

/-- The spiral stays within `1/4` of the mark `1`. -/
theorem norm_spiral_sub_one_le (t : unitInterval) : ‖spiral t - 1‖ ≤ 1 / 4 := by
  rw [norm_spiral_sub_one]
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have t1 : (t : ℝ) ≤ 1 := t.2.2
  calc Real.exp (Real.log (1 / 8) + t * Real.log 2)
      ≤ Real.exp (Real.log (1 / 8) + Real.log 2) := Real.exp_le_exp.2 (by nlinarith)
    _ = 1 / 4 := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 8),
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num

end CurveDiagram
