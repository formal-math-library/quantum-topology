import Canon.Braid.Homological.Cover
import Canon.Braid.Homological.DiscRepresentation.Sanity
import Canon.Lemmas.BraidGroup.LoopDegree
import Canon.StandardForms.LawrenceKrammer
import Mathlib.Analysis.Complex.Exponential

/-!
# Tests for arcs of pairs of points

The arc `{α, β}` does not depend on the order of the two paths and determines them as an
unordered pair at each time; the functions that define the Lawrence–Krammer covering take the
expected values along it; in the disc without punctures a sliding point gives an arc that is not
closed, with its two end configurations in the right order, and half a turn of a diameter gives
a closed one although neither point returns.  The homomorphism `φ` is computed from continuous
logarithms; at the base pair a turn round the puncture gives `q`, a counterclockwise exchange
gives `t`, so it is onto for one puncture and its first exponent vanishes without punctures.
-/

namespace StandardForms.LawrenceKrammer.Sanity

open Braid

variable (P : Finset (Metric.ball (0 : ℂ) 1))
  (α β : C(unitInterval, Metric.closedBall (0 : ℂ) 1))
  (hα : ∀ s, ∀ p ∈ P, (α s : ℂ) ≠ (p : ℂ)) (hβ : ∀ s, ∀ p ∈ P, (β s : ℂ) ≠ (p : ℂ))
  (h : ∀ s, α s ≠ β s)

/-- The order of the two paths does not matter. -/
theorem pairArc_comm (s : unitInterval) :
    pairArc P α β hα hβ h s = pairArc P β α hβ hα (fun t => (h t).symm) s :=
  Quotient.sound (Or.inr rfl)

/-- Equal configurations have the same two points. -/
theorem pairArc_eq_iff {s s' : unitInterval} :
    pairArc P α β hα hβ h s = pairArc P α β hα hβ h s' ↔
      (α s = α s' ∧ β s = β s') ∨ (α s = β s' ∧ β s = α s') := by
  constructor
  · intro e
    rcases Quotient.exact e with e | e
    · exact Or.inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    · exact Or.inr ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rintro (⟨e₁, e₂⟩ | ⟨e₁, e₂⟩)
    · exact Quotient.sound (Or.inl (Prod.ext e₁ e₂))
    · exact Quotient.sound (Or.inr (Prod.ext e₁ e₂))

/-- The squared difference along the arc. -/
theorem sepSq_pairArc (s : unitInterval) :
    PairConfig.sepSq P (pairArc P α β hα hβ h s) = ((α s : ℂ) - β s) ^ 2 :=
  rfl

/-- The product of the differences with the punctures along the arc. -/
theorem punctureProd_pairArc (s : unitInterval) :
    PairConfig.punctureProd P (pairArc P α β hα hβ h s) =
      ∏ p ∈ P, ((α s : ℂ) - p) * ((β s : ℂ) - p) :=
  rfl

/-- Comparison with `BraidGroup.pairPath`, the same notation for the configuration space of a
marked disc: the identification of the two spaces carries one arc to the other. -/
theorem configHomeo_pairArc (s : unitInterval) :
    ∃ (a b : C(unitInterval, ↥(Metric.closedBall (0 : ℂ) 1 \
        ((MarkedDiscSanity.ofUnitDisc P).marks : Set ℂ))))
      (hab : ∀ t, a t ≠ b t),
      (∀ t, (a t : ℂ) = α t ∧ (b t : ℂ) = β t) ∧
      MarkedDiscSanity.configHomeo P (pairArc P α β hα hβ h s) =
        _root_.BraidGroup.pairPath a b hab s := by
  have hm : ∀ (γ : C(unitInterval, Metric.closedBall (0 : ℂ) 1)),
      (∀ t, ∀ p ∈ P, (γ t : ℂ) ≠ (p : ℂ)) →
        ∀ t, (γ t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 \
          ((MarkedDiscSanity.ofUnitDisc P).marks : Set ℂ) := fun γ hγ t =>
    ⟨(γ t).2, fun hc => by
      obtain ⟨p, hp, e⟩ := (MarkedDiscSanity.mem_marks P _).1 hc
      exact hγ t p hp e.symm⟩
  refine ⟨⟨fun t => ⟨α t, hm α hα t⟩, by fun_prop⟩, ⟨fun t => ⟨β t, hm β hβ t⟩, by fun_prop⟩,
    fun t e => h t (Subtype.ext (congrArg (fun z : ↥(Metric.closedBall (0 : ℂ) 1 \
      ((MarkedDiscSanity.ofUnitDisc P).marks : Set ℂ)) => (z : ℂ)) e)), fun t => ⟨rfl, rfl⟩, rfl⟩

/-- A point sliding from `0` to `1/2`. -/
noncomputable def slide : C(unitInterval, Metric.closedBall (0 : ℂ) 1) where
  toFun s := ⟨((s / 2 : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := s.2.1; positivity)]
    linarith [s.2.2]⟩
  continuous_toFun := by fun_prop

/-- The fixed point `-1/2`. -/
noncomputable def still : C(unitInterval, Metric.closedBall (0 : ℂ) 1) :=
  .const _ ⟨-1 / 2, by norm_num⟩

/-- The sliding point never meets the fixed one. -/
theorem slide_ne_still (s : unitInterval) : slide s ≠ still s := by
  intro e
  have h : ((s : ℝ) / 2) = -1 / 2 := by
    simpa [slide, still] using congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) e
  linarith [s.2.1]

/-- The arc of the sliding point and the fixed one, without punctures. -/
noncomputable def slideArc : C(unitInterval, PairConfig (∅ : Finset (Metric.ball (0 : ℂ) 1))) :=
  pairArc ∅ slide still (by simp) (by simp) slide_ne_still

/-- The arc starts with the two points at distance `1/2`. -/
theorem sepSq_slideArc_zero : PairConfig.sepSq ∅ (slideArc 0) = 1 / 4 := by
  rw [slideArc, sepSq_pairArc]
  norm_num [slide, still]

/-- It ends with them at distance `1`. -/
theorem sepSq_slideArc_one : PairConfig.sepSq ∅ (slideArc 1) = 1 := by
  rw [slideArc, sepSq_pairArc]
  norm_num [slide, still]

/-- Non-example: the arc is not closed. -/
theorem slideArc_zero_ne_one : slideArc 0 ≠ slideArc 1 := fun e => by
  have := (sepSq_slideArc_zero.symm.trans (congrArg _ e)).trans sepSq_slideArc_one
  norm_num at this

/-- One end of a diameter of length one, turned counterclockwise by half a turn; `c = ±1/2`
chooses the end. -/
noncomputable def turn (c : ℝ) (hc : |c| = 1 / 2) :
    C(unitInterval, Metric.closedBall (0 : ℂ) 1) where
  toFun s := ⟨c * Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, hc]
    norm_num⟩
  continuous_toFun := by fun_prop

/-- The two ends never meet. -/
theorem turn_ne (s : unitInterval) :
    turn (1 / 2) (by norm_num) s ≠ turn (-1 / 2) (by norm_num) s := by
  intro e
  have h := congrArg Subtype.val e
  simp [turn] at h
  norm_num at h

/-- Example: half a turn of the diameter is a closed arc of pairs. -/
theorem halfTurn_closed :
    pairArc ∅ (turn (1 / 2) (by norm_num)) (turn (-1 / 2) (by norm_num)) (by simp) (by simp)
        turn_ne 0 =
      pairArc ∅ (turn (1 / 2) (by norm_num)) (turn (-1 / 2) (by norm_num)) (by simp) (by simp)
        turn_ne 1 := by
  rw [pairArc_eq_iff]
  refine Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    simp [turn, Complex.exp_pi_mul_I] <;> norm_num

/-- The puncture at the centre. -/
noncomputable def centre : Finset (Metric.ball (0 : ℂ) 1) := {⟨0, by norm_num⟩}

/-- A point running once round the centre on the circle of radius `1/4`. -/
noncomputable def orbit : C(unitInterval, Metric.closedBall (0 : ℂ) 1) where
  toFun s := ⟨(1 / 4 : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num⟩
  continuous_toFun := by fun_prop

/-- The orbit avoids the centre. -/
theorem orbit_avoids (s : unitInterval) : ∀ p ∈ centre, (orbit s : ℂ) ≠ (p : ℂ) := by
  simp [centre, orbit, Complex.exp_ne_zero]

/-- The fixed point avoids the centre. -/
theorem still_avoids (s : unitInterval) : ∀ p ∈ centre, (still s : ℂ) ≠ (p : ℂ) := by
  simp [centre, still]

/-- The orbit never meets the fixed point. -/
theorem orbit_ne_still (s : unitInterval) : orbit s ≠ still s := by
  intro e
  have h := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) e
  simp only [orbit, still, ContinuousMap.coe_mk, ContinuousMap.const_apply, norm_mul,
    Complex.norm_exp_ofReal_mul_I] at h
  norm_num at h

/-- Example with a puncture: one point runs once round it while the other stays put.  The arc is
closed, and its product of differences with the puncture runs once round zero. -/
theorem orbitArc_closed :
    pairArc centre orbit still orbit_avoids still_avoids orbit_ne_still 0 =
        pairArc centre orbit still orbit_avoids still_avoids orbit_ne_still 1 ∧
      ∀ s, PairConfig.punctureProd centre
          (pairArc centre orbit still orbit_avoids still_avoids orbit_ne_still s) =
        -(1 / 8) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
  refine ⟨?_, fun s => ?_⟩
  · rw [pairArc_eq_iff]
    refine Or.inl ⟨Subtype.ext ?_, rfl⟩
    simp [orbit, Complex.exp_two_pi_mul_I]
  · rw [punctureProd_pairArc]
    simp [centre, orbit, still]
    ring

/-- The values of `φ` are read off continuous logarithms: along the loop those of the product of
the differences with the punctures and of the squared difference gain `2πi` times the exponents. -/
theorem windingHom_of_logs (γ : Path (PairConfig.base P) (PairConfig.base P))
    (U V : C(unitInterval, ℂ)) (m n : ℤ)
    (hU : ∀ s, Complex.exp (U s) = PairConfig.punctureProd P (γ s))
    (hU1 : U 1 = U 0 + 2 * Real.pi * Complex.I * m)
    (hV : ∀ s, Complex.exp (V s) = PairConfig.sepSq P (γ s))
    (hV1 : V 1 = V 0 + 2 * Real.pi * Complex.I * n) :
    windingHom P (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (m, n) := by
  have hpp : ∀ c, ((_root_.BraidGroup.punctureProduct (markValues P) (toUnorderedConfig P c) :
      {z : ℂ // z ≠ 0}) : ℂ) = PairConfig.punctureProd P c := fun c => by
    induction c using Quotient.inductionOn with
    | _ w => exact Finset.prod_map P _ _
  have hss : ∀ c, ((_root_.BraidGroup.discriminant (markValues P) (toUnorderedConfig P c) :
      {z : ℂ // z ≠ 0}) : ℂ) = PairConfig.sepSq P c := fun c => by
    induction c using Quotient.inductionOn with
    | _ w => rfl
  exact Multiplicative.toAdd.injective (Prod.ext
    (congrArg Multiplicative.toAdd (_root_.BraidGroup.loopDegree_eq_ofAdd_of_exp_lift
      ((γ.map (toUnorderedConfig P).continuous).map
        (_root_.BraidGroup.punctureProduct (markValues P)).continuous)
      U (fun s => (hU s).trans (hpp _).symm) m hU1))
    (congrArg Multiplicative.toAdd (_root_.BraidGroup.loopDegree_eq_ofAdd_of_exp_lift
      ((γ.map (toUnorderedConfig P).continuous).map
        (_root_.BraidGroup.discriminant (markValues P)).continuous)
      V (fun s => (hV s).trans (hss _).symm) n hV1)))

/-- The radius on which the western base point goes round the centre. -/
noncomputable def radius (s : unitInterval) : ℝ := 1 - s * (1 - s)

/-- The radius is positive and at most one, with one only at the two ends. -/
theorem radius_spec (s : unitInterval) :
    0 < radius s ∧ radius s ≤ 1 ∧ (radius s = 1 → (s : ℝ) = 0 ∨ (s : ℝ) = 1) := by
  have h0 := s.2.1
  have h1 := s.2.2
  refine ⟨?_, ?_, fun h => ?_⟩
  · unfold radius; nlinarith
  · unfold radius; nlinarith
  · have h' : (s : ℝ) * (1 - s) = 0 := by unfold radius at h; linarith
    rcases mul_eq_zero.1 h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by linarith)

/-- The western base point carried once counterclockwise round the centre, inside the disc. -/
noncomputable def circuit : C(unitInterval, Metric.closedBall (0 : ℂ) 1) where
  toFun s := ⟨baseWest * (radius s : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, norm_mul, norm_baseWest,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (radius_spec s).1, one_mul, mul_one]
    exact (radius_spec s).2.1⟩
  continuous_toFun := by unfold radius; fun_prop

/-- The eastern base point, standing still. -/
noncomputable def eastStill : C(unitInterval, Metric.closedBall (0 : ℂ) 1) :=
  .const _ ⟨baseEast, by simp [norm_baseEast]⟩

/-- The base points are not the centre. -/
theorem baseWest_ne_zero : baseWest ≠ 0 := fun e => by simpa [e] using norm_baseWest

/-- The eastern base point is not the centre. -/
theorem baseEast_ne_zero : baseEast ≠ 0 := fun e => by simpa [e] using norm_baseEast

/-- The circuit never meets the eastern base point. -/
theorem circuit_ne_eastStill (s : unitInterval) : circuit s ≠ eastStill s := by
  intro e
  have h : baseWest * (radius s : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) =
      baseEast := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) e
  have hn := congrArg norm h
  rw [norm_mul, norm_mul, norm_baseWest, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (radius_spec s).1, one_mul, mul_one, norm_baseEast] at hn
  refine baseWest_ne_baseEast ?_
  rcases (radius_spec s).2.2 hn with hs | hs <;>
    simpa [radius, hs, Complex.exp_two_pi_mul_I] using h

/-- The circuit avoids the centre. -/
theorem circuit_avoids (s : unitInterval) : ∀ p ∈ centre, (circuit s : ℂ) ≠ (p : ℂ) := by
  simp [centre, circuit, baseWest_ne_zero, Complex.exp_ne_zero, (radius_spec s).1.ne']

/-- The eastern base point avoids the centre. -/
theorem eastStill_avoids (s : unitInterval) : ∀ p ∈ centre, (eastStill s : ℂ) ≠ (p : ℂ) := by
  simp [centre, eastStill, baseEast_ne_zero]

/-- The loop at the base pair in which one point goes once round the puncture. -/
noncomputable def qLoop : Path (PairConfig.base centre) (PairConfig.base centre) where
  toContinuousMap :=
    pairArc centre circuit eastStill circuit_avoids eastStill_avoids circuit_ne_eastStill
  source' := Quotient.sound (Or.inl (Prod.ext
    (Subtype.ext (by simp [circuit, radius])) rfl))
  target' := Quotient.sound (Or.inl (Prod.ext
    (Subtype.ext (by simp [circuit, radius, Complex.exp_two_pi_mul_I])) rfl))

/-- A point of the closed unit disc other than `1` has real part less than one. -/
theorem re_lt_one {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) : w.re < 1 := by
  rcases lt_or_eq_of_le ((Complex.re_le_norm w).trans hw) with h | h
  · exact h
  · refine absurd (Complex.ext h ?_) hne
    have h2 : Complex.normSq w ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    rw [Complex.normSq_apply, h] at h2
    simp only [Complex.one_im]
    nlinarith [mul_self_nonneg w.im]

/-- **`q`.**  A loop in which one point goes once counterclockwise round the puncture while the
other stands still has `φ = q`. -/
theorem windingHom_qLoop :
    windingHom centre (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk qLoop)) =
      Multiplicative.ofAdd (1, 0) := by
  have hval : ∀ s, PairConfig.punctureProd centre (qLoop s) = (circuit s : ℂ) * baseEast ∧
      PairConfig.sepSq centre (qLoop s) = ((circuit s : ℂ) - baseEast) ^ 2 := fun s =>
    ⟨(punctureProd_pairArc centre _ _ circuit_avoids eastStill_avoids circuit_ne_eastStill
      s).trans (by simp [centre, eastStill]), rfl⟩
  let U : C(unitInterval, ℂ) := ⟨fun s => Complex.log (baseWest * baseEast) +
      ((Real.log (radius s) : ℝ) : ℂ) + ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I, by
    have hc : Continuous fun s : unitInterval => Real.log (radius s) :=
      Continuous.log (by unfold radius; fun_prop) fun s => (radius_spec s).1.ne'
    fun_prop⟩
  have hre : ∀ s, 0 < (1 - (circuit s : ℂ) / baseEast).re := fun s => by
    have h := re_lt_one (w := (circuit s : ℂ) / baseEast)
      (by rw [norm_div, norm_baseEast, div_one]; exact mem_closedBall_zero_iff.1 (circuit s).2)
      (fun e => circuit_ne_eastStill s (Subtype.ext ((div_eq_one_iff_eq baseEast_ne_zero).1 e)))
    simpa using h
  let V : C(unitInterval, ℂ) := ⟨fun s => 2 * Complex.log baseEast +
      2 * Complex.log (1 - (circuit s : ℂ) / baseEast),
    continuous_const.add (continuous_const.mul
      ((continuous_const.sub ((continuous_subtype_val.comp circuit.continuous).div_const _)).clog
        fun s => Complex.mem_slitPlane_iff.2 (Or.inl (hre s))))⟩
  refine windingHom_of_logs centre qLoop U V 1 0 (fun s => ?_) ?_ (fun s => ?_) ?_
  · rw [(hval s).1]
    simp only [U, ContinuousMap.coe_mk, Complex.exp_add,
      Complex.exp_log (mul_ne_zero baseWest_ne_zero baseEast_ne_zero), ← Complex.ofReal_exp,
      Real.exp_log (radius_spec s).1]
    simp only [circuit, ContinuousMap.coe_mk]
    ring
  · simp [U, radius]
  · rw [(hval s).2]
    have hne : 1 - (circuit s : ℂ) / baseEast ≠ 0 := fun e => by
      have := hre s; rw [e] at this; simp at this
    simp only [V, ContinuousMap.coe_mk, two_mul, Complex.exp_add,
      Complex.exp_log baseEast_ne_zero, Complex.exp_log hne]
    field_simp [baseEast_ne_zero]
    ring
  · simp [V, circuit, radius, Complex.exp_two_pi_mul_I]

/-- Non-example for the kernel: `φ` does not kill that loop. -/
theorem windingHom_qLoop_ne_one :
    windingHom centre (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk qLoop)) ≠ 1 := by
  rw [windingHom_qLoop]
  decide

/-- A base point sliding to the other one, below the straight segment for `c = -1` and above it
for `c = 1`. -/
noncomputable def swing (c : ℝ) (hc : |c| = 1) :
    C(unitInterval, Metric.closedBall (0 : ℂ) 1) where
  toFun s := ⟨((c * (3 / 5 * Real.cos (Real.pi * s)) : ℝ) : ℂ) +
      ((-4 / 5 + c * (Real.sin (Real.pi * s) ^ 2 / 10) : ℝ) : ℂ) * Complex.I, by
    have h := Real.sin_sq_add_cos_sq (Real.pi * s)
    have hsin := sq_nonneg (Real.sin (Real.pi * s))
    have hcos := sq_nonneg (Real.cos (Real.pi * s))
    have hsq : ∀ z : ℂ, Complex.normSq z ≤ 1 → z ∈ Metric.closedBall (0 : ℂ) 1 := fun z hz => by
      rw [mem_closedBall_zero_iff, Complex.norm_def]
      exact Real.sqrt_le_one.2 hz
    refine hsq _ ?_
    rw [Complex.normSq_add_mul_I]
    rcases (abs_eq zero_le_one).1 hc with rfl | rfl <;> nlinarith⟩
  continuous_toFun := by fun_prop

/-- The lower point starts in the west, the upper one in the east. -/
noncomputable abbrev swingWest : C(unitInterval, Metric.closedBall (0 : ℂ) 1) :=
  swing (-1) (by norm_num)

/-- The upper of the two exchanged points. -/
noncomputable abbrev swingEast : C(unitInterval, Metric.closedBall (0 : ℂ) 1) :=
  swing 1 (by norm_num)

/-- Both swinging points stay in the lower half plane. -/
theorem swing_im (c : ℝ) (hc : |c| = 1) (s : unitInterval) : (swing c hc s : ℂ).im < 0 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * s)
  have hcos := sq_nonneg (Real.cos (Real.pi * s))
  have hsin := sq_nonneg (Real.sin (Real.pi * s))
  simp only [swing, ContinuousMap.coe_mk, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im]
  rcases (abs_eq zero_le_one).1 hc with rfl | rfl <;> nlinarith

/-- The swinging points avoid the centre. -/
theorem swing_avoids (c : ℝ) (hc : |c| = 1) (s : unitInterval) :
    ∀ p ∈ centre, (swing c hc s : ℂ) ≠ (p : ℂ) := by
  simp only [centre, Finset.mem_singleton, forall_eq]
  intro e
  have := swing_im c hc s
  simp [e] at this

/-- `i` times the difference of the two swinging points avoids the negative real axis. -/
theorem swing_sub_mem_slitPlane (s : unitInterval) :
    Complex.I * ((swingWest s : ℂ) - swingEast s) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 ?_
  have h := Real.sin_sq_add_cos_sq (Real.pi * s)
  simp only [swingWest, swingEast, swing, ContinuousMap.coe_mk, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  by_cases hs : Real.sin (Real.pi * s) = 0
  · refine Or.inr fun e => ?_
    have hc : Real.cos (Real.pi * s) = 0 := by linarith
    rw [hs, hc] at h
    norm_num at h
  · left
    have := pow_two_pos_of_ne_zero hs
    linarith

/-- The two swinging points never meet. -/
theorem swingWest_ne_swingEast (s : unitInterval) : swingWest s ≠ swingEast s := by
  intro e
  exact Complex.slitPlane_ne_zero (swing_sub_mem_slitPlane s) (by rw [e]; simp)

/-- The loop at the base pair in which the two points change places counterclockwise, away from
the puncture. -/
noncomputable def tLoop : Path (PairConfig.base centre) (PairConfig.base centre) where
  toContinuousMap :=
    pairArc centre swingWest swingEast (swing_avoids _ _) (swing_avoids _ _) swingWest_ne_swingEast
  source' := Quotient.sound (Or.inl (Prod.ext
    (Subtype.ext (by apply Complex.ext <;> simp [swingWest, swing, baseWest] <;> norm_num))
    (Subtype.ext (by apply Complex.ext <;> simp [swingEast, swing, baseEast] <;> norm_num))))
  target' := Quotient.sound (Or.inr (Prod.ext
    (Subtype.ext (by apply Complex.ext <;> simp [swingWest, swing, baseEast] <;> norm_num))
    (Subtype.ext (by apply Complex.ext <;> simp [swingEast, swing, baseWest] <;> norm_num))))

/-- **`t`.**  A loop in which the two points change places counterclockwise has `φ = t`. -/
theorem windingHom_tLoop :
    windingHom centre (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk tLoop)) =
      Multiplicative.ofAdd (0, 1) := by
  have hslit : ∀ (c : ℝ) (hc : |c| = 1) (s : unitInterval),
      (swing c hc s : ℂ) ∈ Complex.slitPlane := fun c hc s =>
    Complex.mem_slitPlane_iff.2 (Or.inr (swing_im c hc s).ne)
  let U : C(unitInterval, ℂ) := ⟨fun s => Complex.log (swingWest s) + Complex.log (swingEast s),
    ((by fun_prop : Continuous fun s => (swingWest s : ℂ)).clog (hslit _ _)).add
      ((by fun_prop : Continuous fun s => (swingEast s : ℂ)).clog (hslit _ _))⟩
  let V : C(unitInterval, ℂ) := ⟨fun s =>
      2 * Complex.log (Complex.I * ((swingWest s : ℂ) - swingEast s)) + Real.pi * Complex.I,
    (continuous_const.mul ((by fun_prop : Continuous fun s =>
      Complex.I * ((swingWest s : ℂ) - swingEast s)).clog swing_sub_mem_slitPlane)).add
      continuous_const⟩
  refine windingHom_of_logs centre tLoop U V 0 1 (fun s => ?_) ?_ (fun s => ?_) ?_
  · show _ = PairConfig.punctureProd centre (pairArc centre swingWest swingEast (swing_avoids _ _)
      (swing_avoids _ _) swingWest_ne_swingEast s)
    rw [punctureProd_pairArc]
    simp [U, centre, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit _ _ _))]
  · have e₁ : (swingWest 1 : ℂ) = swingEast 0 := by
      apply Complex.ext <;> simp [swingWest, swingEast, swing]
    have e₂ : (swingEast 1 : ℂ) = swingWest 0 := by
      apply Complex.ext <;> simp [swingWest, swingEast, swing]
    simp [U, e₁, e₂, add_comm]
  · show _ = ((swingWest s : ℂ) - swingEast s) ^ 2
    simp only [V, ContinuousMap.coe_mk, two_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_log (Complex.slitPlane_ne_zero (swing_sub_mem_slitPlane s))]
    linear_combination -((swingWest s : ℂ) - swingEast s) ^ 2 * Complex.I_sq
  · have e₀ : Complex.I * ((swingWest 0 : ℂ) - swingEast 0) =
        ((6 / 5 : ℝ) : ℂ) * (-Complex.I) := by
      apply Complex.ext <;> simp [swingWest, swingEast, swing] <;> norm_num
    have e₁ : Complex.I * ((swingWest 1 : ℂ) - swingEast 1) =
        ((6 / 5 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [swingWest, swingEast, swing] <;> norm_num
    simp only [V, ContinuousMap.coe_mk, e₀, e₁, Int.cast_one,
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 6 / 5) Complex.I_ne_zero,
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 6 / 5) (neg_ne_zero.2 Complex.I_ne_zero),
      Complex.log_I, Complex.log_neg_I]
    ring

/-- `φ` is onto for one puncture: it takes both generators. -/
theorem windingHom_surjective_centre : Function.Surjective (windingHom centre) := by
  intro g
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk qLoop) ^ (Multiplicative.toAdd g).1
    * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk tLoop) ^ (Multiplicative.toAdd g).2, ?_⟩
  rw [map_mul, map_zpow, map_zpow, windingHom_qLoop, windingHom_tLoop]
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_zpow, toAdd_zpow]
  refine Prod.ext ?_ ?_ <;> simp

/-- Without punctures the first exponent is zero. -/
theorem windingHom_empty_fst (γ : Path (PairConfig.base (∅ : Finset (Metric.ball (0 : ℂ) 1)))
    (PairConfig.base ∅)) :
    (Multiplicative.toAdd
      (windingHom ∅ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).1 = 0 := by
  refine congrArg Multiplicative.toAdd
    (_root_.BraidGroup.loopDegree_eq_ofAdd_of_exp_lift
      ((γ.map (toUnorderedConfig ∅).continuous).map
        (_root_.BraidGroup.punctureProduct (markValues ∅)).continuous)
      (.const _ 0) (fun s => ?_) 0 (by simp))
  show Complex.exp 0 =
    ((_root_.BraidGroup.punctureProduct (markValues ∅) (toUnorderedConfig ∅ (γ s)) :
      {z : ℂ // z ≠ 0}) : ℂ)
  induction γ s using Quotient.inductionOn with
  | _ w => exact Complex.exp_zero.trans (Finset.prod_empty (f := fun p : ℂ =>
      ((w.1.1 : ℂ) - p) * ((w.1.2 : ℂ) - p))).symm

end StandardForms.LawrenceKrammer.Sanity
