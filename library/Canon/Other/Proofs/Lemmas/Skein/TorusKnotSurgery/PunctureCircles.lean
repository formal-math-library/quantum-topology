import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.SmallCircles

/-!
# Small circles about the three punctures

The product of the circle and the twice-punctured plane contains that over the disc. There the
inner loops and the outer loop of a section shrink to small circles about the three punctures,
the outer one about the puncture at infinity. On the small circles the angle along the circle
makes as many turns as the shear of the section makes about the puncture.

## Main definitions

* `Canon.Skein.PantsCircle.ambient`, `Canon.Skein.PantsCircle.punctureChart`
* `Canon.Skein.PantsCircle.punctureTurns`, `Canon.Skein.PantsCircle.punctureLoop`

## Main results

* `Canon.Skein.PantsCircle.exists_smallLoops`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function TopologicalSpace
open Canon.LensGluing (phase)
open Canon.SolidTorus (cover coverPoint IsCoverLink turn)

namespace Canon.LensGluing

/-- The phase of an inverse is the inverse of the phase. -/
lemma phase_inv {z : ℂ} (hz : z ≠ 0) : phase z⁻¹ = (phase z)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← Skein.PantsCircle.phase_mul_of_ne_zero (inv_ne_zero hz) hz, inv_mul_cancel₀ hz, phase,
      Complex.arg_one, Circle.exp_zero]

end Canon.LensGluing

namespace Canon.Skein.PantsCircle

/-- The product of the circle and the plane without the two punctures. -/
def ambient : Opens (Circle × ℂ) :=
  ⟨{x | x.2 + 2 ≠ 0 ∧ x.2 - 2 ≠ 0},
    (isOpen_ne_fun (continuous_snd.add continuous_const) continuous_const).inter
      (isOpen_ne_fun (continuous_snd.sub continuous_const) continuous_const)⟩

instance : Nonempty ambient := ⟨⟨(1, 0), by norm_num, by norm_num⟩⟩

/-- The product over the plane without the punctures is oriented as part of the solid torus. -/
def ambientOrientation : ManifoldOrientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) ambient :=
  SolidTorus.orientation.restrict ambient

/-- The coordinates at the three punctures, the third at infinity. -/
def punctureChart : Fin 3 → ℂ → ℂ := ![fun w => -2 + w, fun w => 2 + w, fun w => w⁻¹]

/-- The radii of the loops of the disc in the coordinates at the punctures. -/
def punctureRadius : Fin 3 → ℝ := ![1, 1, 2 / 7]

/-- The numbers of turns of a shear about the three punctures. -/
def punctureTurns (e : ℤ × ℤ) : Fin 3 → ℤ := ![e.1, e.2, -(e.1 + e.2)]

/-- The angle of a shear near a puncture, up to its turns about the puncture. -/
def twistAngle (e : ℤ × ℤ) : Fin 3 → ℂ → ℝ :=
  ![fun w => e.2 * (π + Complex.arg (4 - w)), fun w => e.1 * Complex.arg (4 + w),
    fun w => e.1 * Complex.arg (1 + 2 * w) + e.2 * Complex.arg (1 - 2 * w)]

/-- A number nearer to a positive real than its size is in the slit plane. -/
lemma mem_slitPlane_of_norm_sub_lt {c : ℝ} {z : ℂ} (h : ‖z - c‖ < c) : z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (.inl ?_)
  have := (abs_lt.1 ((Complex.abs_re_le_norm (z - c)).trans_lt h)).1
  simp at this
  linarith

/-- The numbers whose angles give the angle of a shear lie in the slit plane. -/
lemma mem_slitPlane_of_le {w : ℂ} :
    (‖w‖ ≤ 1 → 4 - w ∈ Complex.slitPlane ∧ 4 + w ∈ Complex.slitPlane) ∧
      (‖w‖ ≤ 2 / 7 → 1 + 2 * w ∈ Complex.slitPlane ∧ 1 - 2 * w ∈ Complex.slitPlane) := by
  refine ⟨fun h => ⟨mem_slitPlane_of_norm_sub_lt (c := 4) ?_,
    mem_slitPlane_of_norm_sub_lt (c := 4) ?_⟩, fun h => ⟨mem_slitPlane_of_norm_sub_lt (c := 1) ?_,
    mem_slitPlane_of_norm_sub_lt (c := 1) ?_⟩⟩ <;> push_cast <;> simp <;> linarith

/-- The angle of a shear is smooth near the punctures. -/
lemma contDiffAt_twistAngle (e : ℤ × ℤ) {k : Fin 3} {w : ℂ} (hw : ‖w‖ ≤ punctureRadius k) :
    ContDiffAt ℝ ∞ (twistAngle e k) w := by
  have harg : ∀ {f : ℂ → ℂ}, ContDiffAt ℝ ∞ f w → f w ∈ Complex.slitPlane →
      ContDiffAt ℝ ∞ (fun z => Complex.arg (f z)) w := fun {f} hf hm => by
    refine (Complex.imCLM.contDiff.contDiffAt.comp w
      (((Complex.contDiffAt_log hm).restrict_scalars ℝ (n := ∞)).comp w hf)).congr_of_eventuallyEq
        (.of_forall fun z => ?_)
    simp [Complex.log_im]
  fin_cases k <;> simp [punctureRadius] at hw <;> simp only [twistAngle, Fin.isValue,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · exact contDiffAt_const.mul (contDiffAt_const.add
      (harg (contDiffAt_const.sub contDiffAt_id) (mem_slitPlane_of_le.1 hw).1))
  · exact contDiffAt_const.mul
      (harg (contDiffAt_const.add contDiffAt_id) (mem_slitPlane_of_le.1 hw).2)
  · exact (contDiffAt_const.mul (harg (contDiffAt_const.add
      (contDiffAt_const.mul contDiffAt_id)) (mem_slitPlane_of_le.2 hw).1)).add
        (contDiffAt_const.mul (harg (contDiffAt_const.sub
          (contDiffAt_const.mul contDiffAt_id)) (mem_slitPlane_of_le.2 hw).2))

/-- Near a puncture the chart is off the punctures. -/
lemma punctureChart_ne {k : Fin 3} {w : ℂ} (h0 : w ≠ 0) (hw : ‖w‖ ≤ punctureRadius k) :
    punctureChart k w + 2 ≠ 0 ∧ punctureChart k w - 2 ≠ 0 := by
  obtain ⟨h1, h2⟩ := mem_slitPlane_of_le (w := w)
  fin_cases k <;> simp [punctureRadius] at hw <;> simp only [punctureChart, Fin.isValue,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · refine ⟨by simpa using h0, ?_⟩
    rw [show -2 + w - 2 = -(4 - w) by ring]
    exact neg_ne_zero.2 (Complex.slitPlane_ne_zero (h1 hw).1)
  · refine ⟨?_, by simpa using h0⟩
    rw [show 2 + w + 2 = 4 + w by ring]
    exact Complex.slitPlane_ne_zero (h1 hw).2
  · rw [show w⁻¹ + 2 = w⁻¹ * (1 + 2 * w) by field_simp,
      show w⁻¹ - 2 = w⁻¹ * (1 - 2 * w) by field_simp]
    exact ⟨mul_ne_zero (inv_ne_zero h0) (Complex.slitPlane_ne_zero (h2 hw).1),
      mul_ne_zero (inv_ne_zero h0) (Complex.slitPlane_ne_zero (h2 hw).2)⟩

/-- Near a puncture a shear turns by its turns times the angle, up to a smooth angle. -/
lemma twist_punctureChart (e : ℤ × ℤ) {k : Fin 3} {w : ℂ} (h0 : w ≠ 0)
    (hw : ‖w‖ ≤ punctureRadius k) :
    twist e (punctureChart k w) =
      phase w ^ punctureTurns e k * Circle.exp (twistAngle e k w) := by
  obtain ⟨h1, h2⟩ := mem_slitPlane_of_le (w := w)
  have hinv : phase w⁻¹ = (phase w)⁻¹ := LensGluing.phase_inv h0
  fin_cases k <;> simp [punctureRadius] at hw <;> simp only [punctureChart, twistAngle,
    punctureTurns, twist, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [show -2 + w + 2 = w by ring, show -2 + w - 2 = (-1) * (4 - w) by ring,
      phase_mul_of_ne_zero (by norm_num) (Complex.slitPlane_ne_zero (h1 hw).1),
      ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_add]
    rw [show phase (-1) = Circle.exp π by rw [phase, Complex.arg_neg_one]]
    rfl
  · rw [show 2 + w + 2 = 4 + w by ring, show 2 + w - 2 = w by ring, ← zsmul_eq_mul,
      Circle.exp_zsmul, mul_comm]
    rfl
  · rw [show w⁻¹ + 2 = w⁻¹ * (1 + 2 * w) by field_simp,
      show w⁻¹ - 2 = w⁻¹ * (1 - 2 * w) by field_simp,
      phase_mul_of_ne_zero (inv_ne_zero h0) (Complex.slitPlane_ne_zero (h2 hw).1),
      phase_mul_of_ne_zero (inv_ne_zero h0) (Complex.slitPlane_ne_zero (h2 hw).2), hinv,
      Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul, ← zsmul_eq_mul, Circle.exp_zsmul, mul_zpow,
      mul_zpow, inv_zpow, inv_zpow, mul_mul_mul_comm, ← mul_inv, ← zpow_add, zpow_neg]
    rfl

/-- Points near different punctures differ, and so do different points near one. -/
lemma eq_of_punctureChart_eq {k l : Fin 3} {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0)
    (hwk : ‖w‖ ≤ punctureRadius k) (hzl : ‖z‖ ≤ punctureRadius l)
    (h : punctureChart k w = punctureChart l z) : k = l ∧ w = z := by
  have hfar : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 2 / 7 → 7 / 2 ≤ ‖x⁻¹‖ := fun x hx h => by
    rw [norm_inv, show (7 : ℝ) / 2 = (2 / 7)⁻¹ by norm_num]
    exact inv_anti₀ (norm_pos_iff.2 hx) h
  have hnear : ∀ (c x : ℂ), ‖c‖ = 2 → ‖x‖ ≤ 1 → ‖c + x‖ ≤ 3 := fun c x hc hx =>
    (norm_add_le c x).trans (by linarith)
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  fin_cases k <;> fin_cases l <;> simp [punctureRadius] at hwk hzl <;>
    simp [punctureChart] at h ⊢
  · exact h
  · have := congrArg Complex.re h
    simp at this
    linarith [(abs_le.1 ((Complex.abs_re_le_norm w).trans hwk)).2,
      (abs_le.1 ((Complex.abs_re_le_norm z).trans hzl)).1]
  · linarith [hnear (-2) w (by norm_num) hwk, hfar z hz hzl, congrArg (‖·‖) h]
  · have := congrArg Complex.re h
    simp at this
    linarith [(abs_le.1 ((Complex.abs_re_le_norm w).trans hwk)).1,
      (abs_le.1 ((Complex.abs_re_le_norm z).trans hzl)).2]
  · exact h
  · linarith [hnear 2 w h2 hwk, hfar z hz hzl, congrArg (‖·‖) h]
  · linarith [hnear (-2) z (by norm_num) hzl, hfar w hw hwk, congrArg (‖·‖) h]
  · linarith [hnear 2 z h2 hzl, hfar w hw hwk, congrArg (‖·‖) h]
  · exact h

/-- The lift of a loop about a puncture at a height, turned by a shear. -/
def punctureLoop (e : ℤ × ℤ) (k : Fin 3) (a r t : ℝ) : ℝ × ℂ :=
  (a + 2 * π * punctureTurns e k * t + twistAngle e k (circleAt r t),
    punctureChart k (circleAt r t))

/-- A circle closes up. -/
lemma circleAt_add_one (r t : ℝ) : circleAt r (t + 1) = circleAt r t := by
  simp [circleAt, SolidTorus.turn_add_one]

/-- A circle of positive radius is injective modulo a period. -/
lemma exists_int_of_circleAt_eq {r s t : ℝ} (hr : 0 < r) (h : circleAt r s = circleAt r t) :
    ∃ n : ℤ, t = s + n := by
  have h' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
  refine ⟨-n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  push_cast
  nlinarith [pi_pos]

/-- The lift of a loop is smooth in the radius and the time together. -/
lemma contDiffAt_punctureLoop (e : ℤ × ℤ) (k : Fin 3) (a : ℝ) {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioc 0 (punctureRadius k)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => punctureLoop e k a q.1 q.2) p := by
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => circleAt q.1 q.2) p :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      ((SolidTorus.contDiff_turn 1).comp contDiff_snd)).contDiffAt
  have hn := norm_circleAt hp.1 p.2
  refine ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)).add
    ((contDiffAt_twistAngle e (hn.le.trans hp.2)).comp p hc)).prodMk ?_
  have h0 : circleAt p.1 p.2 ≠ 0 := norm_pos_iff.1 (hn.symm ▸ hp.1)
  fin_cases k
  · exact contDiffAt_const.add hc
  · exact contDiffAt_const.add hc
  · exact hc.inv h0

/-- Loops about different punctures, framed along the circle, form a link in the cover. -/
lemma isCoverLink_punctureLoop (e : ℤ × ℤ) {m : ℕ} {σ : Fin m → Fin 3} (hσ : Injective σ)
    (a : Fin m → ℝ) {r : Fin m → ℝ} (hr : ∀ i, r i ∈ Ioc 0 (punctureRadius (σ i))) {c : ℝ}
    (hc : c ≠ 0) :
    IsCoverLink (fun i => punctureLoop e (σ i) (a i) (r i)) fun _ _ => ((c, 0) : ℝ × ℂ) := by
  have hs : ∀ i, ContDiff ℝ ∞ (punctureLoop e (σ i) (a i) (r i)) := fun i =>
    contDiff_iff_contDiffAt.2 fun t => (contDiffAt_punctureLoop e (σ i) (a i) (p := (r i, t))
      (hr i)).comp t (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨hs, fun _ => contDiff_const, fun i t => ?_, fun _ _ => rfl, fun i j s t h => ?_,
    fun i t => ?_⟩
  · refine Prod.ext (Circle.exp_eq_exp.2 ⟨punctureTurns e (σ i), ?_⟩) ?_
    · simp only [punctureLoop, circleAt_add_one]
      ring
    · show punctureChart _ _ = punctureChart _ _
      rw [circleAt_add_one]
  · have hn := fun i t => norm_circleAt (hr i).1 t
    obtain ⟨hij, hw⟩ := eq_of_punctureChart_eq (norm_pos_iff.1 ((hn i s).symm ▸ (hr i).1))
      (norm_pos_iff.1 ((hn j t).symm ▸ (hr j).1)) ((hn i s).le.trans (hr i).2)
      ((hn j t).le.trans (hr j).2) (Prod.ext_iff.1 h).2
    obtain rfl := hσ hij
    exact ⟨rfl, exists_int_of_circleAt_eq (hr i).1 hw⟩
  · set w := circleAt (r i) t
    have h0 : w ≠ 0 := norm_pos_iff.1 ((norm_circleAt (hr i).1 t).symm ▸ (hr i).1)
    have hv : (2 * π) • (Complex.I * w) ≠ 0 :=
      smul_ne_zero two_pi_pos.ne' (mul_ne_zero Complex.I_ne_zero h0)
    have h2 : HasDerivAt (fun t => (punctureLoop e (σ i) (a i) (r i) t).2)
        (deriv (punctureLoop e (σ i) (a i) (r i)) t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t
        ((hs i).differentiable (by simp) t).hasDerivAt
    have hne : (deriv (punctureLoop e (σ i) (a i) (r i)) t).2 ≠ 0 := by
      simp only [punctureLoop] at h2 ⊢
      generalize σ i = k at h2 ⊢
      fin_cases k <;> simp [punctureChart] at h2 ⊢
      · exact (h2.unique (hasDerivAt_circleAt _ t)).symm ▸ hv
      · exact (h2.unique (hasDerivAt_circleAt _ t)).symm ▸ hv
      · rw [h2.unique ((hasDerivAt_circleAt (r i) t).inv h0)]
        exact div_ne_zero (neg_ne_zero.2 hv) (pow_ne_zero 2 h0)
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Prod.snd_zero] at h₂
    obtain rfl := (smul_eq_zero.1 h₂).resolve_right hne
    simpa [hc] using h₁

/-- The loops of a section shrink to small circles about the punctures. -/
theorem exists_smallLoops (e : ℤ × ℤ) {m : ℕ} {σ : Fin m → Fin 3} (hσ : Injective σ)
    (a : Fin m → ℝ) {c : ℝ} (hc : 0 < c) {ε : Fin m → ℝ}
    (hε : ∀ i, ε i ∈ Ioc 0 (punctureRadius (σ i)))
    {L : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) ambient}
    (hL : tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
        (Subtype.val : ambient → Circle × ℂ) '' L.support =
      ⋃ i, range fun t =>
        coverPoint (punctureLoop e (σ i) (a i) (punctureRadius (σ i)) t) (c, 0)) :
    ∃ W : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) ambient,
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (Subtype.val : ambient → Circle × ℂ) '' W.support =
        (⋃ i, range fun t => coverPoint (punctureLoop e (σ i) (a i) (ε i) t) (2 * π, 0)) ∧
      L.IsIsotopic W := by
  set T := Real.smoothTransition
  have hT : ∀ s, T s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hT' : ContDiff ℝ ∞ fun p : ℝ × ℝ => T p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hmem : ∀ i s, (1 - T s) * punctureRadius (σ i) + T s * ε i ∈
      Ioc 0 (punctureRadius (σ i)) := fun i s => by
    obtain ⟨h0, h1⟩ := hT s
    obtain ⟨e0, e1⟩ := hε i
    refine ⟨?_, by nlinarith⟩
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp; exact e0.trans_le e1
    · nlinarith [mul_pos h e0]
  have hcpos : ∀ s, (1 - T s) * c + T s * (2 * π) ≠ 0 := fun s => by
    obtain ⟨h0, h1⟩ := hT s
    refine ne_of_gt ?_
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simpa using hc
    · nlinarith [mul_pos h two_pi_pos]
  set Φ : Fin m → ℝ × ℝ → TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) := fun i p =>
    coverPoint (punctureLoop e (σ i) (a i) ((1 - T p.1) * punctureRadius (σ i) + T p.1 * ε i) p.2)
      ((1 - T p.1) * c + T p.1 * (2 * π), 0)
  have hΦ : FramedLink.IsSmoothFamily Φ := by
    refine ⟨fun i => SolidTorus.contMDiff_coverPoint (contDiff_iff_contDiffAt.2 fun p => ?_)
      ((((contDiff_const.sub hT').mul contDiff_const).add (hT'.mul contDiff_const)).prodMk
        contDiff_const),
      fun s => (isCoverLink_punctureLoop e hσ a (fun i => hmem i s) (hcpos s)).isFramedLinkBand⟩
    exact (contDiffAt_punctureLoop e (σ i) (a i) (p := (_, p.2)) (hmem i p.1)).comp p
      ((((contDiff_const.sub hT').mul contDiff_const).add
        (hT'.mul contDiff_const)).prodMk contDiff_snd).contDiffAt
  have hd := ManifoldOrientation.bijective_differential_val (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) ambient
  have hr : ∀ i q, (Φ i q).proj ∈ range (Subtype.val : ambient → Circle × ℂ) := fun i q => by
    have hn := norm_circleAt (hmem i q.1).1 q.2
    exact ⟨⟨(Φ i q).proj, punctureChart_ne (norm_pos_iff.1 (hn.symm ▸ (hmem i q.1).1))
      (hn.le.trans (hmem i q.1).2)⟩, rfl⟩
  obtain ⟨W, hW⟩ := FramedLink.exists_map_eq_of_image_subset contMDiff_subtype_val
    Subtype.val_injective hd (hΦ.member 1) fun x hx => by
      obtain ⟨_, hv, rfl⟩ := hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv |>.imp fun i h => mem_range.1 h
      exact hr i (1, t)
  have hW' := congrArg FramedLink.support hW
  rw [FramedLink.support_map] at hW'
  refine ⟨W, hW'.trans ?_, ?_⟩
  · show (⋃ i, range fun t => Φ i (1, t)) = _
    simp [Φ, T, Real.smoothTransition.one]
  · refine FramedLink.isIsotopic_of_family_in_range contMDiff_subtype_val Subtype.val_injective
      hd hΦ hr (hL.trans ?_) hW'
    show _ = ⋃ i, range fun t => Φ i (0, t)
    simp [Φ, T, Real.smoothTransition.zero]

end Canon.Skein.PantsCircle

end
