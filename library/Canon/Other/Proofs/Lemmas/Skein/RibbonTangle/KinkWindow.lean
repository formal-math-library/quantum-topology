import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.WindowChart

/-!
# A local family in a window of a tangle

The straight piece of a chart window may follow a local family of framed curves of the cube, the
framing being turned from the vertical one to the left one by the cross product with the velocity.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

open LineKink (axis axis_injective IsLocalFamily windowCoord)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {e₀ : G.Strand} {t₀ h δ : ℝ} {φ : Space → Space}
  {β : ℝ × ℝ → Space × Space}

/-- The velocity of the member `s` of a family of framed curves. -/
def familyVel (β : ℝ × ℝ → Space × Space) (q : ℝ × ℝ) : Space :=
  deriv (fun u => (β (q.1, u)).1) q.2

/-- The framing that a family of the cube gives in a window. -/
def windowFrame (φ : Space → Space) (β : ℝ × ℝ → Space × Space) (q : ℝ × ℝ) : Space :=
  crossVec (fderiv ℝ φ (β q).1 (β q).2) (fderiv ℝ φ (β q).1 (familyVel β q))

/-- The coordinate near a window, for the integer that lies there. -/
lemma windowCoord_of_near {t : ℝ} {k : ℤ} (hl : h < 1 / 2) (hk : |t - t₀ - k| < h) :
    windowCoord t₀ h t = (t - t₀ - k) / h := by
  have he : round (t - t₀) = k := by
    have h1 := (round_le (t - t₀) k).trans_lt hk
    have h2 : |((round (t - t₀) - k : ℤ) : ℝ)| < 1 := by
      push_cast
      calc |(round (t - t₀) : ℝ) - k| ≤ |(round (t - t₀) : ℝ) - (t - t₀)| + |t - t₀ - k| :=
            abs_sub_le _ _ _
        _ < 1 := by rw [abs_sub_comm]; linarith
    rw [← sub_eq_zero, ← Int.abs_lt_one_iff]
    exact_mod_cast h2
  rw [windowCoord, he]

/-- Outside a window the coordinate stays near or beyond its border. -/
lemma eventually_windowCoord_far (hp : 0 < h) {t : ℝ} (ht : 1 ≤ |windowCoord t₀ h t|) :
    ∀ᶠ u in 𝓝 t, 2 / 3 < |windowCoord t₀ h u| := by
  filter_upwards [Metric.ball_mem_nhds t (show 0 < h / 3 by positivity)] with u hu
  rw [windowCoord, abs_div, abs_of_pos hp, le_div_iff₀ hp] at ht
  rw [windowCoord, abs_div, abs_of_pos hp, lt_div_iff₀ hp]
  have h1 := round_le (t - t₀) (round (u - t₀))
  have h2 := abs_sub_le (t - t₀ - round (u - t₀)) (u - t₀ - round (u - t₀)) 0
  rw [sub_zero, sub_zero, show t - t₀ - round (u - t₀) - (u - t₀ - round (u - t₀)) = -(u - t) by
    ring, abs_neg] at h2
  rw [Metric.mem_ball, Real.dist_eq] at hu
  linarith

/-- The velocity of a family is smooth. -/
lemma contDiff_familyVel (hβ : IsLocalFamily β) : ContDiff ℝ ∞ (familyVel β) := by
  have e : familyVel β = fun q => (fderiv ℝ β q ((0 : ℝ), (1 : ℝ))).1 := by
    funext q
    have h1 : HasDerivAt (fun u : ℝ => (q.1, u)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
    exact ((ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt q.2
      (((hβ.smooth.differentiable (by simp) q).hasFDerivAt).comp_hasDerivAt q.2 h1)).deriv
  rw [e]
  exact ((hβ.smooth.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).fst

/-- Far from the middle a family runs along the axis at unit speed. -/
lemma familyVel_standard (hβ : IsLocalFamily β) (s : ℝ) {σ : ℝ} (hσ : 1 / 2 < |σ|) :
    familyVel β (s, σ) = EuclideanSpace.single 1 1 := by
  have he : (fun u => (β (s, u)).1) =ᶠ[𝓝 σ] axis := by
    filter_upwards [(continuous_abs.tendsto σ).eventually (eventually_gt_nhds hσ)] with u hu
    rw [hβ.standard s u hu.le]
  refine he.deriv_eq.trans ?_
  have ha : axis = fun x : ℝ => x • (EuclideanSpace.single 1 1 : Space) := by
    funext x; ext i; fin_cases i <;> simp [axis]
  rw [ha]
  simpa using ((hasDerivAt_id' σ).smul_const (EuclideanSpace.single 1 1 : Space)).deriv

namespace IsChartWindow

variable (hW : IsChartWindow G e₀ t₀ h δ φ)
include hW

/-- A window is short. -/
lemma lt_half : h < 1 / 2 := by linarith [hW.lt_left, hW.lt_right, hW.pos]

/-- A parameter of the window differs by a shift from one inside the unit interval. -/
lemma exists_shift {t : ℝ} (ht : t ∈ G.domain e₀) (hσ : |windowCoord t₀ h t| ≤ 1) :
    ∃ k ∈ shiftSet G e₀, t = t₀ + h * windowCoord t₀ h t + k := by
  refine ⟨round (t - t₀), ?_, ?_⟩
  · rcases e₀ with i | i
    · trivial
    · rw [windowCoord, abs_div, abs_of_pos hW.pos, div_le_one hW.pos, abs_le] at hσ
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      have h1 : (round (t - t₀) : ℝ) < 1 := by linarith [ht'.2, hW.lt_left, hW.pos]
      have h2 : (-1 : ℝ) < round (t - t₀) := by linarith [ht'.1, hW.lt_right, hW.pos]
      have h1' : round (t - t₀) < 1 := by exact_mod_cast h1
      have h2' : -1 < round (t - t₀) := by exact_mod_cast h2
      show round (t - t₀) = 0
      omega
  · rw [windowCoord, mul_div_cancel₀ _ hW.pos.ne']
    ring

/-- The parameters of the window are inside the unit interval. -/
lemma param_mem {σ : ℝ} (hσ : |σ| ≤ 2) : t₀ + h * σ ∈ Ioo (0 : ℝ) 1 := by
  have := abs_le.1 hσ
  constructor <;> nlinarith [hW.lt_left, hW.lt_right, hW.pos]

/-- The coordinate of a shift of a parameter of the window. -/
lemma windowCoord_param {σ : ℝ} (hσ : |σ| < 1) (k : ℤ) :
    windowCoord t₀ h (t₀ + h * σ + k) = σ := by
  rw [windowCoord_of_near (k := k) hW.lt_half]
  · field_simp [hW.pos.ne']; ring
  · rw [show t₀ + h * σ + k - t₀ - k = h * σ by ring, abs_mul, abs_of_pos hW.pos]
    exact mul_lt_of_lt_one_right hW.pos hσ

/-- In the window the strand is the axis. -/
lemma curve_window {t : ℝ} (ht : t ∈ G.domain e₀) (hσ : |windowCoord t₀ h t| ≤ 1) :
    G.curve e₀ t = φ (axis (windowCoord t₀ h t)) ∧
      framing G e₀ t = framing G e₀ (t₀ + h * windowCoord t₀ h t) := by
  obtain ⟨k, hk, he⟩ := hW.exists_shift ht hσ
  rw [hW.map_axis _ (by linarith)]
  have h1 := apply_sub_shift (periodic_curve G) hk t
  have h2 := apply_sub_shift (periodic_framing G) hk t
  rw [show t - (k : ℝ) = t₀ + h * windowCoord t₀ h t by linarith] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

omit hW in
/-- The box of the window contains the family. -/
lemma family_mem (hβ : IsLocalFamily β) (s : ℝ) {σ : ℝ} (hσ : |σ| ≤ 1) :
    ∀ i, |(β (s, σ)).1 i| ≤ 1 := by
  rcases hσ.lt_or_eq with h' | h'
  · exact fun i => ((hβ.mem_box_iff s σ).2 h' i).le
  · rw [hβ.standard s σ (by linarith)]
    intro i
    fin_cases i <;> simp [axis, h']

/-- The differential of the chart along the axis is the velocity, scaled. -/
lemma fderiv_along {σ : ℝ} (hσ : |σ| < 2) :
    fderiv ℝ φ (axis σ) (EuclideanSpace.single 1 1) = h • speed G e₀ (t₀ + h * σ) := by
  have ho : IsOpen {p : Space | |p 1| < 2} := isOpen_lt (by fun_prop) continuous_const
  have hm : axis σ ∈ {p : Space | |p 1| < 2} := by simpa [axis] using hσ
  have h1 : HasDerivAt (fun r : ℝ => φ (axis r))
      (fderiv ℝ φ (axis σ) (EuclideanSpace.single 1 1)) σ := by
    refine ((hW.smooth.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt σ ?_
    have ha : axis = fun x : ℝ => x • (EuclideanSpace.single 1 1 : Space) := by
      funext x; ext i; fin_cases i <;> simp [axis]
    rw [ha]
    simpa using (hasDerivAt_id' σ).smul_const (EuclideanSpace.single 1 1 : Space)
  have h2 : HasDerivAt (fun r : ℝ => φ (axis r)) (h • speed G e₀ (t₀ + h * σ)) σ := by
    have h3 : HasDerivAt (fun r : ℝ => G.curve e₀ (t₀ + h * r))
        (h • speed G e₀ (t₀ + h * σ)) σ := by
      have hl : HasDerivAt (fun r : ℝ => t₀ + h * r) h σ := by
        simpa using ((hasDerivAt_id' σ).const_mul h).const_add t₀
      exact (hasDerivAt_curve G e₀ (hW.param_mem hσ.le)).scomp σ hl
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto σ).eventually (eventually_lt_nhds hσ)] with r hr
    exact hW.map_axis r hr
  exact h1.unique h2

omit hW in
/-- Near the faces of the box every family has the same framing in the window. -/
lemma windowFrame_standard (hβ : IsLocalFamily β) (s : ℝ) {σ : ℝ} (hσ : 1 / 2 < |σ|) :
    windowFrame φ β (s, σ) = windowFrame φ β (0, σ) := by
  simp only [windowFrame, hβ.standard s σ hσ.le, hβ.standard 0 σ hσ.le,
    familyVel_standard hβ s hσ, familyVel_standard hβ 0 hσ]

end IsChartWindow

/-- The cores with the window following the family. -/
def spliceCurve (G : Tangle κ Coupon) (φ : Space → Space) (e₀ : G.Strand) (t₀ h : ℝ)
    (β : ℝ × ℝ → Space × Space) (e : G.Strand) (q : ℝ × ℝ) : Space :=
  open Classical in
  if e = e₀ ∧ |windowCoord t₀ h q.2| < 1 then φ (β (q.1, windowCoord t₀ h q.2)).1
  else G.curve e q.2

/-- The framings with the window following the family. -/
def spliceFrame (G : Tangle κ Coupon) (φ : Space → Space) (e₀ : G.Strand) (t₀ h : ℝ)
    (β : ℝ × ℝ → Space × Space) (e : G.Strand) (q : ℝ × ℝ) : Space :=
  open Classical in
  if e = e₀ ∧ |windowCoord t₀ h q.2| < 1 then windowFrame φ β (q.1, windowCoord t₀ h q.2)
  else framing G e q.2

namespace IsChartWindow

variable (hW : IsChartWindow G e₀ t₀ h δ φ) (hβ : IsLocalFamily β)
  (hframe : ∀ σ, |σ| ≤ 1 → framing G e₀ (t₀ + h * σ) = windowFrame φ β (0, σ))
include hW hβ

/-- Near a parameter off the window the spliced cores are the old ones. -/
lemma spliceCurve_of_far {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e)
    (hσ : e = e₀ → 1 / 2 < |windowCoord t₀ h t|) (s : ℝ) :
    spliceCurve G φ e₀ t₀ h β e (s, t) = G.curve e t := by
  unfold spliceCurve
  split_ifs with hc
  · obtain ⟨rfl, hlt⟩ := hc
    rw [hβ.standard _ _ (hσ rfl).le]
    exact (hW.curve_window ht hlt.le).1.symm
  · rfl

/-- The velocity of the spliced strand in the window. -/
lemma derivWithin_spliceCurve_of_mem {t : ℝ} (ht : t ∈ G.domain e₀)
    (hσ : |windowCoord t₀ h t| < 1) (s : ℝ) :
    derivWithin (fun u => spliceCurve G φ e₀ t₀ h β e₀ (s, u)) (G.domain e₀) t =
      h⁻¹ • fderiv ℝ φ (β (s, windowCoord t₀ h t)).1 (familyVel β (s, windowCoord t₀ h t)) := by
  set σ := windowCoord t₀ h t with hσdef
  set k := round (t - t₀)
  have hk : |t - t₀ - k| < h := by
    rwa [hσdef, windowCoord, abs_div, abs_of_pos hW.pos, div_lt_one hW.pos] at hσ
  have he : (fun u => spliceCurve G φ e₀ t₀ h β e₀ (s, u)) =ᶠ[𝓝 t]
      fun u => φ (β (s, (u - t₀ - k) / h)).1 := by
    have ho : IsOpen {u : ℝ | |u - t₀ - k| < h} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds hk] with u hu
    have e := windowCoord_of_near hW.lt_half hu
    rw [spliceCurve, if_pos ⟨rfl, by rwa [e, abs_div, abs_of_pos hW.pos, div_lt_one hW.pos]⟩, e]
  have hσk : (t - t₀ - k) / h = σ := rfl
  have ho : IsOpen {p : Space | |p 1| < 2} := isOpen_lt (by fun_prop) continuous_const
  have hm : (β (s, σ)).1 ∈ {p : Space | |p 1| < 2} := by
    exact lt_of_le_of_lt (family_mem hβ s hσ.le 1) one_lt_two
  have hγ : HasDerivAt (fun u => (β (s, u)).1) (familyVel β (s, σ)) σ :=
    ((hβ.smooth.fst.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      σ).hasDerivAt
  have hl : HasDerivAt (fun u : ℝ => (u - t₀ - k) / h) h⁻¹ t := by
    simpa using ((((hasDerivAt_id' t).sub_const t₀).sub_const (k : ℝ))).div_const h
  have hd : HasDerivAt (fun u => φ (β (s, (u - t₀ - k) / h)).1)
      (fderiv ℝ φ (β (s, σ)).1 (h⁻¹ • familyVel β (s, σ))) t :=
    ((hW.smooth.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq t ((hγ.scomp_of_eq t hl hσk.symm))
        (congrArg (fun x => (β (s, x)).1) hσk.symm)
  rw [(he.filter_mono nhdsWithin_le_nhds).derivWithin_eq he.eq_of_nhds,
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_domain G e₀ t ht), map_smul]

/-- The velocity of a spliced strand off the window. -/
lemma derivWithin_spliceCurve_of_notMem {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e)
    (hσ : ¬(e = e₀ ∧ |windowCoord t₀ h t| < 1)) (s : ℝ) :
    derivWithin (fun u => spliceCurve G φ e₀ t₀ h β e (s, u)) (G.domain e) t = speed G e t := by
  have hev : (fun u => spliceCurve G φ e₀ t₀ h β e (s, u)) =ᶠ[𝓝[G.domain e] t] G.curve e := by
    by_cases he : e = e₀
    · filter_upwards [(eventually_windowCoord_far hW.pos (not_lt.1 fun hlt => hσ ⟨he, hlt⟩)
        ).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hu'
      exact hW.spliceCurve_of_far hβ hu' (fun _ => by linarith) s
    · exact Eventually.of_forall fun u => if_neg fun h' => he h'.1
  rw [hev.derivWithin_eq (hev.eq_of_nhdsWithin ht), ← speed_eq_derivWithin]

include hframe

/-- Near a parameter off the window the spliced framings are the old ones. -/
lemma spliceFrame_of_far {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e)
    (hσ : e = e₀ → 1 / 2 < |windowCoord t₀ h t|) (s : ℝ) :
    spliceFrame G φ e₀ t₀ h β e (s, t) = framing G e t := by
  unfold spliceFrame
  split_ifs with hc
  · obtain ⟨rfl, hlt⟩ := hc
    rw [windowFrame_standard hβ s (hσ rfl), ← hframe _ hlt.le]
    exact (hW.curve_window ht hlt.le).2.symm
  · rfl

/-- A family that begins with the strand in the window gives a family of replacements. -/
theorem isReplacementFamily_splice {δ₀ : ℝ} (hG : IsBoxed G δ₀)
    (hzero : ∀ σ, (β (0, σ)).1 = axis σ) :
    IsReplacementFamily G (spliceCurve G φ e₀ t₀ h β) (spliceFrame G φ e₀ t₀ h β) := by
  classical
  have hp := hW.pos
  have hend : ∀ (i : Fin G.numEdges) (b : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| < h → ¬(Sum.inr i = e₀ ∧ |windowCoord t₀ h t| < 1) := by
    rintro i b t ht htb ⟨he, hlt⟩
    obtain ⟨k, hk, he'⟩ := hW.exists_shift (t := t) (by rw [← he]; exact ht) hlt.le
    subst he
    obtain rfl : k = 0 := hk
    rw [windowCoord, abs_div, abs_of_pos hp, div_lt_one hp, abs_lt] at hlt
    rw [windowCoord, mul_div_cancel₀ _ hp.ne', Int.cast_zero, add_zero] at he'
    rw [abs_lt] at htb
    fin_cases b <;> simp at htb <;>
      linarith [hW.lt_left, hW.lt_right, show (round (t - t₀) : ℝ) = 0 by linarith]
  have hout : ∀ (i : Fin G.numEdges) (b : Fin 2) (s : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| < h →
        spliceCurve G φ e₀ t₀ h β (Sum.inr i) (s, t) = G.curve (Sum.inr i) t ∧
        spliceFrame G φ e₀ t₀ h β (Sum.inr i) (s, t) = framing G (Sum.inr i) t :=
    fun i b s t ht htb => ⟨if_neg (hend i b t ht htb), if_neg (hend i b t ht htb)⟩
  have hO : IsOpen {p : Space | |p 1| < 2} := isOpen_lt (by fun_prop) continuous_const
  have hsm : ∀ e, ContDiffOn ℝ ∞ (spliceCurve G φ e₀ t₀ h β e) (univ ×ˢ G.domain e) ∧
      ContDiffOn ℝ ∞ (spliceFrame G φ e₀ t₀ h β e) (univ ×ˢ G.domain e) := by
    intro e
    have hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => G.curve e q.2) (univ ×ˢ G.domain e) :=
      (contDiffOn_curve G e).comp contDiff_snd.contDiffOn fun q hq => hq.2
    have hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => framing G e q.2) (univ ×ˢ G.domain e) :=
      (contDiffOn_framing G e).comp contDiff_snd.contDiffOn fun q hq => hq.2
    by_cases he : e = e₀
    swap
    · exact ⟨hc.congr fun q _ => if_neg fun h' => he h'.1,
        hf.congr fun q _ => if_neg fun h' => he h'.1⟩
    subst he
    have key : ∀ q ∈ (univ : Set ℝ) ×ˢ G.domain e,
        ContDiffWithinAt ℝ ∞ (spliceCurve G φ e t₀ h β e) (univ ×ˢ G.domain e) q ∧
        ContDiffWithinAt ℝ ∞ (spliceFrame G φ e t₀ h β e) (univ ×ˢ G.domain e) q := by
      intro q hq
      by_cases hlt : |windowCoord t₀ h q.2| < 1
      · set k := round (q.2 - t₀)
        have hk : |q.2 - t₀ - k| < h := by
          rwa [windowCoord, abs_div, abs_of_pos hp, div_lt_one hp] at hlt
        have hev : ∀ᶠ r : ℝ × ℝ in 𝓝 q, windowCoord t₀ h r.2 = (r.2 - t₀ - k) / h ∧
            |windowCoord t₀ h r.2| < 1 := by
          have ho : IsOpen {r : ℝ × ℝ | |r.2 - t₀ - k| < h} :=
            isOpen_lt (by fun_prop) continuous_const
          filter_upwards [ho.mem_nhds hk] with r hr
          have e := windowCoord_of_near hW.lt_half hr
          exact ⟨e, by rwa [e, abs_div, abs_of_pos hp, div_lt_one hp]⟩
        have hr : ContDiff ℝ ∞ fun r : ℝ × ℝ => (r.1, (r.2 - t₀ - k) / h) := by fun_prop
        have hm : (β (q.1, (q.2 - t₀ - k) / h)).1 ∈ {p : Space | |p 1| < 2} := by
          exact lt_of_le_of_lt (family_mem hβ q.1 hlt.le 1) one_lt_two
        have hφ := hW.smooth.contDiffAt (hO.mem_nhds hm)
        have hb := ((hβ.smooth.comp hr).fst).contDiffAt (x := q)
        have hb2 := ((hβ.smooth.comp hr).snd).contDiffAt (x := q)
        have hv := ((contDiff_familyVel hβ).comp hr).contDiffAt (x := q)
        have hd := (hφ.fderiv_right (m := ∞) le_rfl).comp q hb
        refine ⟨(hφ.comp q hb).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_, ?_⟩
        · filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with r hr
          rw [spliceCurve, if_pos ⟨rfl, hr.2⟩, hr.1]
          rfl
        · rw [spliceCurve, if_pos ⟨rfl, hlt⟩]
          rfl
        · have hA := hd.clm_apply hb2
          have hB := hd.clm_apply hv
          have hcross : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ =>
              windowFrame φ β (r.1, (r.2 - t₀ - k) / h)) q := by
            have ha := contDiffAt_euclidean.1 hA
            have hb := contDiffAt_euclidean.1 hB
            refine contDiffAt_euclidean.2 fun i => ?_
            fin_cases i
            · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
            · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
            · exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))
          refine hcross.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with r hr
            rw [spliceFrame, if_pos ⟨rfl, hr.2⟩, hr.1]
          · rw [spliceFrame, if_pos ⟨rfl, hlt⟩]
            rfl
      · have hev : ∀ᶠ r : ℝ × ℝ in 𝓝[univ ×ˢ G.domain e] q,
            r.2 ∈ G.domain e ∧ 1 / 2 < |windowCoord t₀ h r.2| := by
          filter_upwards [((continuous_snd.tendsto q).eventually
            (eventually_windowCoord_far hp (not_lt.1 hlt))).filter_mono nhdsWithin_le_nhds,
            self_mem_nhdsWithin] with r hr hr'
          exact ⟨hr'.2, by linarith⟩
        refine ⟨(hc q hq).congr_of_eventuallyEq ?_ ?_, (hf q hq).congr_of_eventuallyEq ?_ ?_⟩
        · filter_upwards [hev] with r hr
          exact hW.spliceCurve_of_far hβ hr.1 (fun _ => hr.2) r.1
        · exact if_neg fun h' => hlt h'.2
        · filter_upwards [hev] with r hr
          exact hW.spliceFrame_of_far hβ hframe hr.1 (fun _ => hr.2) r.1
        · exact if_neg fun h' => hlt h'.2
    exact ⟨fun q hq => (key q hq).1, fun q hq => (key q hq).2⟩
  have hslice : ∀ (s : ℝ) (e : G.Strand),
      MapsTo (fun t : ℝ => (s, t)) (G.domain e) (univ ×ˢ G.domain e) :=
    fun s e t ht => ⟨trivial, ht⟩
  have hinbox : ∀ s t, |windowCoord t₀ h t| < 1 →
      ∀ i, |(β (s, windowCoord t₀ h t)).1 i| ≤ 1 :=
    fun s t ht => family_mem hβ s ht.le
  refine ⟨fun e => (hsm e).1, fun e => (hsm e).2, fun s => ⟨fun e => ?_, fun e => ?_,
    fun i t => ?_, fun i t => ?_, fun e t ht => ?_, ?_, fun e t ht c => ?_, fun i b => ?_,
    fun i b hb => ⟨?_, ?_⟩⟩, fun e t ht => ?_, fun s e t ht => ?_, ?_⟩
  · exact (hsm e).1.comp (contDiff_const.prodMk contDiff_id).contDiffOn (hslice s e)
  · exact (hsm e).2.comp (contDiff_const.prodMk contDiff_id).contDiffOn (hslice s e)
  · simp only [spliceCurve, LineKink.IsLineWindow.windowCoord_add_one, periodic_curve G i t]
  · simp only [spliceFrame, LineKink.IsLineWindow.windowCoord_add_one, periodic_framing G i t]
  · by_cases hc : e = e₀ ∧ |windowCoord t₀ h t| < 1
    · obtain ⟨rfl, hlt⟩ := hc
      rw [hW.derivWithin_spliceCurve_of_mem hβ ht hlt, spliceFrame, if_pos ⟨rfl, hlt⟩]
      set q := (s, windowCoord t₀ h t)
      have h1 : LinearIndependent ℝ ![(β q).2, familyVel β q] := by
        have := hβ.independent s (windowCoord t₀ h t)
        rw [LinearIndependent.pair_iff] at this ⊢
        exact fun a b e => (this b a ((add_comm _ _).trans e)).symm
      have h2 : LinearIndependent ℝ ![fderiv ℝ φ (β q).1 (β q).2,
          fderiv ℝ φ (β q).1 (familyVel β q)] := by
        rw [LinearIndependent.pair_iff] at h1 ⊢
        exact fun a b e => h1 a b (hW.injective_fderiv _ (hinbox s t hlt)
          (by rw [map_add, map_smul, map_smul, e, map_zero]))
      have h3 := linearIndependent_crossVec h2
      rw [LinearIndependent.pair_iff] at h3 ⊢
      intro a b e
      obtain ⟨ha, hb⟩ := h3 (a * h⁻¹) b (by rw [mul_smul]; exact e)
      exact ⟨by simpa [hp.ne'] using ha, hb⟩
    · have hf : spliceFrame G φ e₀ t₀ h β e (s, t) = framing G e t := if_neg hc
      rw [hf, hW.derivWithin_spliceCurve_of_notMem hβ ht hc]
      exact independent G e ht
  · rintro ⟨a, x⟩ ⟨a', x'⟩ hx hx' e
    change spliceCurve G φ e₀ t₀ h β a (s, x) = spliceCurve G φ e₀ t₀ h β a' (s, x') at e
    have mixed : ∀ (a' : G.Strand) (x' : ℝ), x' ∈ G.domain a' →
        ¬(a' = e₀ ∧ |windowCoord t₀ h x'| < 1) → ∀ σ, |σ| < 1 →
        φ (β (s, σ)).1 ≠ G.curve a' x' := by
      intro a' x' hx' hn σ hσ e
      obtain ⟨σ', hσ', hsame⟩ := hW.only _ (family_mem hβ s hσ.le) a' x' hx' e.symm
      obtain ⟨hee, k, hk, hk'⟩ := hsame.exists_shift
      have hlt : |σ'| < 1 := LineKink.axis_mem_modelBox.1 (hσ' ▸ (hβ.mem_box_iff s σ).2 hσ)
      refine hn ⟨hee, ?_⟩
      rwa [show x' = t₀ + h * σ' + ((-k : ℤ) : ℝ) by push_cast; linarith, hW.windowCoord_param hlt]
    by_cases hc : a = e₀ ∧ |windowCoord t₀ h x| < 1 <;>
      by_cases hc' : a' = e₀ ∧ |windowCoord t₀ h x'| < 1
    · rw [spliceCurve, if_pos hc, spliceCurve, if_pos hc'] at e
      obtain ⟨rfl, hc⟩ := hc
      obtain ⟨rfl, hc'⟩ := hc'
      have hσ := hβ.injective s _ _ (hW.injOn (hinbox s x hc) (hinbox s x' hc') e)
      obtain ⟨k, hk, hkx⟩ := hW.exists_shift hx hc.le
      obtain ⟨k', hk', hkx'⟩ := hW.exists_shift hx' hc'.le
      have hz : (0 : ℤ) ∈ shiftSet G a' := by
        rcases a' with i | i
        exacts [trivial, rfl]
      refine sameParam_of_shift (shiftSet_sub_add hk' hk hz) ?_
      rw [hσ] at hkx
      push_cast
      linarith
    · rw [spliceCurve, if_pos hc, spliceCurve, if_neg hc'] at e
      exact absurd e (mixed a' x' hx' hc' _ hc.2)
    · rw [spliceCurve, if_neg hc, spliceCurve, if_pos hc'] at e
      exact absurd e.symm (mixed a x hx hc _ hc'.2)
    · rw [spliceCurve, if_neg hc, spliceCurve, if_neg hc'] at e
      exact sameParam_of_curve_eq G hx hx' e
  · show spliceCurve G φ e₀ t₀ h β e (s, t) ∉ _
    unfold spliceCurve
    split_ifs with hc
    · exact fun hm => (hW.mem _ (hinbox s t hc.2)).2.2 (mem_iUnion.2 ⟨c, hm⟩)
    · exact curve_notMem_coupon G e ht c
  · exact (hout i b s _ (end_mem_Icc b) (by simpa using hp)).1
  · rw [speed_eq_derivWithin]
    refine Filter.EventuallyEq.derivWithin_eq ?_
      (hout i b s _ (end_mem_Icc b) (by simpa using hp)).1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds ((b : ℕ) : ℝ) hp)] with u hu hu'
    exact (hout i b s u hu (by simpa [Real.dist_eq] using hu')).1
  · exact (hout i b s _ (end_mem_Icc b) (by simpa using hp)).2
  · constructor
    · show spliceCurve G φ e₀ t₀ h β e (0, t) = _
      unfold spliceCurve
      split_ifs with hc
      · obtain ⟨rfl, hlt⟩ := hc
        rw [hzero]
        exact (hW.curve_window ht hlt.le).1.symm
      · rfl
    · show spliceFrame G φ e₀ t₀ h β e (0, t) = _
      unfold spliceFrame
      split_ifs with hc
      · obtain ⟨rfl, hlt⟩ := hc
        rw [← hframe _ hlt.le]
        exact (hW.curve_window ht hlt.le).2.symm
      · rfl
  · show spliceCurve G φ e₀ t₀ h β e (s, t) ∈ modelBox
    unfold spliceCurve
    split_ifs with hc
    · exact (hW.mem _ (hinbox s t hc.2)).1
    · rcases e with i | i
      · exact (hG.loop_mem i t).1
      · exact hG.edge_mem i t (by simpa [EmbeddedRibbonGraph.domain] using ht)
  · exact ⟨h, hp, fun i b _ s t ht htb => hout i b s t ht htb⟩

end IsChartWindow

end Canon.Skein.RibbonTangle
