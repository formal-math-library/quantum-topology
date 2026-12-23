import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Drawing
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph

/-!
# A strand broken by two coupons, as a ribbon graph in space

The three arcs and two squares drawn by the closed diagram with two coupons one over the other,
framed parallel to the plane, and the round curve that runs straight past them. The framing
vectors are the velocities turned, scaled by a factor that goes from `1` to the inverse speed.

## Main definitions

* `Canon.ModifiedStrand.graph`: the broken strand.
* `Canon.ModifiedStrand.isFramedLinkBand_ovalBand`: the unbroken one is a framed circle.
-/

noncomputable section

open Set Real Filter Canon.SlicedTangle
open scoped Topology Manifold ContDiff

namespace Canon.ModifiedStrand

universe u v

/-! ### Framed plane curves -/

/-- The factor of a framing vector, from `1` at `k = 0` to the inverse speed at `k = 1`. -/
def factor (k : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ := (1 - k) + k * ‖w‖⁻¹

lemma factor_zero (w : EuclideanSpace ℝ (Fin 3)) : factor 0 w = 1 := by simp [factor]

lemma factor_one (w : EuclideanSpace ℝ (Fin 3)) : factor 1 w = ‖w‖⁻¹ := by simp [factor]

lemma factor_pos {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    0 < factor k w := by
  have h := inv_pos.2 (norm_pos_iff.2 hw)
  rcases hk.1.eq_or_lt with rfl | h0
  · rw [factor_zero]; exact one_pos
  · exact add_pos_of_nonneg_of_pos (by linarith [hk.2]) (mul_pos h0 h)

/-- A curve in the plane framed parallel to the plane. -/
def planeBand (k : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨c t, factor k (deriv c t) • planeFraming (deriv c t)⟩

/-- A smooth curve in the plane whose velocity never vanishes. -/
structure IsPlaneCurve (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ c
  deriv_one : ∀ t, deriv c t 1 = 0
  deriv_ne_zero : ∀ t, deriv c t ≠ 0

lemma IsPlaneCurve.contMDiff_planeBand {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : IsPlaneCurve c) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ)) (𝓡 3).tangent ∞ (fun p : ℝ × ℝ => planeBand p.1 c p.2) := by
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv c p.2 :=
    (contDiff_infty_iff_deriv.1 hc.smooth).2.comp contDiff_snd
  have hpf : ContDiff ℝ ∞ fun p : ℝ × ℝ => planeFraming (deriv c p.2) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [planeFraming]
    exacts [(contDiff_euclidean.1 hd 2).neg, contDiff_const, contDiff_euclidean.1 hd 0]
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (n := ∞)).comp (contMDiff_iff_contDiff.2 ((hc.smooth.comp contDiff_snd).prodMk
      (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul
        ((hd.norm ℝ fun p => hc.deriv_ne_zero p.2).inv fun p =>
          (norm_pos_iff.2 (hc.deriv_ne_zero p.2)).ne'))).smul hpf)) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞ _)

lemma IsPlaneCurve.contMDiff_planeBand_snd {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : IsPlaneCurve c) (k : ℝ) : ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞ (planeBand k c) :=
  hc.contMDiff_planeBand.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))

lemma IsPlaneCurve.linearIndependent {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : IsPlaneCurve c)
    {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    LinearIndependent ℝ
      ![deriv c t, factor k (deriv c t) • planeFraming (deriv c t)] := by
  have h := LinearIndependent.pair_iff.1 (RibbonGraphExamples.linearIndependent_planeFraming
    (hc.deriv_one t) (hc.deriv_ne_zero t))
  rw [LinearIndependent.pair_iff]
  intro a b e
  rw [smul_smul] at e
  obtain ⟨ha, hb⟩ := h a _ e
  exact ⟨ha, (mul_eq_zero.1 hb).resolve_right (factor_pos hk (hc.deriv_ne_zero t)).ne'⟩

lemma IsPlaneCurve.comp_affine {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : IsPlaneCurve c) {m : ℝ}
    (hm : m ≠ 0) (n : ℝ) : IsPlaneCurve fun t => c (n + m * t) := by
  have hd : ∀ t, deriv (fun t => c (n + m * t)) t = m • deriv c (n + m * t) := fun t =>
    (((hc.smooth.differentiable (by simp) _).hasDerivAt).scomp t
      ((((hasDerivAt_id' t).const_mul m).congr_deriv (mul_one m)).const_add n)).deriv
  exact ⟨hc.smooth.comp (by fun_prop), fun t => by simp [hd, hc.deriv_one],
    fun t => by rw [hd]; exact smul_ne_zero hm (hc.deriv_ne_zero _)⟩

lemma drawn_comp_affine {κ : Type u} (a : κ) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : IsPlaneCurve c) {m : ℝ} (hm : 0 < m) (n : ℝ) :
    drawn a (fun t => c (n + m * t)) (Icc 0 1) = drawn a c (Icc n (n + m)) := by
  have := drawn_eq_of_reparam a (θ := fun t => n + m * t)
    ((hc.comp_affine hm.ne' n).smooth.differentiable (by simp))
    (hc.smooth.differentiable (by simp))
    (fun t _ => ⟨m, hm, (((hasDerivAt_id' t).const_mul m).congr_deriv (mul_one m)).const_add n⟩)
    fun t _ => rfl
  simpa using this

/-- The derivative of a curve in the plane given by two coordinates. -/
lemma deriv_plane {f h : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (hh : DifferentiableAt ℝ h t) :
    deriv (fun t => (!₂[f t, 0, h t] : EuclideanSpace ℝ (Fin 3))) t =
      !₂[deriv f t, 0, deriv h t] :=
  RibbonGraphExamples.deriv_vec hf.hasDerivAt (hasDerivAt_const t 0) hh.hasDerivAt

lemma deriv_point {x : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (θ : ℝ) :
    deriv (point x) θ = !₂[deriv x θ, 0, -(5 / 4) * cos θ] := by
  rw [← (hasDerivAt_height θ).deriv]
  exact deriv_plane (hx.differentiable (by simp) θ) (contDiff_height.differentiable (by simp) θ)

lemma isPlaneCurve_point {x : ℝ → ℝ} (hx : ContDiff ℝ ∞ x)
    (h : ∀ θ, cos θ = 0 → deriv x θ ≠ 0) : IsPlaneCurve (point x) := by
  refine ⟨contDiff_point hx, fun θ => by simp [deriv_point hx], fun θ e => ?_⟩
  rw [deriv_point hx] at e
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  simp at e0 e2
  exact h θ e2 e0

lemma isPlaneCurve_outerCurve : IsPlaneCurve outerCurve :=
  isPlaneCurve_point contDiff_outer fun _ h => (deriv_at_turn h).2

lemma isPlaneCurve_ovalCurve : IsPlaneCurve ovalCurve :=
  isPlaneCurve_point contDiff_oval fun _ h => (deriv_at_turn h).1

lemma deriv_short_two (x : ℝ → ℝ) (hx : ContDiff ℝ ∞ x) (t : ℝ) :
    deriv (fun t => (!₂[x t, 0, 5 / 3 + 2 * t / 3] : EuclideanSpace ℝ (Fin 3))) t =
      !₂[deriv x t, 0, 2 / 3] :=
  RibbonGraphExamples.deriv_vec (hx.differentiable (by simp) t).hasDerivAt (hasDerivAt_const t 0)
    (by simpa using (((hasDerivAt_id t).const_mul 2).div_const 3).const_add (5 / 3 : ℝ))

lemma isPlaneCurve_short (p q : ℝ) : IsPlaneCurve fun t =>
    (!₂[p + q * bulge (2 * t), 0, 5 / 3 + 2 * t / 3] : EuclideanSpace ℝ (Fin 3)) := by
  have hx : ContDiff ℝ ∞ fun t => p + q * bulge (2 * t) :=
    contDiff_const.add (contDiff_const.mul (contDiff_bulge.comp (by fun_prop)))
  refine ⟨RibbonGraphExamples.contDiff_vec hx contDiff_const (by fun_prop),
    fun t => by simp [deriv_short_two _ hx], fun t e => ?_⟩
  rw [deriv_short_two _ hx] at e
  simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e

/-! ### The arcs -/

/-- The angle at which the long arc starts. -/
def firstAngle : ℝ := π + arcsin (8 / 15)

/-- The angle it runs through. -/
def arcLength : ℝ := 2 * π - 2 * arcsin (8 / 15)

lemma arcLength_pos : 0 < arcLength := by
  unfold arcLength
  linarith [arcsin_le_pi_div_two (8 / 15), pi_pos]

/-- The three arcs. -/
def arc : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun t => outerCurve (firstAngle + arcLength * t), shortLeftCurve, shortRightCurve]

lemma isPlaneCurve_arc (i : Fin 3) : IsPlaneCurve (arc i) := by
  fin_cases i
  · exact isPlaneCurve_outerCurve.comp_affine arcLength_pos.ne' _
  · show IsPlaneCurve shortLeftCurve
    rw [shortLeftCurve_eq]
    exact isPlaneCurve_short _ _
  · show IsPlaneCurve shortRightCurve
    rw [shortRightCurve_eq]
    exact isPlaneCurve_short _ _

/-- Near the coupons the long arc is on the right, or no lower or higher than their outer sides. -/
lemma sin_outer {θ : ℝ} (hθ : θ ∈ Icc firstAngle (firstAngle + arcLength)) (hc : cos θ ≤ 0) :
    8 / 15 ≤ |sin θ| ∧
      (θ ∈ Ioo firstAngle (firstAngle + arcLength) → 8 / 15 < |sin θ|) := by
  have hb0 : 0 ≤ arcsin (8 / 15) := arcsin_nonneg.2 (by norm_num)
  unfold firstAngle arcLength at hθ ⊢
  set b := arcsin (8 / 15)
  have hφ : |θ - 2 * π| ≤ π - b := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcφ : cos |θ - 2 * π| = cos θ := by rw [cos_abs, cos_sub_two_pi]
  have hcb : cos (π - b) = -√(1 - (8 / 15) ^ 2) := by rw [cos_pi_sub, cos_arcsin]
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - (8 / 15) ^ 2 by norm_num)
  have hsq := sin_sq_add_cos_sq θ
  constructor
  · have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (show π - b ≤ π by linarith) hφ
    rw [hcφ, hcb] at h
    nlinarith [sq_abs (sin θ), abs_nonneg (sin θ)]
  · intro hi
    have h := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (show π - b ≤ π by linarith)
      (abs_lt.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩ : |θ - 2 * π| < π - b)
    rw [hcφ, hcb] at h
    nlinarith [sq_abs (sin θ), abs_nonneg (sin θ)]

lemma sign_of_outer (θ : ℝ) : (0 < cos θ → 3 / 2 < outer θ ∧ 3 / 2 < oval θ) ∧
    (cos θ < 0 → outer θ < 3 / 2 ∧ oval θ < 3 / 2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := rightward h
    have := bend_lt_half (height_mem_Ioo h.ne')
    have := (bulge_mem (height θ - 1)).1
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := leftward h
    have := bend_lt_half (height_mem_Ioo h.ne)
    have := (dent_mem (height θ)).1
    constructor <;> linarith

/-- Either curve passes through each of its points once in a turn. -/
lemma exists_turns {x : ℝ → ℝ} (hx : x = outer ∨ x = oval) {s t : ℝ} (h : point x s = point x t) :
    ∃ k : ℤ, t = s + 2 * π * k := by
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [point, height] at e0 e2
  have hc : cos s = cos t := by
    have hsq : cos s ^ 2 = cos t ^ 2 := by rw [cos_sq', cos_sq', e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact e
    rcases lt_trichotomy (cos t) 0 with ht | ht | ht
    · have := (sign_of_outer t).2 ht
      have := (sign_of_outer s).1 (by linarith)
      rcases hx with rfl | rfl <;> linarith
    · linarith
    · have := (sign_of_outer t).1 ht
      have := (sign_of_outer s).2 (by linarith)
      rcases hx with rfl | rfl <;> linarith
  have := Real.Angle.cos_sin_inj hc e2
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at this
  obtain ⟨k, hk⟩ := this
  exact ⟨-k, by push_cast; linarith⟩

lemma arc_short {i : Fin 3} (hi : i ≠ 0) (t : ℝ) :
    arc i t 2 = 5 / 3 + 2 * t / 3 ∧ arc i t 0 ≤ 1 + bulge (arc i t 2 - 1) := by
  fin_cases i
  · exact absurd rfl hi
  · refine ⟨by simp [arc, shortLeftCurve], ?_⟩
    show shortLeftCurve t 0 ≤ 1 + bulge (shortLeftCurve t 2 - 1)
    simp [shortLeftCurve]
    linarith [shortLeft_le_one (5 / 3 + 2 * t / 3), (bulge_mem (5 / 3 + 2 * t / 3 - 1)).1]
  · refine ⟨by simp [arc, shortRightCurve], ?_⟩
    show shortRightCurve t 0 ≤ 1 + bulge (shortRightCurve t 2 - 1)
    simp [shortRightCurve]
    exact shortRight_le

lemma mem_arcInterval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    firstAngle + arcLength * t ∈ Icc firstAngle (firstAngle + arcLength) :=
  ⟨by nlinarith [arcLength_pos, ht.1], by nlinarith [arcLength_pos, ht.2]⟩

/-- Between the outer sides of the coupons the long arc is on the right side. -/
lemma outer_between {θ : ℝ} (hθ : θ ∈ Icc firstAngle (firstAngle + arcLength))
    (hz : height θ ∈ Ioo (4 / 3 : ℝ) (8 / 3)) : outer θ = 2 + bulge (height θ - 1) := by
  have hc : 0 < cos θ := not_le.1 fun hc => by
    have := (sin_outer hθ hc).1
    have h1 := hz.1
    have h2 := hz.2
    unfold height at h1 h2
    rcases abs_cases (sin θ) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
  obtain ⟨h1, h2⟩ := rightward hc
  rw [h2, h1, bend_of_mem ⟨by linarith [hz.1], by linarith [hz.2]⟩, sub_zero]

lemma injOn_arc :
    InjOn (fun p : Fin 3 × ℝ => arc p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ) 1} := by
  have hlr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Fin 3, i ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      arc 0 s ≠ arc i t := by
    intro s hs i hi t ht e
    obtain ⟨hz, hx⟩ := arc_short hi t
    rw [← e] at hz hx
    simp [arc, outerCurve, point] at hz hx
    rw [outer_between (mem_arcInterval hs) ⟨by linarith [ht.1], by linarith [ht.2]⟩] at hx
    linarith
  have h12 : ∀ s t : ℝ, arc 1 s ≠ arc 2 t := by
    intro s t e
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    simp [arc, shortLeftCurve, shortRightCurve] at e0 e2
    rw [show s = t by linarith] at e0
    exact (shortLeft_lt_shortRight _).ne e0
  rintro ⟨i, s⟩ hs ⟨j, t⟩ ht e
  simp only at e
  have hij : i = j := by
    by_contra hne
    fin_cases i <;> fin_cases j <;> first
      | exact hne rfl
      | exact hlr s hs _ (by decide) t ht e
      | exact hlr t ht _ (by decide) s hs e.symm
      | exact h12 s t e
      | exact h12 t s e.symm
  subst hij
  refine Prod.ext rfl ?_
  by_cases hi : i = 0
  · subst hi
    obtain ⟨k, hk⟩ := exists_turns (.inl rfl) e
    have hm : arcLength < 2 * π := by
      unfold arcLength
      linarith [arcsin_pos.2 (show (0 : ℝ) < 8 / 15 by norm_num)]
    obtain rfl : k = 0 := by
      rcases lt_trichotomy k 0 with h | h | h
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith [pi_pos, hs.1, hs.2, ht.1, ht.2, arcLength_pos]
      · exact h
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith [pi_pos, hs.1, hs.2, ht.1, ht.2, arcLength_pos]
    simp only [Int.cast_zero, mul_zero, add_zero] at hk
    nlinarith [arcLength_pos]
  · have := (arc_short hi s).1
    rw [e, (arc_short hi t).1] at this
    linarith

lemma sin_firstAngle : sin firstAngle = -(8 / 15) ∧ cos firstAngle < 0 ∧
    sin (firstAngle + arcLength) = 8 / 15 ∧ cos (firstAngle + arcLength) < 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := cos_left (y := 8 / 15) (by norm_num)
  unfold firstAngle arcLength
  rw [show π + arcsin (8 / 15) + (2 * π - 2 * arcsin (8 / 15)) = 3 * π - arcsin (8 / 15) by ring]
  exact ⟨h4, h1, h3, h2⟩

/-- At its two ends each arc is vertical and runs upwards. -/
lemma deriv_arc_end (i : Fin 3) (b : Fin 2) : ∃ v, 0 < v ∧ deriv (arc i) b.val = !₂[0, 0, v] := by
  by_cases hi : i = 0
  · subst hi
    obtain ⟨θ, hθ, hy⟩ : ∃ θ, θ = firstAngle + arcLength * (b.val : ℝ) ∧
        (sin θ = -(8 / 15) ∨ sin θ = 8 / 15) ∧ cos θ < 0 := by
      obtain ⟨h1, h2, h3, h4⟩ := sin_firstAngle
      refine ⟨_, rfl, ?_⟩
      fin_cases b <;> simp [h1, h2, h3, h4]
    refine ⟨arcLength * (-(5 / 4) * cos θ), mul_pos arcLength_pos (by linarith [hy.2]), ?_⟩
    show deriv (fun t => outerCurve (firstAngle + arcLength * t)) _ = _
    refine ((((contDiff_outerCurve.differentiable (by simp) _).hasDerivAt).scomp _
      ((((hasDerivAt_id' _).const_mul arcLength).congr_deriv (mul_one _)).const_add
        firstAngle)).deriv).trans ?_
    rw [← hθ, outerCurve, deriv_point contDiff_outer]
    have hd : deriv outer θ = 0 := by
      have hz : height θ = 8 / 3 ∨ height θ = 4 / 3 := by
        rcases hy.1 with h | h <;> [left; right] <;> rw [height, h] <;> norm_num
      have hdent : deriv dent (height θ) = 0 := by
        refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun z => (dent_mem z).2.trans_eq ?_)
        rcases hz with h | h <;> rw [h, dent_of_mem ⟨by norm_num, by norm_num⟩]
      have hev : outer =ᶠ[𝓝 θ] fun t => 1 - dent (height t) := by
        have hin : height θ ∈ Ioo (1 : ℝ) 3 := by rcases hz with h | h <;> rw [h] <;> norm_num
        filter_upwards [contDiff_height.continuous.continuousAt.preimage_mem_nhds
            (isOpen_Ioo.mem_nhds hin),
          continuous_cos.continuousAt.eventually (eventually_lt_nhds hy.2)] with t ht htc
        rw [(leftward htc).2, bend_of_mem (Ioo_subset_Icc_self ht), add_zero]
      have hh := ((contDiff_dent.differentiable (by simp) (height θ)).hasDerivAt.comp θ
        (hasDerivAt_height θ)).const_sub 1
      rw [hev.deriv_eq]
      refine hh.deriv.trans ?_
      rw [hdent, zero_mul, neg_zero]
    rw [hd]
    ext j; fin_cases j <;> simp
  · refine ⟨2 / 3, by norm_num, ?_⟩
    have hb : bulge (2 * (b.val : ℝ)) = 0 := bulge_of_notMem (by fin_cases b <;> simp)
    have key : ∀ p q : ℝ, deriv (fun t => (!₂[p + q * bulge (2 * t), 0, 5 / 3 + 2 * t / 3] :
        EuclideanSpace ℝ (Fin 3))) (b.val : ℝ) = !₂[0, 0, 2 / 3] := fun p q => by
      rw [deriv_short_two (fun t => p + q * bulge (2 * t))
        (contDiff_const.add (contDiff_const.mul (contDiff_bulge.comp (by fun_prop))))]
      have h0 : deriv (fun t : ℝ => bulge (2 * t)) (b.val : ℝ) = 0 :=
        IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z => hb.trans_le (bulge_mem _).1)
      rw [deriv_const_add, deriv_const_mul_field, h0, mul_zero]
    fin_cases i
    · exact absurd rfl hi
    · show deriv shortLeftCurve _ = _
      rw [shortLeftCurve_eq, key]
    · show deriv shortRightCurve _ = _
      rw [shortRightCurve_eq, key]

/-! ### The squares -/

/-- The squares of the two coupons. -/
def box (c : Fin 2) : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := couponBox (![1, 2] c) 0

lemma contDiff_box (c : Fin 2) : ContDiff ℝ ∞ (box c) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [box, couponBox] <;> fun_prop

lemma fderiv_box (c : Fin 2) (p q : ℝ × ℝ) :
    fderiv ℝ (box c) p q = !₂[q.1 / 2, 0, q.2 / 3] := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w.1 / 2, 0, w.2 / 3]
      map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a b => by ext i; fin_cases i <;> simp <;> ring }
  have h : box c = fun w => !₂[(1 / 4 : ℝ), 0, ![1, 2] c + 1 / 3] + L w := funext fun w => by
    ext i; fin_cases i <;> simp [box, couponBox, L]
  rw [h, fderiv_const_add, L.fderiv]
  rfl

lemma box_mem {c : Fin 2} {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    box c p 0 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
      box c p 2 ∈ Icc (![4 / 3, 7 / 3] c : ℝ) (![5 / 3, 8 / 3] c) := by
  have h1 : (0 : ℝ) ≤ p.1 := hp.1.1
  have h2 : (0 : ℝ) ≤ p.2 := hp.1.2
  have h3 : p.1 ≤ (1 : ℝ) := hp.2.1
  have h4 : p.2 ≤ (1 : ℝ) := hp.2.2
  refine ⟨?_, ?_⟩ <;> fin_cases c <;> simp [box, couponBox] <;> constructor <;> linarith

/-! ### The graph -/

section Graph

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {P V W : κ}
  (f : Coupon [(P, true)] [(V, true), (W, true)]) (g : Coupon [(V, true), (W, true)] [(P, true)])

/-- The two coupons. -/
def labels : Fin 2 → CouponLabel κ Coupon := ![⟨_, _, f⟩, ⟨_, _, g⟩]

/-- Where each end of an arc sits. -/
def place : Fin 3 × Fin 2 → Σ c, (labels f g c).Port
  | (0, 0) => ⟨1, .inr ⟨0, Nat.zero_lt_one⟩⟩
  | (0, 1) => ⟨0, .inl ⟨0, Nat.zero_lt_one⟩⟩
  | (1, 0) => ⟨0, .inr ⟨0, Nat.zero_lt_two⟩⟩
  | (1, 1) => ⟨1, .inl ⟨0, Nat.zero_lt_two⟩⟩
  | (2, 0) => ⟨0, .inr ⟨1, Nat.one_lt_two⟩⟩
  | (2, 1) => ⟨1, .inl ⟨1, Nat.one_lt_two⟩⟩

/-- Which end of an arc sits at a place. -/
def placed : (Σ c, (labels f g c).Port) → Fin 3 × Fin 2
  | ⟨0, .inl _⟩ => (0, 1)
  | ⟨0, .inr j⟩ => (if (j : ℕ) = 0 then 1 else 2, 0)
  | ⟨1, .inl j⟩ => (if (j : ℕ) = 0 then 1 else 2, 1)
  | ⟨1, .inr _⟩ => (0, 0)

/-- The ends of the arcs and the places correspond. -/
def ends : Fin 3 × Fin 2 ≃ (Σ c, (labels f g c).Port) ⊕ Fin 0 where
  toFun p := .inl (place f g p)
  invFun := Sum.elim (placed f g) fun e => e.elim0
  left_inv := by rintro ⟨i, b⟩; fin_cases i <;> fin_cases b <;> rfl
  right_inv := by
    rintro (⟨c, p⟩ | e)
    · fin_cases c
      · rcases p with ⟨_ | j, hj⟩ | ⟨_ | _ | j, hj⟩
        · rfl
        · exact absurd hj (by simp [labels])
        · rfl
        · rfl
        · exact absurd hj (by simp [labels])
      · rcases p with ⟨_ | _ | j, hj⟩ | ⟨_ | j, hj⟩
        · rfl
        · rfl
        · exact absurd hj (by simp [labels])
        · rfl
        · exact absurd hj (by simp [labels])
    · exact e.elim0

lemma attached_place (i : Fin 3) (b : Fin 2) :
    (![P, V, W] : Fin 3 → κ) i =
      ((labels f g (place f g (i, b)).1).portEnd (place f g (i, b)).2).1 ∧
      decide (b = 1) = (labels f g (place f g (i, b)).1).arrives (place f g (i, b)).2 ∧
      ((labels f g (place f g (i, b)).1).portEnd (place f g (i, b)).2).2 = true ∧
      arc i (b.val : ℝ) = box (place f g (i, b)).1
        ((labels f g (place f g (i, b)).1).portPoint (place f g (i, b)).2) := by
  have hb : bulge 0 = 0 ∧ bulge 2 = 0 :=
    ⟨bulge_of_notMem (by simp), bulge_of_notMem (by simp)⟩
  obtain ⟨h1, h2, h3, h4⟩ := sin_firstAngle
  have hl : ∀ θ, cos θ < 0 → (sin θ = -(8 / 15) ∨ sin θ = 8 / 15) → outer θ = 1 / 2 := by
    intro θ hc hs
    have hz : height θ ∈ Icc (4 / 3 : ℝ) (8 / 3) := by
      rcases hs with h | h <;> rw [height, h] <;> norm_num
    rw [(leftward hc).2, bend_of_mem ⟨by linarith [hz.1], by linarith [hz.2]⟩, dent_of_mem hz]
    norm_num
  have e0 := hl _ h2 (.inl h1)
  have e1 := hl _ h4 (.inr h3)
  fin_cases i <;> fin_cases b <;> refine ⟨rfl, rfl, rfl, ?_⟩ <;>
    (ext j; fin_cases j <;>
      simp [arc, place, labels, box, couponBox, CouponLabel.portPoint, outerCurve, point,
        shortLeftCurve, shortRightCurve, shortLeft, shortRight, height, h1, h3, e0, e1] <;>
      norm_num [hb])

/-- The strand broken by the two coupons, framed parallel to the plane. -/
def graph (k : Icc (0 : ℝ) 1) :
    EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numLoops := 0
  numEdges := 3
  numCoupons := 2
  numEnds := 0
  loop := Fin.elim0
  edge i := planeBand k (arc i)
  coupon := box
  loopColour := Fin.elim0
  edgeColour := ![P, V, W]
  label := labels f g
  endpoint := ends f g
  isFramedLinkBand := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  smooth_edge i := ((isPlaneCurve_arc i).contMDiff_planeBand_snd k).contMDiffOn
  independent_edge i t ht := by
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![mfderivWithin 𝓘(ℝ) (𝓡 3) (arc i) (Icc 0 1) t (1 : ℝ), _]
    rw [RibbonGraphExamples.mfderivWithin_eq_deriv
      ((isPlaneCurve_arc i).smooth.differentiable (by simp)) (uniqueDiffOn_Icc one_pos t ht)]
    exact (isPlaneCurve_arc i).linearIndependent k.2 t
  smooth_coupon c := contMDiff_iff_contDiff.2 (contDiff_box c)
  immersed_coupon c p _ a b h := by
    change differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (box c) p a = _ at h
    rw [RibbonGraphExamples.differential_eq_fderiv, fderiv_box, fderiv_box] at h
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp at e0 e2
    exact Prod.ext (by linarith) (by linarith)
  injOn_edge := injOn_arc
  injOn_coupon := by
    rintro ⟨c, p⟩ hp ⟨d, q⟩ hq e
    simp only at e
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
    have hc := (box_mem (c := c) hp).2
    have hd := (box_mem (c := d) hq).2
    simp [box, couponBox] at e0 e2 hc hd
    have hcd : c = d := by
      fin_cases c <;> fin_cases d <;> simp_all <;> linarith
    subst hcd
    exact Prod.ext rfl (Prod.ext (by linarith) (by linarith))
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon i t ht c := by
    rintro ⟨p, hp, e⟩
    obtain ⟨hx, hz⟩ := box_mem (c := c) hp
    rw [e] at hx hz
    by_cases hi : i = 0
    · subst hi
      have hin : firstAngle + arcLength * t ∈ Ioo firstAngle (firstAngle + arcLength) :=
        ⟨by nlinarith [arcLength_pos, ht.1], by nlinarith [arcLength_pos, ht.2]⟩
      have hcos : cos (firstAngle + arcLength * t) ≤ 0 := not_lt.1 fun hc => by
        have := ((sign_of_outer _).1 hc).1
        simp [planeBand, arc, outerCurve, point] at hx
        linarith
      have hsin := (sin_outer (Ioo_subset_Icc_self hin) hcos).2 hin
      simp [planeBand, arc, outerCurve, point, height] at hz
      rcases abs_cases (sin (firstAngle + arcLength * t)) with ⟨a, -⟩ | ⟨a, -⟩ <;>
        fin_cases c <;> simp at hz <;> linarith
    · have := (arc_short hi t).1
      simp only [planeBand] at hz
      rw [this] at hz
      fin_cases c <;> simp at hz <;> linarith [ht.1, ht.2]
  end_notMem_coupon i b e := e.elim0
  attached i b c p h := by
    obtain ⟨hc, hd, hu, hp⟩ := attached_place f g i b
    simp only [ends, Equiv.coe_fn_mk, Sum.inl.injEq] at h
    generalize place f g (i, b) = q at h hc hd hu hp
    subst h
    refine ⟨hc, hd, hp, ?_⟩
    obtain ⟨v, hv, hder⟩ := deriv_arc_end i b
    have hne : deriv (arc i) (b.val : ℝ) ≠ 0 := (isPlaneCurve_arc i).deriv_ne_zero _
    refine ⟨3 * v, -2 * (factor k (deriv (arc i) (b.val : ℝ)) * v), ?_, ?_, ?_, ?_⟩
    · rw [hu]; simpa using hv
    · have := mul_pos (factor_pos k.2 hne) hv
      nlinarith
    · show @Eq (EuclideanSpace ℝ (Fin 3))
        (mfderivWithin 𝓘(ℝ) (𝓡 3) (arc i) (Icc 0 1) (b.val : ℝ) (1 : ℝ))
        (_ • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (box c) _ (0, 1))
      rw [RibbonGraphExamples.mfderivWithin_eq_deriv
          ((isPlaneCurve_arc i).smooth.differentiable (by simp))
          (uniqueDiffOn_Icc one_pos _ (by fin_cases b <;> simp)),
        RibbonGraphExamples.differential_eq_fderiv, fderiv_box, hder]
      ext j; fin_cases j <;> simp
      ring
    · show @Eq (EuclideanSpace ℝ (Fin 3))
        (factor k (deriv (arc i) (b.val : ℝ)) • planeFraming (deriv (arc i) (b.val : ℝ)))
        (_ • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (box c) _ (1, 0))
      rw [RibbonGraphExamples.differential_eq_fderiv, fderiv_box, hder]
      ext j; fin_cases j <;> simp [planeFraming]
      ring

lemma velocity_graph (k : Icc (0 : ℝ) 1) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (graph f g k).velocity (Sum.inr i) t = deriv (arc i) t :=
  RibbonGraphExamples.mfderivWithin_eq_deriv
    ((isPlaneCurve_arc i).smooth.differentiable (by simp)) (uniqueDiffOn_Icc one_pos t ht)

lemma isPlaneFramed_graph : (graph f g ⟨0, left_mem_Icc.2 zero_le_one⟩).IsPlaneFramed := by
  rintro (e | e) t ht
  · exact e.elim0
  · rw [velocity_graph f g _ e ht]
    show factor 0 _ • planeFraming _ = _
    rw [factor_zero, one_smul]

/-- The graph draws what the closed diagram draws. -/
theorem drawnStrands_graph (k : Icc (0 : ℝ) 1) :
    (graph f g k).drawnStrands = (inserted f g).closeUp.drawnStrands := by
  rw [drawnStrands_closeUp, ← show firstAngle + arcLength = 3 * π - arcsin (8 / 15) by
    unfold firstAngle arcLength; ring,
    show π + arcsin (8 / 15) = firstAngle from rfl,
    ← drawn_comp_affine P isPlaneCurve_outerCurve arcLength_pos]
  ext q
  simp only [EmbeddedRibbonGraph.drawnStrands, drawn, mem_union, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨e | e, t, ht, rfl⟩
    · exact e.elim0
    · rw [velocity_graph f g k e ht]
      fin_cases e
      · exact .inl (.inl ⟨t, ht, rfl⟩)
      · exact .inl (.inr ⟨t, ht, rfl⟩)
      · exact .inr ⟨t, ht, rfl⟩
  · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨.inr (0 : Fin 3), t, ht, by rw [velocity_graph f g k 0 ht]; rfl⟩
    · exact ⟨.inr (1 : Fin 3), t, ht, by rw [velocity_graph f g k 1 ht]; rfl⟩
    · exact ⟨.inr (2 : Fin 3), t, ht, by rw [velocity_graph f g k 2 ht]; rfl⟩

/-- The graph has the coupons of the diagram. -/
theorem drawnCoupons_graph (k : Icc (0 : ℝ) 1) :
    (graph f g k).drawnCoupons = (inserted f g).closeUp.drawnCoupons := by
  ext ⟨a, B⟩
  simp only [EmbeddedRibbonGraph.drawnCoupons, SlicedTangle.drawnCoupons, mem_range,
    mem_ofPred_eq]
  constructor
  · rintro ⟨c, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    fin_cases c
    · exact ⟨1, ⟨[], .coupon f, [(P, false)]⟩, rfl, rfl,
        fun p => by simp [graph, box, couponBox]⟩
    · exact ⟨2, ⟨[], .coupon g, [(P, false)]⟩, rfl, rfl,
        fun p => by simp [graph, box, couponBox]⟩
  · rintro ⟨n, x, hx, hgen, hB⟩
    obtain ⟨s, t, bx⟩ := a
    simp only [CouponLabel.bottom_mk, CouponLabel.top_mk, CouponLabel.box_mk] at hgen
    rcases n with _ | _ | _ | _ | n
    · cases hx; cases hgen
    · cases hx; cases hgen
      exact ⟨(0 : Fin 2), Prod.ext rfl (funext fun p => by
        simp [hB, graph, box, couponBox, Slice.whisker])⟩
    · cases hx; cases hgen
      exact ⟨(1 : Fin 2), Prod.ext rfl (funext fun p => by
        simp [hB, graph, box, couponBox, Slice.whisker])⟩
    · cases hx; cases hgen
    · cases hx

end Graph

/-! ### The unbroken strand -/

/-- The round curve once in unit time. -/
def ovalLoop (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ovalCurve (π + arcsin (4 / 5) + 2 * π * t)

lemma isPlaneCurve_ovalLoop : IsPlaneCurve ovalLoop :=
  isPlaneCurve_ovalCurve.comp_affine (by positivity) _

lemma periodic_ovalLoop : Function.Periodic ovalLoop 1 := fun t => by
  unfold ovalLoop ovalCurve point
  rw [show π + arcsin (4 / 5) + 2 * π * (t + 1) = π + arcsin (4 / 5) + 2 * π * t + 2 * π by ring,
    periodic_oval, periodic_height]

/-- The round curve framed parallel to the plane by unit vectors. -/
lemma isFramedLinkBand_ovalBand : IsFramedLinkBand fun _ : Fin 1 => planeBand 1 ovalLoop where
  smooth _ := isPlaneCurve_ovalLoop.contMDiff_planeBand_snd 1
  periodic _ t := by
    have hd : deriv ovalLoop (t + 1) = deriv ovalLoop t := by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f t) (funext periodic_ovalLoop)
    simp only [planeBand, hd]
    exact congrArg (fun a => (⟨a, factor 1 (deriv ovalLoop t) • planeFraming (deriv ovalLoop t)⟩ :
      TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) (periodic_ovalLoop t)
  injective i j s t h := by
    obtain ⟨k, hk⟩ := exists_turns (.inr rfl) h
    exact ⟨Subsingleton.elim i j, k, mul_left_cancel₀ (b := t) two_pi_pos.ne' (by linarith)⟩
  independent _ t := by
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3)) ![curveVelocity (𝓡 3) ovalLoop t, _]
    rw [RibbonGraphExamples.curveVelocity_eq_deriv]
    exact isPlaneCurve_ovalLoop.linearIndependent (right_mem_Icc.2 zero_le_one) t

/-- In one turn it covers the closing pieces and the straight segment. -/
lemma drawn_ovalLoop {κ : Type u} (a : κ) :
    drawn a ovalLoop univ =
      closing a ∪ (fun z => (a, !₂[1, 0, z], !₂[0, 0, 1])) '' Icc (1 : ℝ) 3 := by
  rw [← drawn_oval, show 3 * π + arcsin (4 / 5) = π + arcsin (4 / 5) + 2 * π by ring,
    ← drawn_comp_affine a isPlaneCurve_ovalCurve two_pi_pos]
  refine Subset.antisymm ?_ (image_mono (subset_univ _))
  rintro _ ⟨t, -, rfl⟩
  refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  show (a, ovalLoop (Int.fract t), directionOf (deriv ovalLoop (Int.fract t))) = _
  have hp : ovalLoop (Int.fract t) = ovalLoop t := by
    simpa using periodic_ovalLoop.sub_int_mul_eq (x := t) ⌊t⌋
  have hd : deriv ovalLoop (Int.fract t) = deriv ovalLoop t := by
    have hper : Function.Periodic (deriv ovalLoop) 1 := fun u => by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f u) (funext periodic_ovalLoop)
    simpa using hper.sub_int_mul_eq (x := t) ⌊t⌋
  rw [hp, hd]

end Canon.ModifiedStrand

end
