import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BendProfile
import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Window
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The two smoothings of the crossing diameters

In the window at the centre the crossing of the diameters is resolved by two pairs of arcs. With
the horizontal diameter over, the A-smoothing has its arcs in the second and fourth quadrants;
with the vertical one over, in the first and third.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.discSurface

open SmoothDisc MarkedSurface

/-- The smoothed arc of the model plane with signs `η` and `ε`. -/
def modelArc (η ε s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planePoint ((s + ε * Skein.smoothingWidth s) / 2) (η * ((s - ε * Skein.smoothingWidth s) / 2))

lemma contDiff_modelArc (η ε : ℝ) : ContDiff ℝ ∞ (modelArc η ε) := by
  have hg := Skein.contDiff_smoothingWidth
  exact contDiff_planePoint (((contDiff_id.add (contDiff_const.mul hg))).div_const 2)
    (contDiff_const.mul ((contDiff_id.sub (contDiff_const.mul hg)).div_const 2))

/-- The time change from an interval onto the line. -/
def stretch (u : ℝ) : ℝ := u / √(1 - u ^ 2)

lemma hasDerivAt_stretch {u : ℝ} (hu : u ^ 2 < 1) :
    HasDerivAt stretch (((1 - u ^ 2) * √(1 - u ^ 2))⁻¹) u := by
  have hd : 0 < 1 - u ^ 2 := by linarith
  have hs := Real.sqrt_pos.2 hd
  have h := (hasDerivAt_id u).div (((hasDerivAt_id u).fun_pow 2).const_sub 1 |>.sqrt hd.ne') hs.ne'
  refine h.congr_deriv ?_
  have h2 := Real.sq_sqrt hd.le
  simp
  field_simp
  rw [h2]
  ring

lemma stretch_sq {u : ℝ} (hu : u ^ 2 < 1) : stretch u ^ 2 = u ^ 2 / (1 - u ^ 2) := by
  rw [stretch, div_pow, Real.sq_sqrt (by linarith)]

lemma exists_stretch_eq (s : ℝ) : ∃ u : ℝ, u ^ 2 < 1 ∧ stretch u = s := by
  refine ⟨s / √(1 + s ^ 2), ?_, ?_⟩
  · rw [div_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
    linarith
  · have h : 1 - (s / √(1 + s ^ 2)) ^ 2 = (√(1 + s ^ 2))⁻¹ ^ 2 := by
      have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + s ^ 2 by positivity)
      have hp := Real.sqrt_pos.2 (show (0 : ℝ) < 1 + s ^ 2 by positivity)
      field_simp
      linarith
    rw [stretch, h, Real.sqrt_sq (inv_nonneg.2 (Real.sqrt_nonneg _))]
    field_simp

/-- The end segment of the smoothed arc with signs `η` and `ε` on the side of `u`. -/
def axisPoint (η ε u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if 0 < ε * u then planePoint u 0 else planePoint 0 (η * u)

/-- The smoothed arc in the disc, over `[-1, 1]`. -/
def discArc (η ε u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if u ^ 2 < 1 then compress (modelArc η ε (stretch u)) else axisPoint η ε u

variable {η ε : ℝ}

lemma discArc_eq_axisPoint (hη : η ^ 2 = 1) (hε : ε ^ 2 = 1) {u : ℝ} (hu : 1 / 4 < u ^ 2) :
    discArc η ε u = axisPoint η ε u := by
  unfold discArc
  split_ifs with h1
  swap
  · rfl
  have hd : 0 < 1 - u ^ 2 := by linarith
  have hs : 1 / 4 ≤ stretch u ^ 2 := by
    rw [stretch_sq h1, le_div_iff₀ hd]; nlinarith
  have hsq := Real.sqrt_pos.2 hd
  have hone : ∀ x : ℝ, x ^ 2 = stretch u ^ 2 → √(1 + x ^ 2) = (√(1 - u ^ 2))⁻¹ := fun x hx => by
    rw [hx, stretch_sq h1, show 1 + u ^ 2 / (1 - u ^ 2) = ((√(1 - u ^ 2))⁻¹) ^ 2 by
      rw [inv_pow, Real.sq_sqrt hd.le]; field_simp; ring, Real.sqrt_sq (by positivity)]
  have hsu : ∀ c : ℝ, c * stretch u / (√(1 - u ^ 2))⁻¹ = c * u := fun c => by
    rw [stretch]; field_simp
  have hgap := Skein.smoothingWidth_eq_abs (Skein.bend_eq_zero hs)
  unfold axisPoint
  split_ifs with h2
  · have hpos : ε * Skein.smoothingWidth (stretch u) = stretch u := by
      have h3 : 0 < ε * stretch u := by rw [stretch, ← mul_div_assoc]; positivity
      rw [hgap]
      rcases le_or_gt 0 (stretch u) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_neg h]; nlinarith
    have hv : modelArc η ε (stretch u) = planePoint (stretch u) 0 := by
      rw [modelArc, hpos]; exact plane_ext (by simp) (by simp)
    rw [hv]
    refine plane_ext ?_ (by simp [compress])
    simp only [compress, planePoint_zero, planePoint_one]
    rw [show (1 : ℝ) + stretch u ^ 2 + 0 ^ 2 = 1 + stretch u ^ 2 by ring, hone _ rfl]
    simpa using hsu 1
  · have hneg : ε * Skein.smoothingWidth (stretch u) = -stretch u := by
      have h3 : ε * stretch u ≤ 0 := by
        rw [stretch, ← mul_div_assoc]
        exact div_nonpos_of_nonpos_of_nonneg (not_lt.1 h2) hsq.le
      rw [hgap]
      rcases le_or_gt 0 (stretch u) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_neg h]; nlinarith
    have hv : modelArc η ε (stretch u) = planePoint 0 (η * stretch u) := by
      rw [modelArc, hneg]; exact plane_ext (by simp) (by simp)
    rw [hv]
    refine plane_ext (by simp [compress]) ?_
    simp only [compress, planePoint_zero, planePoint_one]
    rw [show (1 : ℝ) + 0 ^ 2 + (η * stretch u) ^ 2 = 1 + (η * stretch u) ^ 2 by ring,
      hone _ (by rw [mul_pow, hη, one_mul]), hsu η]

lemma discArc_eventuallyEq {u : ℝ} (hu : u ^ 2 < 1) :
    discArc η ε =ᶠ[𝓝 u] fun u => compress (modelArc η ε (stretch u)) :=
  eventuallyEq_of_mem ((isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hu)
    fun v hv => if_pos hv

lemma discArc_eventuallyEq_axis (hη : η ^ 2 = 1) (hε : ε ^ 2 = 1) {u : ℝ} (hu : 1 / 4 < u ^ 2) :
    discArc η ε =ᶠ[𝓝 u] fun v => if 0 < ε * u then planePoint v 0 else planePoint 0 (η * v) := by
  have hne : ε * u ≠ 0 :=
    mul_ne_zero (fun h => by simp [h] at hε) fun h => by norm_num [h] at hu
  have hc : ∀ᶠ v in 𝓝 u, (0 < ε * v ↔ 0 < ε * u) ∧ 1 / 4 < v ^ 2 := by
    refine Filter.Eventually.and ?_ ((isOpen_lt continuous_const (continuous_id.pow 2)).mem_nhds hu)
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [(isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds
        (show u ∈ {v | ε * v < 0} from h)] with v hv
      exact iff_of_false hv.le.not_gt h.le.not_gt
    · filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds
        (show u ∈ {v | 0 < ε * v} from h)] with v hv
      exact iff_of_true hv h
  filter_upwards [hc] with v hv
  simp only [discArc_eq_axisPoint hη hε hv.2, axisPoint, hv.1]

lemma deriv_planePoint_left (u : ℝ) : deriv (fun v => planePoint v 0) u = planePoint 1 0 :=
  (hasDerivAt_planePoint (hasDerivAt_id u) (hasDerivAt_const u 0)).deriv

lemma deriv_planePoint_right (c u : ℝ) :
    deriv (fun v => planePoint 0 (c * v)) u = planePoint 0 c :=
  (hasDerivAt_planePoint (hasDerivAt_const u 0)
    (by simpa using (hasDerivAt_id u).const_mul c)).deriv

lemma contDiff_discArc (hη : η ^ 2 = 1) (hε : ε ^ 2 = 1) : ContDiff ℝ ∞ (discArc η ε) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge (u ^ 2) 1 with h | h
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (discArc_eventuallyEq h)
    have hs : ContDiffAt ℝ ∞ stretch u :=
      contDiffAt_id.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
        (show (0 : ℝ) < 1 - u ^ 2 by linarith).ne')
        (Real.sqrt_pos.2 (show (0 : ℝ) < 1 - u ^ 2 by linarith)).ne'
    exact contDiff_compress.contDiffAt.comp u ((contDiff_modelArc η ε).contDiffAt.comp u hs)
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (discArc_eventuallyEq_axis hη hε (by linarith))
    split_ifs
    exacts [(contDiff_planePoint contDiff_id contDiff_const).contDiffAt,
      (contDiff_planePoint contDiff_const (contDiff_const.mul contDiff_id)).contDiffAt]

/-- The time change recovers the arc parameter from a point of the arc. -/
lemma modelArc_sum (hη : η ^ 2 = 1) (s : ℝ) :
    modelArc η ε s 0 + η * modelArc η ε s 1 = s := by
  simp only [modelArc, planePoint_zero, planePoint_one]
  linear_combination ((s - ε * Skein.smoothingWidth s) / 2) * hη

lemma modelArc_diff (hη : η ^ 2 = 1) (s : ℝ) :
    modelArc η ε s 0 - η * modelArc η ε s 1 = ε * Skein.smoothingWidth s := by
  simp only [modelArc, planePoint_zero, planePoint_one]
  linear_combination -((s - ε * Skein.smoothingWidth s) / 2) * hη

lemma modelArc_mul (hε : ε ^ 2 = 1) (s : ℝ) :
    modelArc η ε s 0 * modelArc η ε s 1 = -η * Skein.bend (s ^ 2) := by
  simp only [modelArc, planePoint_zero, planePoint_one]
  linear_combination (-(η * Skein.smoothingWidth s ^ 2) / 4) * hε -
    η / 4 * Skein.sq_smoothingWidth s

lemma deriv_discArc_ne (hη : η ^ 2 = 1) (hε : ε ^ 2 = 1) {u : ℝ} :
    deriv (discArc η ε) u ≠ 0 := by
  rcases lt_or_ge (u ^ 2) 1 with h | h
  · intro h0
    have hne : ‖discArc η ε u‖ < 1 := by
      rw [(discArc_eventuallyEq h).eq_of_nhds]; exact norm_compress_lt _
    have hd : 0 < 1 - discArc η ε u 0 ^ 2 - discArc η ε u 1 ^ 2 := by
      nlinarith [norm_sq_plane (discArc η ε u), norm_nonneg (discArc η ε u)]
    have hL : DifferentiableAt ℝ (fun z => expand z 0 + η * expand z 1) (discArc η ε u) := by
      have h0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (discArc η ε u) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
      have h1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) => z 1) (discArc η ε u) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
      have hs : DifferentiableAt ℝ
          (fun z : EuclideanSpace ℝ (Fin 2) => √(1 - z 0 ^ 2 - z 1 ^ 2)) (discArc η ε u) :=
        DifferentiableAt.sqrt (((differentiableAt_const (1 : ℝ)).sub (h0.pow 2)).sub (h1.pow 2))
          hd.ne'
      have hs0 := (Real.sqrt_pos.2 hd).ne'
      simp only [expand, planePoint_zero, planePoint_one]
      simp only [div_eq_mul_inv]
      exact (h0.fun_mul (hs.fun_inv hs0)).fun_add ((h1.fun_mul (hs.fun_inv hs0)).const_mul η)
    have hc := hL.hasFDerivAt.comp_hasDerivAt u
      ((contDiff_discArc hη hε).differentiable (by simp) u).hasDerivAt
    rw [h0, map_zero] at hc
    have he : ((fun z => expand z 0 + η * expand z 1) ∘ discArc η ε) =ᶠ[𝓝 u] stretch :=
      (discArc_eventuallyEq (η := η) (ε := ε) h).mono fun v hv => by
        simp [hv, expand_compress, modelArc_sum hη]
    have := (hc.congr_of_eventuallyEq he.symm).unique (hasDerivAt_stretch h)
    have hp : 0 < 1 - u ^ 2 := by linarith
    exact inv_ne_zero (mul_pos hp (Real.sqrt_pos.2 hp)).ne' this.symm
  · rw [(discArc_eventuallyEq_axis hη hε (by linarith)).deriv_eq]
    split_ifs
    · rw [deriv_planePoint_left]
      simp [planePoint_eq_zero]
    · rw [deriv_planePoint_right]
      have : η ≠ 0 := fun e => by simp [e] at hη
      simp [planePoint_eq_zero, this]

/-- One smoothed arc, over `[0, 1]`. -/
def smoothArc (η ε t : ℝ) : EuclideanSpace ℝ (Fin 2) := discArc η ε (2 * t - 1)

lemma deriv_smoothArc (hη : η ^ 2 = 1) (hε : ε ^ 2 = 1) (t : ℝ) :
    deriv (smoothArc η ε) t = (2 : ℝ) • deriv (discArc η ε) (2 * t - 1) := by
  have h : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  exact (((contDiff_discArc hη hε).differentiable (by simp) _).hasDerivAt.scomp t h).deriv

lemma smoothArc_inner {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    smoothArc η ε t = compress (modelArc η ε (stretch (2 * t - 1))) :=
  if_pos (by nlinarith [ht.1, ht.2])

lemma smoothArc_end (hη : η ^ 2 = 1) (b : Bool) : smoothArc η ε (endParam b) =
    if 0 < ε * (bif b then 1 else -1) then planePoint (bif b then 1 else -1) 0
    else planePoint 0 (η * (bif b then 1 else -1)) := by
  cases b <;> norm_num [smoothArc, discArc, axisPoint, endParam]

lemma isPlaneArc_smoothArc (hη : η = 1 ∨ η = -1) (hε : ε = 1 ∨ ε = -1) :
    IsPlaneArc cardinalPoints (smoothArc η ε) := by
  have hη' : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hε' : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨(contDiff_discArc hη' hε').comp (by fun_prop), fun t _ => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun t ht => ?_, fun s hs t ht h => ?_, fun h => ?_⟩
  · rw [deriv_smoothArc hη' hε']
    exact smul_ne_zero two_ne_zero (deriv_discArc_ne hη' hε')
  · rw [smoothArc_end hη']
    split_ifs <;> refine norm_planePoint_eq_one ?_ <;>
      rcases hη with rfl | rfl <;> cases b <;> norm_num
  · classical
    rw [smoothArc_end hη']
    rcases hη with rfl | rfl <;> rcases hε with rfl | rfl <;> cases b <;>
      norm_num [cardinalPoints, point]
  · have hu : (1 : ℝ) / 4 < (2 * endParam b - 1) ^ 2 := by cases b <;> norm_num [endParam]
    rw [smoothArc_end hη', deriv_smoothArc hη' hε',
      (discArc_eventuallyEq_axis hη' hε' hu).deriv_eq]
    cases b <;> norm_num [endParam] <;> split_ifs <;>
      simp [deriv_planePoint_left, deriv_planePoint_right] <;>
      rcases hη with rfl | rfl <;> norm_num
  · rw [smoothArc_inner ht]; exact norm_compress_lt _
  · rw [smoothArc_inner hs, smoothArc_inner ht] at h
    have h' := compress_injective h
    have he : stretch (2 * s - 1) = stretch (2 * t - 1) := by
      rw [← modelArc_sum (ε := ε) hη' (stretch (2 * s - 1)),
        ← modelArc_sum (ε := ε) hη' (stretch (2 * t - 1)), h']
    have hs' : (2 * s - 1) ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have ht' : (2 * t - 1) ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    have hmono : StrictMonoOn stretch (Ioo (-1) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun u hu => (hasDerivAt_stretch (by nlinarith [hu.1,
          hu.2])).continuousAt.continuousWithinAt)
        fun u hu => ?_
      rw [interior_Ioo] at hu
      rw [(hasDerivAt_stretch (u := u) (by nlinarith [hu.1, hu.2])).deriv]
      have : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      positivity
    have := hmono.injOn ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ he
    linarith
  · exfalso
    have h0 := smoothArc_end (ε := ε) hη' false
    have h1 := smoothArc_end (ε := ε) hη' true
    simp only [endParam, Bool.cond_false, Bool.cond_true] at h0 h1
    rw [h0, h1] at h
    have e0 := congrArg (fun v => v 0) h
    rcases hη with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num at e0

lemma planePoint_inj {a b c d : ℝ} : planePoint a b = planePoint c d ↔ a = c ∧ b = d :=
  ⟨fun h => ⟨by simpa using congrArg (fun v => v 0) h, by simpa using congrArg (fun v => v 1) h⟩,
    fun ⟨h₀, h₁⟩ => by rw [h₀, h₁]⟩

lemma smoothArc_ne (hη : η = 1 ∨ η = -1) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : smoothArc η 1 s ≠ smoothArc η (-1) t := by
  intro h
  rw [smoothArc_inner hs, smoothArc_inner ht] at h
  have h' := compress_injective h
  have hη' : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  have he : stretch (2 * s - 1) = stretch (2 * t - 1) := by
    rw [← modelArc_sum (ε := 1) hη' (stretch (2 * s - 1)),
      ← modelArc_sum (ε := -1) hη' (stretch (2 * t - 1)), h']
  rw [he] at h'
  have := congrArg (fun v => v 0) h'
  simp [modelArc] at this
  linarith [Skein.smoothingWidth_pos (stretch (2 * t - 1))]

lemma smoothing_isPlane (η : ℝ) (hη : η = 1 ∨ η = -1) : IsPlaneMulticurve cardinalPoints (n := 2)
    (fun _ => true) ![smoothArc η 1, smoothArc η (-1)] :=
  .of_arc_pair (fun _ => norm_val_cardinal) (isPlaneArc_smoothArc hη (.inl rfl))
    (isPlaneArc_smoothArc hη (.inr rfl)) (fun s hs t ht h => absurd h (smoothArc_ne hη hs ht))
    fun a b h => absurd h (by
      have hη' : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
      rw [smoothArc_end hη', smoothArc_end hη']
      rcases hη with rfl | rfl <;> cases a <;> cases b <;>
        norm_num [planePoint_inj])

/-- The smoothing of the crossing diameters with sign `η`: for `η = 1` the arcs are in the second
and fourth quadrants. -/
def smoothingDiagram (η : ℝ) (hη : η = 1 ∨ η = -1) : CurveDiagram (discSurface cardinalPoints) :=
  diagram cardinalPoints _ _ (smoothing_isPlane η hη)

/-- The smoothing as a link, all ends being at different points. -/
def smoothingLink (η : ℝ) (hη : η = 1 ∨ η = -1) : Link (discSurface cardinalPoints) :=
  planeLink (isArc := fun _ : Fin 2 => true) (γ := ![smoothArc η 1, smoothArc η (-1)])
    (smoothing_isPlane η hη)
    (injOn_arcs (Fin.forall_fin_two.2
      ⟨isPlaneArc_smoothArc hη (.inl rfl), isPlaneArc_smoothArc hη (.inr rfl)⟩)) 0
    (Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2 ⟨absurd rfl, fun _ s hs t ht he => absurd he (smoothArc_ne hη hs ht)⟩,
        Fin.forall_fin_two.2
          ⟨fun _ s hs t ht he => absurd he.symm (smoothArc_ne hη ht hs), absurd rfl⟩⟩)

end Canon.discSurface
