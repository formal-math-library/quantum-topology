import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.RadialPush
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Pushing away from a point inside a region between two graphs

The region between the graphs of `-G` and `G` over an open interval containing `2`, for a smooth
`G` positive there, is a plane centred at `(2, 0)`. A push of this plane extends by the identity
to a smooth family of injective maps of the plane without that point.
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology

namespace Canon.Skein.DiscPlumbing

open Plumbing

/-- An interval about `2` and a smooth function positive on it. -/
structure LobeChart where
  /-- The left end of the interval. -/
  left : ℝ
  /-- The right end of the interval. -/
  right : ℝ
  /-- The half-height over the interval. -/
  top : ℝ → ℝ
  left_lt : left < 2
  lt_right : 2 < right
  smooth : ContDiff ℝ ∞ top
  pos : ∀ x ∈ Ioo left right, 0 < top x

namespace LobeChart

variable (L : LobeChart)

/-- The region of the chart. -/
def region : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo L.left L.right ∧ |p.2| < L.top p.1}

/-- The shift that puts `2` at the origin of the first coordinate. -/
def shift : ℝ := tan (π * ((2 - L.left) / (L.right - L.left) - 1 / 2))

/-- The first coordinate of the point of the chart. -/
def across (s : ℝ) : ℝ :=
  L.left + (L.right - L.left) * (1 / 2 + arctan (s + L.shift) / π)

/-- The chart of the region on the plane. -/
def chart (w : ℝ × ℝ) : ℝ × ℝ := (L.across w.1, L.top (L.across w.1) * (2 / π * arctan w.2))

/-- The coordinates of a point of the region. -/
def coord (p : ℝ × ℝ) : ℝ × ℝ :=
  (tan (π * ((p.1 - L.left) / (L.right - L.left) - 1 / 2)) - L.shift,
    tan (π / 2 * (p.2 / L.top p.1)))

/-- The interval is nondegenerate. -/
lemma width_pos : 0 < L.right - L.left := by linarith [L.left_lt, L.lt_right]

/-- The chart takes values in the interval. -/
lemma across_mem (s : ℝ) : L.across s ∈ Ioo L.left L.right := by
  have h1 := neg_pi_div_two_lt_arctan (s + L.shift)
  have h2 := arctan_lt_pi_div_two (s + L.shift)
  have hlo : 0 < 1 / 2 + arctan (s + L.shift) / π := by
    field_simp
    linarith
  have hhi : 1 / 2 + arctan (s + L.shift) / π < 1 := by
    field_simp
    linarith
  have := L.width_pos
  constructor <;> unfold across <;> nlinarith

/-- The chart takes values in the region. -/
lemma chart_mem (w : ℝ × ℝ) : L.chart w ∈ L.region := by
  refine ⟨L.across_mem w.1, ?_⟩
  have hb : |2 / π * arctan w.2| < 1 := by
    have h1 := neg_pi_div_two_lt_arctan w.2
    have h2 := arctan_lt_pi_div_two w.2
    rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one pi_pos]
    have : |arctan w.2| < π / 2 := abs_lt.2 ⟨by linarith, h2⟩
    linarith
  show |L.top (L.across w.1) * _| < _
  rw [abs_mul, abs_of_pos (L.pos _ (L.across_mem _))]
  exact mul_lt_of_lt_one_right (L.pos _ (L.across_mem _)) hb

/-- The angle of the first coordinate lies in the domain of the tangent. -/
lemma angle_fst_mem {x : ℝ} (hx : x ∈ Ioo L.left L.right) :
    π * ((x - L.left) / (L.right - L.left) - 1 / 2) ∈ Ioo (-(π / 2)) (π / 2) := by
  have h0 : 0 < (x - L.left) / (L.right - L.left) := div_pos (by linarith [hx.1]) L.width_pos
  have h1 : (x - L.left) / (L.right - L.left) < 1 := by
    rw [div_lt_one L.width_pos]; linarith [hx.2]
  constructor <;> nlinarith [pi_pos]

/-- The angle of the second coordinate lies in the domain of the tangent. -/
lemma angle_snd_mem {p : ℝ × ℝ} (hp : p ∈ L.region) :
    π / 2 * (p.2 / L.top p.1) ∈ Ioo (-(π / 2)) (π / 2) := by
  have hG := L.pos _ hp.1
  have h : |p.2 / L.top p.1| < 1 := by
    rw [abs_div, abs_of_pos hG, div_lt_one hG]; exact hp.2
  rw [abs_lt] at h
  constructor <;> nlinarith [pi_pos]

/-- The coordinates invert the chart. -/
lemma coord_chart (w : ℝ × ℝ) : L.coord (L.chart w) = w := by
  have hW := L.width_pos.ne'
  have hG := (L.pos _ (L.across_mem w.1)).ne'
  have hπ := pi_pos.ne'
  refine Prod.ext ?_ ?_
  · have e : π * ((L.across w.1 - L.left) / (L.right - L.left) - 1 / 2) =
        arctan (w.1 + L.shift) := by
      unfold across; field_simp; ring
    show tan (π * ((L.across w.1 - L.left) / (L.right - L.left) - 1 / 2)) - L.shift = w.1
    rw [e, tan_arctan, add_sub_cancel_right]
  · have e : π / 2 * (L.top (L.across w.1) * (2 / π * arctan w.2) / L.top (L.across w.1)) =
        arctan w.2 := by
      field_simp
    simp only [coord, chart, e, tan_arctan]

/-- The chart inverts the coordinates on the region. -/
lemma chart_coord {p : ℝ × ℝ} (hp : p ∈ L.region) : L.chart (L.coord p) = p := by
  have hW := L.width_pos.ne'
  have hG := (L.pos _ hp.1).ne'
  have hπ := pi_pos.ne'
  obtain ⟨a1, a2⟩ := L.angle_fst_mem hp.1
  obtain ⟨b1, b2⟩ := L.angle_snd_mem hp
  have e : L.across (L.coord p).1 = p.1 := by
    unfold across coord
    rw [sub_add_cancel, arctan_tan a1 a2]
    field_simp
    ring
  refine Prod.ext e ?_
  show L.top (L.across (L.coord p).1) * (2 / π * arctan (tan (π / 2 * (p.2 / L.top p.1)))) = p.2
  rw [e, arctan_tan b1 b2]
  field_simp

/-- The centre of the chart is the point `(2, 0)`. -/
lemma chart_eq_centre {w : ℝ × ℝ} : L.chart w = (2, 0) ↔ w = 0 := by
  have hc : ((2 : ℝ), (0 : ℝ)) ∈ L.region :=
    ⟨⟨L.left_lt, L.lt_right⟩, by simpa using L.pos 2 ⟨L.left_lt, L.lt_right⟩⟩
  have h0 : L.coord (2, 0) = 0 := by simp [coord, shift]
  constructor
  · intro h
    rw [← L.coord_chart w, h, h0]
  · rintro rfl
    rw [← h0, L.chart_coord hc]

/-- The region is open. -/
lemma isOpen_region : IsOpen L.region :=
  (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.abs (L.smooth.continuous.comp continuous_fst))

/-- The chart is smooth. -/
lemma contDiff_chart : ContDiff ℝ ∞ L.chart := by
  have ha : ContDiff ℝ ∞ fun w : ℝ × ℝ => L.across w.1 :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.add
      ((contDiff_arctan.comp (contDiff_fst.add contDiff_const)).div_const _)))
  exact ha.prodMk ((L.smooth.comp ha).mul (contDiff_const.mul (contDiff_arctan.comp contDiff_snd)))

/-- The coordinates are smooth on the region. -/
lemma contDiffAt_coord {p : ℝ × ℝ} (hp : p ∈ L.region) : ContDiffAt ℝ ∞ L.coord p := by
  have h1 := L.angle_fst_mem hp.1
  have h2 := L.angle_snd_mem hp
  refine ContDiffAt.prodMk (ContDiffAt.sub ?_ contDiffAt_const) ?_
  · exact ContDiffAt.comp p (g := tan)
      (f := fun x : ℝ × ℝ => π * ((x.1 - L.left) / (L.right - L.left) - 1 / 2))
      (Real.contDiffAt_tan.2 (cos_pos_of_mem_Ioo h1).ne')
      (contDiffAt_const.mul (((contDiffAt_fst.sub contDiffAt_const).div_const _).sub
        contDiffAt_const))
  · exact ContDiffAt.comp p (g := tan) (f := fun x : ℝ × ℝ => π / 2 * (x.2 / L.top x.1))
      (Real.contDiffAt_tan.2 (cos_pos_of_mem_Ioo h2).ne')
      (contDiffAt_const.mul (contDiffAt_snd.div (L.smooth.contDiffAt.comp p contDiffAt_fst)
        (L.pos _ hp.1).ne'))

/-- The chart has injective differential. -/
lemma injective_fderiv_chart (w : ℝ × ℝ) : Injective (fderiv ℝ L.chart w) := by
  have h := fderiv_comp w ((L.contDiffAt_coord (L.chart_mem w)).differentiableAt (by simp))
    (L.contDiff_chart.differentiable (by simp) w)
  rw [show L.coord ∘ L.chart = id from funext L.coord_chart, fderiv_id] at h
  refine Injective.of_comp (f := fderiv ℝ L.coord (L.chart w)) ?_
  rw [← ContinuousLinearMap.coe_comp, ← h]
  exact fun a b hab => hab

/-- The coordinates have injective differential on the region. -/
lemma injective_fderiv_coord {p : ℝ × ℝ} (hp : p ∈ L.region) :
    Injective (fderiv ℝ L.coord p) := by
  have h := fderiv_comp p (L.contDiff_chart.differentiable (by simp) (L.coord p))
    ((L.contDiffAt_coord hp).differentiableAt (by simp))
  have he : L.chart ∘ L.coord =ᶠ[𝓝 p] id := by
    filter_upwards [L.isOpen_region.mem_nhds hp] with q hq
    exact L.chart_coord hq
  rw [he.fderiv_eq, fderiv_id] at h
  refine Injective.of_comp (f := fderiv ℝ L.chart (L.coord p)) ?_
  rw [← ContinuousLinearMap.coe_comp, ← h]
  exact fun a b hab => hab

variable (P : Push)

open Classical in
/-- The push at time `s` carried to the region, the identity elsewhere. -/
def push (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p ∈ L.region then L.chart (P.toFun s (L.coord p)) else p

/-- Outside the region nothing moves. -/
lemma push_of_notMem {p : ℝ × ℝ} (hp : p ∉ L.region) (s : ℝ) : L.push P s p = p := if_neg hp

/-- The push on the region. -/
lemma push_of_mem {p : ℝ × ℝ} (hp : p ∈ L.region) (s : ℝ) :
    L.push P s p = L.chart (P.toFun s (L.coord p)) := if_pos hp

/-- A point is pushed into the region exactly if it lies there. -/
lemma push_mem_region {p : ℝ × ℝ} (s : ℝ) : L.push P s p ∈ L.region ↔ p ∈ L.region := by
  by_cases hp : p ∈ L.region
  · simp [L.push_of_mem P hp, L.chart_mem, hp]
  · simp [L.push_of_notMem P hp, hp]

/-- At time zero nothing moves. -/
lemma push_zero (p : ℝ × ℝ) : L.push P 0 p = p := by
  by_cases hp : p ∈ L.region
  · rw [L.push_of_mem P hp, P.toFun_zero, L.chart_coord hp]
  · exact L.push_of_notMem P hp 0

/-- Coordinates vanish only at the centre. -/
lemma coord_ne_zero {p : ℝ × ℝ} (hp : p ∈ L.region) (h : p ≠ (2, 0)) : L.coord p ≠ 0 := fun e =>
  h (by rw [← L.chart_coord hp, L.chart_eq_centre.2 e])

/-- The push keeps away from the centre. -/
lemma push_ne_centre (s : ℝ) {p : ℝ × ℝ} (h : p ≠ (2, 0)) : L.push P s p ≠ (2, 0) := by
  by_cases hp : p ∈ L.region
  · rw [L.push_of_mem P hp, Ne, L.chart_eq_centre]
    exact P.toFun_ne_zero s (L.coord_ne_zero hp h)
  · rwa [L.push_of_notMem P hp]

/-- The push is injective away from the centre. -/
lemma injOn_push (s : ℝ) : InjOn (L.push P s) {p | p ≠ (2, 0)} := by
  intro p hp q hq h
  by_cases h1 : p ∈ L.region
  · have h2 : q ∈ L.region := (L.push_mem_region P s).1 (h ▸ (L.push_mem_region P s).2 h1)
    rw [L.push_of_mem P h1, L.push_of_mem P h2] at h
    have h' := congrArg L.coord h
    rw [L.coord_chart, L.coord_chart] at h'
    rw [← L.chart_coord h1, ← L.chart_coord h2,
      P.injOn_toFun s (L.coord_ne_zero h1 hp) (L.coord_ne_zero h2 hq) h']
  · have h2 : q ∉ L.region := fun hm => h1 ((L.push_mem_region P s).1
      (h ▸ (L.push_mem_region P s).2 hm))
    rwa [L.push_of_notMem P h1, L.push_of_notMem P h2] at h

/-- Near a point outside the moved disc nothing moves. -/
lemma push_eventually_eq_self {p : ℝ × ℝ}
    (hp : p ∉ L.chart '' {w | radiusSq w ≤ 2 * P.cutoff}) :
    ∀ᶠ q in 𝓝 p, ∀ s, L.push P s q = q := by
  have hK : IsCompact {w : ℝ × ℝ | radiusSq w ≤ 2 * P.cutoff} :=
    (isCompact_closedBall (0 : ℝ × ℝ) √(2 * P.cutoff)).of_isClosed_subset
      (isClosed_le contDiff_radiusSq.continuous continuous_const) fun w hw => by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, norm_eq_abs,
          norm_eq_abs]
        have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ 2 * P.cutoff := hw
        constructor <;> refine Real.le_sqrt_of_sq_le ?_ <;> rw [sq_abs] <;>
          nlinarith [sq_nonneg w.1, sq_nonneg w.2]
  refine ((hK.image L.contDiff_chart.continuous).isClosed.isOpen_compl.eventually_mem hp).mono
    fun q hq s => ?_
  by_cases hq' : q ∈ L.region
  · rw [L.push_of_mem P hq', P.toFun_eq_self_of_le, L.chart_coord hq']
    exact le_of_not_ge fun hle => hq ⟨L.coord q, hle, L.chart_coord hq'⟩
  · exact L.push_of_notMem P hq' s

/-- The push is smooth away from the centre. -/
lemma contDiffAt_push (s : ℝ) {p : ℝ × ℝ} (hp : p ≠ (2, 0)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => L.push P q.1 q.2) (s, p) := by
  by_cases h : p ∈ L.region
  · have he : (fun q : ℝ × (ℝ × ℝ) => L.push P q.1 q.2) =ᶠ[𝓝 (s, p)]
        fun q => L.chart (P.toFun q.1 (L.coord q.2)) := by
      filter_upwards [continuous_snd.continuousAt.eventually_mem (L.isOpen_region.mem_nhds h)]
        with q hq
      exact L.push_of_mem P hq q.1
    refine ContDiffAt.congr_of_eventuallyEq ?_ he
    have hin : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => (q.1, L.coord q.2)) (s, p) :=
      contDiffAt_fst.prodMk (ContDiffAt.comp (s, p) (L.contDiffAt_coord h) contDiffAt_snd)
    have hout : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => P.toFun q.1 q.2) (s, L.coord p) :=
      P.contDiffAt_toFun (p := (s, L.coord p)) (L.coord_ne_zero h hp)
    exact ContDiffAt.comp (s, p) (g := L.chart) L.contDiff_chart.contDiffAt
      (ContDiffAt.comp (s, p) (g := fun q : ℝ × (ℝ × ℝ) => P.toFun q.1 q.2)
        (f := fun q : ℝ × (ℝ × ℝ) => (q.1, L.coord q.2)) hout hin)
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    have hm : p ∉ L.chart '' {w | radiusSq w ≤ 2 * P.cutoff} := by
      rintro ⟨w, -, rfl⟩
      exact h (L.chart_mem w)
    filter_upwards [continuous_snd.continuousAt.eventually (L.push_eventually_eq_self P hm)]
      with q hq
    exact hq q.1

/-- The push has injective differential away from the centre. -/
lemma injective_fderiv_push (s : ℝ) {p : ℝ × ℝ} (hp : p ≠ (2, 0)) :
    Injective (fderiv ℝ (L.push P s) p) := by
  by_cases h : p ∈ L.region
  · have he : L.push P s =ᶠ[𝓝 p] L.chart ∘ (P.toFun s ∘ L.coord) := by
      filter_upwards [L.isOpen_region.mem_nhds h] with q hq
      exact L.push_of_mem P hq s
    have hc := L.coord_ne_zero h hp
    have hP : DifferentiableAt ℝ (P.toFun s) (L.coord p) :=
      ((P.contDiffAt_toFun (p := (s, L.coord p)) hc).comp (L.coord p)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hcd := (L.contDiffAt_coord h).differentiableAt (by simp)
    rw [he.fderiv_eq, fderiv_comp p (L.contDiff_chart.differentiable (by simp) _) (hP.comp p hcd),
      fderiv_comp p hP hcd]
    simp only [ContinuousLinearMap.coe_comp]
    exact (L.injective_fderiv_chart _).comp
      ((P.injective_fderiv_toFun s hc).comp (L.injective_fderiv_coord h))
  · have hm : p ∉ L.chart '' {w | radiusSq w ≤ 2 * P.cutoff} := by
      rintro ⟨w, -, rfl⟩
      exact h (L.chart_mem w)
    have he : L.push P s =ᶠ[𝓝 p] id := (L.push_eventually_eq_self P hm).mono fun q hq => hq s
    rw [he.fderiv_eq, fderiv_id]
    exact fun a b hab => hab

end LobeChart

end Canon.Skein.DiscPlumbing

end
