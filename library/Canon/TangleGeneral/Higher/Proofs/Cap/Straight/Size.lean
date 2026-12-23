import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Lift

/-!
# Sizes of the paraboloids over small bowls

A size for the paraboloid over the centre plane of a framed small bowl is a number so large that
the part of the paraboloid below the top of the box lies over coordinates of feet and misses the
intervals, also while these are moved to standard ones.  Sizes form an open set, and every larger
number is a size too.

## Main definitions

* `TangleGeneral.Higher.sqLength`, `TangleGeneral.Higher.clearance`: squares and sides.
* `TangleGeneral.Higher.IsBowlSize σ c e s a`: the sizes.

## Main results

* `TangleGeneral.Higher.IsFramedBowl.isOpen_isBowlSize`, `exists_isBowlSize`: sizes exist openly.
* `TangleGeneral.Higher.isBowlSize_spatial`: naturality in the simplex.
-/

open Set Filter Function HigherBord Module Metric
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {n d l m : ℕ} {K : Fin (d + 1) → ℕ} {σ : PBordSimplex 0 n (d + 1) K l}
  {c : ExtSimplex l → Fin (d + 1) → ℝ} {e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)}

/-- The sum of the squares of the coordinates. -/
def sqLength {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  ∑ i, w i ^ 2

/-- It is not negative. -/
theorem sqLength_nonneg {N : ℕ} (w : Fin N → ℝ) : 0 ≤ sqLength w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A coordinate is bounded by it. -/
theorem sq_le_sqLength {N : ℕ} (w : Fin N → ℝ) (i : Fin N) : w i ^ 2 ≤ sqLength w :=
  Finset.single_le_sum (f := fun i ↦ w i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- The length is bounded by its root. -/
theorem norm_le_sqrt_sqLength {N : ℕ} (w : Fin N → ℝ) : ‖w‖ ≤ √(sqLength w) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦
    (Real.norm_eq_abs _).trans_le (Real.abs_le_sqrt (sq_le_sqLength w i))

/-- It is smooth. -/
theorem contDiff_sqLength {N : ℕ} : ContDiff ℝ ∞ (sqLength : (Fin N → ℝ) → ℝ) :=
  ContDiff.sum fun i _ ↦ (contDiff_apply ℝ ℝ i).pow 2

/-- How far a number is outside an interval: positive exactly off it. -/
def clearance {K : ℕ} (I : IntSimplex K l) (j : Fin (K + 1)) (s : ExtSimplex l) (x : ℝ) : ℝ :=
  max (I.a j s - x) (x - I.b j s)

/-- **The sizes of the paraboloid** over the plane at a centre: below the top it lies over
coordinates of feet and misses the intervals, also the standard ones. -/
structure IsBowlSize (σ : PBordSimplex 0 n (d + 1) K l) (c : ExtSimplex l → Fin (d + 1) → ℝ)
    (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) (s : ExtSimplex l) (a : ℝ) :
    Prop where
  /-- A size is positive. -/
  pos : 0 < a
  /-- Below the top the paraboloid lies over coordinates of feet. -/
  mem_footRegion : ∀ v, a * sqLength (e s v) ≤
    (σ.I (Fin.last d)).b (Fin.last (K (Fin.last d))) s - c s (Fin.last d) →
      (v, s.1) ∈ footRegion σ c e
  /-- Below the top, also the standard one, it misses the intervals. -/
  clear : ∀ i j, max ((σ.I (Fin.last d)).b (Fin.last (K (Fin.last d))) s - c s (Fin.last d)) 3 <
    a * min 1 (clearance (σ.I i) j s (c s i)) ^ 2

namespace IsBowlSize

variable {s : ExtSimplex l} {a b : ℝ}

/-- **Larger numbers are sizes too.** -/
theorem mono (h : IsBowlSize σ c e s a) (hab : a ≤ b) : IsBowlSize σ c e s b where
  pos := h.pos.trans_le hab
  mem_footRegion v hv :=
    h.mem_footRegion v ((mul_le_mul_of_nonneg_right hab (sqLength_nonneg _)).trans hv)
  clear i j := (h.clear i j).trans_le (mul_le_mul_of_nonneg_right hab (sq_nonneg _))

/-- The sizes at a parameter form a convex set. -/
theorem convex : Convex ℝ {a | IsBowlSize σ c e s a} := by
  refine convex_iff_ordConnected.2 ⟨fun x hx y _ z hz ↦ ?_⟩
  exact IsBowlSize.mono hx hz.1

end IsBowlSize

namespace IsFramedBowl

variable (h : IsFramedBowl σ c e)
include h

/-- **The frames are horizontal.** -/
theorem frame_last (s : ExtSimplex l) (v : Fin n → ℝ) : e s v (Fin.last d) = 0 := by
  have hv : e s v = centreProj σ c s (e s v) := by
    conv_lhs => rw [← h.leftInverse_frame s v, h.frame_leftInverse]
  rw [hv]
  exact centreProj_apply_last (fun w hw ↦ h.toIsBowlFamily.centre_horizontal s hw) _

/-- The top of the box is over the centre. -/
theorem top_pos (s : ExtSimplex l) :
    0 < (σ.I (Fin.last d)).b (Fin.last (K (Fin.last d))) s - c s (Fin.last d) :=
  sub_pos.2 (h.mem_box s (Fin.last d)).2

/-- The centres are off the intervals. -/
theorem clearance_pos (i : Fin (d + 1)) (j : Fin (K i + 1)) (s : ExtSimplex l) :
    0 < clearance (σ.I i) j s (c s i) := by
  refine lt_max_iff.2 ?_
  by_contra hc
  push Not at hc
  exact h.notMem_interval (h.mem s) i (Or.inr le_rfl) j
    ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- The frames are continuous. -/
theorem continuous_frame : Continuous e :=
  ExtSimplex.IsSmooth.continuous h.smooth_frame

/-- The coordinates of a vector are bounded by its length. -/
theorem norm_le_mul_sqrt (s : ExtSimplex l) (v : Fin n → ℝ) :
    ‖v‖ ≤ ‖leftInverse (e s)‖ * √(sqLength (e s v)) := calc
  ‖v‖ = ‖leftInverse (e s) (e s v)‖ := by rw [h.leftInverse_frame]
  _ ≤ ‖leftInverse (e s)‖ * ‖e s v‖ := (leftInverse (e s)).le_opNorm _
  _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_sqrt_sqLength _) (norm_nonneg _)

/-- **Sizes form an open set.** -/
theorem isOpen_isBowlSize :
    IsOpen {q : ExtSimplex l × ℝ | IsBowlSize σ c e q.1 q.2} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨s₀, a₀⟩ hq
  replace hq : IsBowlSize σ c e s₀ a₀ := hq
  let Δ : ExtSimplex l → ℝ := fun s ↦
    (σ.I (Fin.last d)).b (Fin.last (K (Fin.last d))) s - c s (Fin.last d)
  have hc : ∀ i, Continuous fun s ↦ c s i := fun i ↦ ExtSimplex.IsSmooth.continuous (h.smooth i)
  have hΔ : Continuous Δ :=
    (ExtSimplex.IsSmooth.continuous ((σ.I (Fin.last d)).smooth_b _)).sub (hc _)
  let R : ExtSimplex l × ℝ → ℝ := fun q ↦ ‖leftInverse (e q.1)‖ * √(Δ q.1 / q.2)
  have hR : ContinuousAt R (s₀, a₀) :=
    ((ContinuousAt.comp (g := leftInverse) (f := fun q : ExtSimplex l × ℝ ↦ e q.1)
      (continuousAt_leftInverse (h.injective_frame s₀))
      (h.continuous_frame.comp continuous_fst).continuousAt).norm).mul
      (((hΔ.comp continuous_fst).continuousAt.div continuousAt_snd hq.pos.ne').sqrt)
  have hpos : ∀ᶠ q : ExtSimplex l × ℝ in 𝓝 (s₀, a₀), 0 < q.2 :=
    continuousAt_snd.eventually (eventually_gt_nhds hq.pos)
  have hclear : ∀ᶠ q : ExtSimplex l × ℝ in 𝓝 (s₀, a₀), ∀ i j,
      max (Δ q.1) 3 < q.2 * min 1 (clearance (σ.I i) j q.1 (c q.1 i)) ^ 2 := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    have hl : Continuous fun q : ExtSimplex l × ℝ ↦ max (Δ q.1) 3 :=
      (hΔ.comp continuous_fst).max continuous_const
    have hr : Continuous fun q : ExtSimplex l × ℝ ↦
        q.2 * min 1 (clearance (σ.I i) j q.1 (c q.1 i)) ^ 2 :=
      continuous_snd.mul ((continuous_const.min
        ((((ExtSimplex.IsSmooth.continuous ((σ.I i).smooth_a j)).sub (hc i)).max
          ((hc i).sub (ExtSimplex.IsSmooth.continuous ((σ.I i).smooth_b j)))).comp
            continuous_fst)).pow 2)
    exact (isOpen_lt hl hr).mem_nhds (hq.clear i j)
  let B : Set (Fin n → ℝ) := closedBall 0 (R (s₀, a₀) + 1)
  have hreg : ∀ᶠ q : ExtSimplex l × ℝ in 𝓝 (s₀, a₀), ∀ v ∈ B,
      q.2 * sqLength (e q.1 v) ≤ Δ q.1 → (v, q.1.1) ∈ footRegion σ c e := by
    refine IsCompact.eventually_forall_of_forall_eventually (isCompact_closedBall _ _) fun v _ ↦ ?_
    by_cases hv : a₀ * sqLength (e s₀ v) ≤ Δ s₀
    · have hcont : Continuous fun z : (ExtSimplex l × ℝ) × (Fin n → ℝ) ↦ (z.2, z.1.1.1) := by
        fun_prop
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (h.isOpen_footRegion.mem_nhds (hq.mem_footRegion v hv))] with z hz _
      exact hz
    · have hl : Continuous fun z : (ExtSimplex l × ℝ) × (Fin n → ℝ) ↦
          z.1.2 * sqLength (e z.1.1 z.2) :=
        (continuous_snd.comp continuous_fst).mul (contDiff_sqLength.continuous.comp
          ((h.continuous_frame.comp (continuous_fst.comp continuous_fst)).clm_apply
            continuous_snd))
      filter_upwards [(isOpen_lt ((hΔ.comp continuous_fst).comp continuous_fst) hl).mem_nhds
        (lt_of_not_ge hv)] with z hz hle
      exact absurd hle (not_le.2 hz)
  filter_upwards [hpos, hclear, hreg, hR.eventually (eventually_lt_nhds (lt_add_one _))]
    with q hq0 hqc hqr hqR
  refine ⟨hq0, fun v hv ↦ hqr v ?_ hv, hqc⟩
  rw [mem_closedBall, dist_zero_right]
  refine (h.norm_le_mul_sqrt q.1 v).trans (le_trans ?_ hqR.le)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  rw [le_div_iff₀ hq0, mul_comm]
  exact hv

/-- **Every parameter has a size.** -/
theorem exists_isBowlSize (s : ExtSimplex l) : ∃ a, IsBowlSize σ c e s a := by
  have hc : Continuous fun v : Fin n → ℝ ↦ (v, s.1) := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hc.continuousAt.preimage_mem_nhds (h.isOpen_footRegion.mem_nhds (h.zero_mem_footRegion s.1)))
  let Δ := (σ.I (Fin.last d)).b (Fin.last (K (Fin.last d))) s - c s (Fin.last d)
  have hΔ : 0 < Δ := h.top_pos s
  have h₁ : ∀ᶠ a : ℝ in atTop, ‖leftInverse (e s)‖ * √(Δ / a) < ε := by
    have ht : Tendsto (fun a : ℝ ↦ ‖leftInverse (e s)‖ * √(Δ / a)) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp
        ((tendsto_const_nhds (x := Δ)).div_atTop (tendsto_id (α := ℝ)))).const_mul
          ‖leftInverse (e s)‖
      simpa using this
    exact ht.eventually (eventually_lt_nhds hε)
  have h₂ : ∀ᶠ a : ℝ in atTop, ∀ i j,
      max Δ 3 < a * min 1 (clearance (σ.I i) j s (c s i)) ^ 2 :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      (tendsto_id.atTop_mul_const (pow_pos (lt_min one_pos (h.clearance_pos i j s)) 2)).eventually
        (eventually_gt_atTop _)
  obtain ⟨a, ha₁, ha₂, ha₀⟩ := (h₁.and (h₂.and (eventually_gt_atTop 0))).exists
  refine ⟨a, ha₀, fun v hv ↦ hball ?_, ha₂⟩
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt ((h.norm_le_mul_sqrt s v).trans ?_) ha₁
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  rw [le_div_iff₀ ha₀, mul_comm]
  exact hv

end IsFramedBowl

/-! ### Maps of vertices -/

/-- The coordinates of feet of a pullback. -/
theorem mem_footRegion_spatial (f : Fin (m + 1) → Fin (l + 1)) (v : Fin n → ℝ)
    (s : ExtSimplex m) :
    (v, s.1) ∈ footRegion (σ.spatial f) (fun t ↦ c (ExtSimplex.map f t))
        (fun t ↦ e (ExtSimplex.map f t)) ↔
      (v, (ExtSimplex.map f s).1) ∈ footRegion σ c e := by
  simp only [footRegion, mem_ofPred_eq, toSimplex_val]
  constructor
  · rintro ⟨x, hx, rfl, hf⟩
    exact ⟨Total.map f x, hx, rfl, hf⟩
  · rintro ⟨x, hx, hxs, hf⟩
    have he : Total.map f (x.1, x.2.1, s) = x := Prod.ext rfl (Prod.ext rfl hxs.symm)
    exact ⟨(x.1, x.2.1, s), he.symm ▸ hx, rfl, by rw [← hf, planeFoot, planeFoot, hxs]⟩

/-- **The sizes of a pullback.** -/
theorem isBowlSize_spatial (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) (a : ℝ) :
    IsBowlSize (σ.spatial f) (fun t ↦ c (ExtSimplex.map f t)) (fun t ↦ e (ExtSimplex.map f t))
        s a ↔
      IsBowlSize σ c e (ExtSimplex.map f s) a :=
  ⟨fun h ↦ ⟨h.pos, fun v hv ↦ (mem_footRegion_spatial f v s).1 (h.mem_footRegion v hv), h.clear⟩,
    fun h ↦ ⟨h.pos, fun v hv ↦ (mem_footRegion_spatial f v s).2 (h.mem_footRegion v hv), h.clear⟩⟩

end TangleGeneral.Higher
