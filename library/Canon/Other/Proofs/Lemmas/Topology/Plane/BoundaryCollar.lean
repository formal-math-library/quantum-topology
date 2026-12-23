import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Collars of boundary arcs of plane domains

A collar of an open boundary arc of a plane domain is a continuous injection of the half strip
`ℝ × [0, 1)` which is smooth with positive Jacobian on the open strip only. Thin enough bands of a
collar shrink to the ends of the arc and stay away from everything off the arc.

## Main definitions

* `Canon.BoundaryCollar U`: a collar of an open boundary arc of `U` with ends that have limits.

## Main results

* `Canon.exists_contDiff_pos_of_local`: a smooth positive function below a locally positive bound.
* `Canon.BoundaryCollar.exists_thin`: bands that shrink to the two ends.
* `Canon.BoundaryCollar.IsThin.isCompact_band`: such a band with the two ends is compact.
-/

noncomputable section

open Complex Set Filter Metric
open scoped Topology ContDiff ComplexConjugate

namespace Canon

/-- A downward closed property that holds locally up to a positive bound holds for the values of
some smooth positive function. -/
lemma exists_contDiff_pos_of_local {P : ℝ → ℝ → Prop}
    (hmono : ∀ s e e', 0 < e' → e' ≤ e → P s e → P s e')
    (hloc : ∀ s, ∃ e > 0, ∀ᶠ x in 𝓝 s, P x e) :
    ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ ∀ s, 0 < l s ∧ P s (l s) := by
  have hconv : ∀ s, Convex ℝ {e | 0 < e ∧ P s e} := fun s =>
    OrdConnected.convex ⟨fun a ha b hb x hx => ⟨ha.1.trans_le hx.1,
      hmono s b x (ha.1.trans_le hx.1) hx.2 hb.2⟩⟩
  obtain ⟨l, hl⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (I := modelWithCornersSelf ℝ ℝ) (n := (⊤ : ℕ∞)) hconv fun s => by
      obtain ⟨e, he, h⟩ := hloc s
      exact ⟨e, h.mono fun x hx => ⟨he, hx⟩⟩
  exact ⟨l, contMDiff_iff_contDiff.1 l.contMDiff, hl⟩

/-- The half strip `ℝ × [0, 1)`. -/
def halfStrip : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 < 1}

/-- The open strip `ℝ × (0, 1)`. -/
def openStrip : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < 1}

/-- The open strip is open. -/
lemma isOpen_openStrip : IsOpen openStrip :=
  (isOpen_Ioi.preimage continuous_snd).inter (isOpen_Iio.preimage continuous_snd)

/-- The open strip lies in the half strip. -/
lemma openStrip_subset_halfStrip : openStrip ⊆ halfStrip := fun _ h => ⟨h.1.le, h.2⟩

/-- The base line lies in the half strip. -/
lemma mk_zero_mem_halfStrip (s : ℝ) : (s, (0 : ℝ)) ∈ halfStrip := ⟨le_rfl, zero_lt_one⟩

/-- The oriented area spanned by two plane vectors. -/
def planeWedge (v w : ℂ) : ℝ := (conj v * w).im

/-- A collar of an open boundary arc of a plane domain `U`: a continuous injection of the half strip
into the closure, taking the open strip into `U` smoothly with positive Jacobian and its base line
to the arc, which has limit points at both ends off itself. Smoothness up to the arc is not
assumed. -/
structure BoundaryCollar (U : Set ℂ) where
  /-- The underlying map. -/
  toFun : ℝ × ℝ → ℂ
  /-- The end of the arc at `-∞`. -/
  left : ℂ
  /-- The end of the arc at `+∞`. -/
  right : ℂ
  continuousOn : ContinuousOn toFun halfStrip
  injOn : InjOn toFun halfStrip
  mapsTo : MapsTo toFun openStrip U
  base_mem_frontier : ∀ s, toFun (s, 0) ∈ frontier U
  contDiffOn : ContDiffOn ℝ ∞ toFun openStrip
  det_pos : ∀ p ∈ openStrip,
    0 < planeWedge (fderiv ℝ toFun p (1, 0)) (fderiv ℝ toFun p (0, 1))
  tendsto_left : Tendsto (fun s => toFun (s, 0)) atBot (𝓝 left)
  tendsto_right : Tendsto (fun s => toFun (s, 0)) atTop (𝓝 right)
  left_notMem : ∀ s, toFun (s, 0) ≠ left
  right_notMem : ∀ s, toFun (s, 0) ≠ right
  left_mem_frontier : left ∈ frontier U
  right_mem_frontier : right ∈ frontier U

namespace BoundaryCollar

variable {U : Set ℂ} (c : BoundaryCollar U)

/-- A collar is used as its underlying map. -/
instance : CoeFun (BoundaryCollar U) fun _ => ℝ × ℝ → ℂ := ⟨toFun⟩

/-- The open arc. -/
def arc : Set ℂ := range fun s => c (s, 0)

/-- The open arc with its two ends. -/
def closedArc : Set ℂ := c.arc ∪ {c.left, c.right}

/-- A collar lands in the closed domain. -/
lemma mapsTo_closure : MapsTo c halfStrip (closure U) := by
  rintro ⟨s, t⟩ ⟨h₀, h₁⟩
  rcases h₀.eq_or_lt with rfl | h₀'
  · exact frontier_subset_closure (c.base_mem_frontier s)
  · exact subset_closure (c.mapsTo ⟨h₀', h₁⟩)

/-- Near a point of the base line the collar is uniformly continuous across the line. -/
lemma exists_eventually_dist_lt (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > 0, e < 1 ∧ ∀ᶠ x in 𝓝 s, ∀ t ∈ Icc 0 e, dist (c (x, t)) (c (x, 0)) < ε := by
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousOn_iff.1 c.continuousOn _ (mk_zero_mem_halfStrip s)
    (ε / 2) (half_pos hε)
  refine ⟨min (δ / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt one_half_lt_one, ?_⟩
  filter_upwards [ball_mem_nhds s hδ] with x hx t ht
  have h₁ : t < 1 := ht.2.trans_lt ((min_le_right _ _).trans_lt one_half_lt_one)
  have h₂ : t < δ := ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hx' : dist x s < δ := hx
  have a := hδc (x, t) ⟨ht.1, h₁⟩ (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hx', by simpa [abs_of_nonneg ht.1] using h₂⟩)
  have b := hδc (x, 0) (mk_zero_mem_halfStrip x) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hx', by simpa using hδ⟩)
  calc dist (c (x, t)) (c (x, 0))
      ≤ dist (c (x, t)) (c (s, 0)) + dist (c (x, 0)) (c (s, 0)) := dist_triangle_right _ _ _
    _ < ε := by linarith

/-- A width function is thin for the collar when the band under it lies in the half strip and
shrinks to the arc towards both ends. -/
def IsThin (w : ℝ → ℝ) : Prop :=
  ∀ s, 0 < w s ∧ w s < 1 ∧ ∀ t ∈ Icc 0 (w s), dist (c (s, t)) (c (s, 0)) < 1 / (1 + |s|)

/-- A width below a thin width is thin. -/
lemma IsThin.mono {c : BoundaryCollar U} {w w' : ℝ → ℝ} (h : c.IsThin w) (h₀ : ∀ s, 0 < w' s)
    (hle : ∀ s, w' s ≤ w s) : c.IsThin w' := fun s =>
  ⟨h₀ s, (hle s).trans_lt (h s).2.1, fun t ht => (h s).2.2 t ⟨ht.1, ht.2.trans (hle s)⟩⟩

/-- There are smooth thin widths under any locally positive downward closed condition. -/
lemma exists_thin {P : ℝ → ℝ → Prop} (hmono : ∀ s e e', 0 < e' → e' ≤ e → P s e → P s e')
    (hloc : ∀ s, ∃ e > 0, ∀ᶠ x in 𝓝 s, P x e) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ c.IsThin w ∧ ∀ s, P s (w s) := by
  obtain ⟨w, hw, h⟩ := exists_contDiff_pos_of_local
    (P := fun s e => P s e ∧ e < 1 ∧ ∀ t ∈ Icc 0 e, dist (c (s, t)) (c (s, 0)) < 1 / (1 + |s|))
    (fun s e e' h₀ hle h => ⟨hmono s e e' h₀ hle h.1, hle.trans_lt h.2.1,
      fun t ht => h.2.2 t ⟨ht.1, ht.2.trans hle⟩⟩) fun s => by
    obtain ⟨e₁, he₁, h₁⟩ := hloc s
    obtain ⟨e₂, he₂, he₂', h₂⟩ := c.exists_eventually_dist_lt s
      (ε := 1 / (2 + |s|)) (by positivity)
    refine ⟨min e₁ e₂, lt_min he₁ he₂, ?_⟩
    filter_upwards [h₁, h₂, ball_mem_nhds s zero_lt_one] with x hx₁ hx₂ hxs
    refine ⟨hmono x e₁ _ (lt_min he₁ he₂) (min_le_left _ _) hx₁,
      (min_le_right _ _).trans_lt he₂', fun t ht => ?_⟩
    refine (hx₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).trans_le ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : |x - s| < 1 := hxs
    linarith [abs_sub_abs_le_abs_sub x s]
  exact ⟨w, hw, fun s => ⟨(h s).1, (h s).2.2⟩, fun s => (h s).2.1⟩

/-- The band of points of the half strip under a width. -/
def bandDomain (w : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ w p.1}

/-- The band under a width, with the two ends of the arc. -/
def band (w : ℝ → ℝ) : Set ℂ := c '' bandDomain w ∪ {c.left, c.right}

variable {c} {w : ℝ → ℝ}

/-- A thin band lies in the half strip. -/
lemma IsThin.bandDomain_subset (h : c.IsThin w) : bandDomain w ⊆ halfStrip :=
  fun p hp => ⟨hp.1, hp.2.trans_lt (h p.1).2.1⟩

/-- Far out, a thin band lies in any given neighbourhood of the two ends. -/
lemma IsThin.exists_forall_mem (h : c.IsThin w) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, ∀ p ∈ bandDomain w, N < |p.1| →
      dist (c p) c.left < ε ∨ dist (c p) c.right < ε := by
  obtain ⟨A, hA⟩ :=
    eventually_atBot.1 (Metric.tendsto_nhds.1 c.tendsto_left (ε / 2) (half_pos hε))
  obtain ⟨B, hB⟩ :=
    eventually_atTop.1 (Metric.tendsto_nhds.1 c.tendsto_right (ε / 2) (half_pos hε))
  refine ⟨max (max (-A) B) (2 / ε), fun ⟨s, t⟩ hp hs => ?_⟩
  obtain ⟨⟨hA', hB'⟩, hε'⟩ := by simpa only [max_lt_iff] using hs
  have hd : dist (c (s, t)) (c (s, 0)) < ε / 2 := by
    refine ((h s).2.2 t hp).trans_le ?_
    rw [div_lt_iff₀ hε] at hε'
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rcases le_or_gt 0 s with hs₀ | hs₀
  · rw [abs_of_nonneg hs₀] at hB'
    exact .inr <| (dist_triangle _ _ _).trans_lt (by linarith [hB s hB'.le])
  · rw [abs_of_neg hs₀] at hA'
    exact .inl <| (dist_triangle _ _ _).trans_lt (by linarith [hA s (by linarith)])

/-- The part of a band over a bounded interval is compact. -/
lemma IsThin.isCompact_bandDomain_inter (h : c.IsThin w) (hw : Continuous w) (N : ℝ) :
    IsCompact (bandDomain w ∩ {p | |p.1| ≤ N}) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc)
    (IsClosed.inter ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (hw.comp continuous_fst)))
      (isClosed_le (continuous_abs.comp continuous_fst) continuous_const))
    (s := Icc (-N) N ×ˢ Icc (0 : ℝ) 1) ?_
  rintro ⟨s, t⟩ ⟨⟨h₀, h₁⟩, hs⟩
  exact ⟨abs_le.1 hs, h₀, h₁.trans (h s).2.1.le⟩

/-- A thin band with the two ends is compact. -/
lemma IsThin.isCompact_band (h : c.IsThin w) (hw : Continuous w) : IsCompact (c.band w) := by
  have hK : ∀ N, IsCompact (c '' (bandDomain w ∩ {p | |p.1| ≤ N})) := fun N =>
    (h.isCompact_bandDomain_inter hw N).image_of_continuousOn
      (c.continuousOn.mono (inter_subset_left.trans h.bandDomain_subset))
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine isClosed_of_closure_subset fun x hx => by_contra fun hxb => ?_
    have hl : 0 < dist x c.left :=
      dist_pos.2 fun e => hxb (.inr (e ▸ mem_insert x {c.right}))
    have hr : 0 < dist x c.right :=
      dist_pos.2 fun e => hxb (.inr (e ▸ mem_insert_of_mem c.left rfl))
    obtain ⟨N, hN⟩ := h.exists_forall_mem (half_pos (lt_min hl hr))
    have hxK : x ∉ c '' (bandDomain w ∩ {p | |p.1| ≤ N}) := fun hxK =>
      hxb (.inl (image_mono inter_subset_left hxK))
    obtain ⟨y, ⟨hyK, hyx⟩, hy⟩ := mem_closure_iff_nhds.1 hx _ (inter_mem
      ((hK N).isClosed.isOpen_compl.mem_nhds hxK)
      (ball_mem_nhds x (half_pos (lt_min hl hr))))
    rw [mem_ball, dist_comm] at hyx
    rcases hy with ⟨p, hp, rfl⟩ | rfl | rfl
    · rcases le_or_gt |p.1| N with hpN | hpN
      · exact hyK ⟨p, ⟨hp, hpN⟩, rfl⟩
      · rcases hN p hp hpN with h' | h'
        · linarith [dist_triangle x (c p) c.left, min_le_left (dist x c.left) (dist x c.right)]
        · linarith [dist_triangle x (c p) c.right, min_le_right (dist x c.left) (dist x c.right)]
    · linarith [min_le_left (dist x c.left) (dist x c.right)]
    · linarith [min_le_right (dist x c.left) (dist x c.right)]
  · obtain ⟨N, hN⟩ := h.exists_forall_mem one_pos
    refine ((hK N).isBounded.union ((isBounded_closedBall (x := c.left) (r := 1)).union
      (isBounded_closedBall (x := c.right) (r := 1)))).subset ?_
    rintro _ (⟨p, hp, rfl⟩ | rfl | rfl)
    · rcases le_or_gt |p.1| N with hpN | hpN
      · exact .inl ⟨p, ⟨hp, hpN⟩, rfl⟩
      · exact .inr ((hN p hp hpN).imp (fun h' => h'.le) fun h' => h'.le)
    · exact .inr (.inl (mem_closedBall_self zero_le_one))
    · exact .inr (.inr (mem_closedBall_self zero_le_one))

/-- A point of the frontier in the band lies on the closed arc. -/
lemma band_inter_frontier (hU : IsOpen U) (h : c.IsThin w) :
    c.band w ∩ frontier U ⊆ c.closedArc := by
  rintro _ ⟨⟨⟨s, t⟩, hp, rfl⟩ | hx, hf⟩
  · rcases (h.bandDomain_subset hp).1.eq_or_lt with e | e
    · exact .inl ⟨s, by simp only at e; rw [← e]⟩
    · rw [hU.frontier_eq] at hf
      exact absurd (c.mapsTo ⟨e, (h.bandDomain_subset hp).2⟩) hf.2
  · exact .inr hx

end BoundaryCollar

end Canon

end
