import Canon.Other.Proofs.Lemmas.Skein.BandModel.NetworkGraph
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Transversal bars and paths in simply connected pieces

Through a point of a plane chart there is a short segment transversal to finitely many given
curves. Paths inside a simply connected piece of the surface with the same ends are homotopic.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

/-- Some direction is transversal to each of finitely many non-zero vectors. -/
theorem exists_direction {ws : Set Plane} (hws : ws.Finite) (h : ∀ w ∈ ws, w ≠ 0) :
    ∃ d : Plane, area d crossVec ≠ 0 ∧ ∀ w ∈ ws, area d w ≠ 0 := by
  obtain ⟨m, hm⟩ := (hws.image fun w => w 1 / w 0).exists_notMem
  refine ⟨!₂[1, m], by simp [area, crossVec], fun w hw h0 => ?_⟩
  simp [area] at h0
  by_cases hw0 : w 0 = 0
  · refine h w hw ?_
    rw [hw0, mul_zero, sub_zero] at h0
    ext i; fin_cases i <;> assumption
  · exact hm ⟨w, hw, by field_simp; linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- The velocity of a segment in another plane chart, zero only for junk parameters. -/
def velocityIn (φ : OpenPartialHomeomorph Plane F) (T : Segment o) (t : ℝ) : Plane :=
  fderiv ℝ (φ.symm ∘ T.chart) (T.line t) T.dir

/-- A segment moves with non-zero velocity in every plane chart. -/
theorem velocityIn_ne {φ : OpenPartialHomeomorph Plane F} (hφ : IsPlaneChart o φ) (T : Segment o)
    {t : ℝ} (ht : T.line t ∈ T.chart.source) (ht' : T.point t ∈ φ.target) :
    velocityIn φ T t ≠ 0 := by
  intro h0
  have hdet := hφ.det_symm_comp_pos T.isPlaneChart.isPositivePatch T.chart.open_source ht ht'
  exact T.dir_ne (((LinearMap.equivOfDetNeZero _ hdet.ne').map_eq_zero_iff (x := T.dir)).1 h0)

/-- Two segments cross transversally at a meeting where their velocities, read in the chart of the
first, are independent. -/
theorem surjective_crossMap {S T : Segment o} {p : ℝ × ℝ} (hp : p ∈ S.meetings T)
    (h : area S.dir (velocityIn S.chart T p.2) ≠ 0) :
    Surjective (fderiv ℝ (S.crossMap T) p) := by
  set w := velocityIn S.chart T p.2
  have hg : HasFDerivAt (S.chart.symm ∘ T.chart) (fderiv ℝ (S.chart.symm ∘ T.chart) (T.line p.2))
      (T.line p.2) :=
    (((S.isPlaneChart.contDiffOn_symm_comp T.isPlaneChart.isPositivePatch).contDiffAt
      ((T.chart.isOpen_inter_preimage S.chart.open_target).mem_nhds (S.mem_crossDomain T hp))
        ).differentiableAt (by simp)).hasFDerivAt
  have hl : HasFDerivAt (fun q : ℝ × ℝ => T.line q.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight T.dir) p :=
    ((hasFDerivAt_snd (p := p)).smul_const T.dir).const_add T.start
  have hl' : HasFDerivAt (fun q : ℝ × ℝ => S.line q.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight S.dir) p :=
    ((hasFDerivAt_fst (p := p)).smul_const S.dir).const_add S.start
  have hF := (HasFDerivAt.comp (g := S.chart.symm ∘ T.chart) p hg hl).sub hl'
  rw [show S.crossMap T = ((S.chart.symm ∘ T.chart) ∘ fun q : ℝ × ℝ => T.line q.2) -
    (fun q : ℝ × ℝ => S.line q.1) from rfl, hF.fderiv]
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ContinuousLinearMap.toLinearMap _) (by simp)).1 ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, b⟩ hab
  have hab' : b • w - a • S.dir = 0 := by
    have : fderiv ℝ (S.chart.symm ∘ T.chart) (T.line p.2) (b • T.dir) - a • S.dir = 0 := hab
    rwa [map_smul] at this
  have hb : b = 0 := by
    have h2 : area S.dir (b • w - a • S.dir) = b * area S.dir w := by simp [area]; ring
    rw [hab'] at h2
    rw [show area S.dir 0 = 0 by simp [area]] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_right h
  subst hb
  rw [zero_smul, zero_sub, neg_eq_zero, smul_eq_zero] at hab'
  simp [hab'.resolve_right S.dir_ne]

/-- A segment of two given distinct points of a convex chart reaches a little beyond both. -/
theorem exists_segment_between {φ : OpenPartialHomeomorph Plane F} (hφ : IsPlaneChart o φ)
    {a b : Plane} (ha : a ∈ φ.source) (hb : b ∈ φ.source) (hab : a ≠ b) :
    ∃ S : Segment o, S.chart = φ ∧ S.lo < 0 ∧ 1 < S.hi ∧ S.point 0 = φ a ∧ S.point 1 = φ b := by
  have hc : IsOpen ((fun t : ℝ => a + t • (b - a)) ⁻¹' φ.source) :=
    φ.open_source.preimage (by fun_prop)
  obtain ⟨η₀, hη₀, h₀⟩ := Metric.isOpen_iff.1 hc 0 (by simpa using ha)
  obtain ⟨η₁, hη₁, h₁⟩ := Metric.isOpen_iff.1 hc 1 (by simpa using hb)
  refine ⟨⟨φ, hφ, a, b - a, sub_ne_zero.2 hab.symm, -(η₀ / 2), 1 + η₁ / 2, fun s hs => ?_⟩, rfl,
    by simpa using hη₀, by simpa using hη₁, by simp [Segment.point, Segment.line],
    by simp [Segment.point, Segment.line]⟩
  rcases le_total s 0 with h | h
  · exact h₀ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1])
  rcases le_total s 1 with h' | h'
  · exact hφ.convex_source.add_smul_sub_mem ha hb ⟨h, h'⟩
  · exact h₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2])

/-- A short segment through a point of a chart in a given direction. -/
theorem exists_segment_through {φ : OpenPartialHomeomorph Plane F} (hφ : IsPlaneChart o φ)
    {a d : Plane} (ha : a ∈ φ.source) (hd : d ≠ 0) :
    ∃ S : Segment o, S.chart = φ ∧ S.dir = d ∧ S.lo < 0 ∧ 0 < S.hi ∧ S.point 0 = φ a := by
  have hc : IsOpen ((fun t : ℝ => a + t • d) ⁻¹' φ.source) := φ.open_source.preimage (by fun_prop)
  obtain ⟨η, hη, h₀⟩ := Metric.isOpen_iff.1 hc 0 (by simpa using ha)
  refine ⟨⟨φ, hφ, a, d, hd, -(η / 2), η / 2, fun s hs => h₀ ?_⟩, rfl, rfl,
    by simpa using hη, by simpa using hη, by simp [Segment.point, Segment.line]⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- The path along a segment between two of its parameters. -/
theorem Segment.exists_path (S : Segment o) {s s' : ℝ} {x y : F}
    (hs : s ∈ Icc S.lo S.hi) (hs' : s' ∈ Icc S.lo S.hi) (hx : S.point s = x) (hy : S.point s' = y) :
    ∃ γ : Path x y, (∀ τ : unitInterval, γ τ = S.point (s + τ * (s' - s))) ∧
      range γ ⊆ S.chart.target := by
  have hc : Continuous fun r : Icc S.lo S.hi => S.point r :=
    continuousOn_iff_continuous_domRestrict.1 S.continuousOn_point
  refine ⟨((linePath (⟨s, hs⟩ : Icc S.lo S.hi) ⟨s', hs'⟩).map hc).cast hx.symm hy.symm,
    fun τ => rfl, ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact S.chart.map_source (S.line_mem _ ((linePath (⟨s, hs⟩ : Icc S.lo S.hi) ⟨s', hs'⟩ τ)).2)

/-- Paths with common ends inside a simply connected set are homotopic. -/
theorem homotopic_of_range_subset {X : Type*} [TopologicalSpace X] {W : Set X}
    (hW : IsSimplyConnected W) {a b : X} {p q : Path a b} (hp : range p ⊆ W) (hq : range q ⊆ W) :
    p.Homotopic q := by
  have := hW.simplyConnectedSpace
  let a' : W := ⟨a, hp ⟨0, p.source⟩⟩
  let b' : W := ⟨b, hp ⟨1, p.target⟩⟩
  let p' : Path a' b' :=
    ⟨⟨fun t => ⟨p t, hp (mem_range_self t)⟩, p.continuous.subtype_mk _⟩, Subtype.ext p.source,
      Subtype.ext p.target⟩
  let q' : Path a' b' :=
    ⟨⟨fun t => ⟨q t, hq (mem_range_self t)⟩, q.continuous.subtype_mk _⟩, Subtype.ext q.source,
      Subtype.ext q.target⟩
  exact (SimplyConnectedSpace.paths_homotopic p' q').map ⟨Subtype.val, continuous_subtype_val⟩

end Canon.Skein.BandModel
