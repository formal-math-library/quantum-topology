/-
Tests for stable and unstable sets of a vector field and for multi-trajectories.
-/
import Canon.Published3.Dynamics.StableSet
import Canon.Lemmas.Links3.Dynamics.Fields
import Canon.Published2.Dynamics.GradientLike
import Canon.Published2.Morse.StableManifold
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# Tests for stable and unstable sets and for multi-trajectories

* Reversal of time exchanges the stable and the unstable set.
* For a complete flow `φ` the stable set is `{x | lim φ t x = p}`, with the orbit in the region.
* Without a region the sets are those of `Published2.Morse`, and for a flow those of
  `Published2.Dynamics`.
* `W(p, q)` consists of the points on the trajectories from `p` to `q`.
* A zero lies in its own sets; a point that is not a zero has an empty stable set.
* A multi-trajectory uses every point at its ends once.
* Examples in `ℝ³`: the linear saddle of index one, and a field with a zero of index one, a zero of
  index two and one trajectory between them.
-/

namespace Published3.Dynamics

open Filter Set
open scoped Manifold Topology ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : ∀ x : M, TangentSpace I x} {U : Set M} {p q x : M}

/-- A trajectory run backwards is a trajectory of the opposite field. -/
theorem isMIntegralCurveOn_comp_neg {γ : ℝ → M} {s : Set ℝ} (h : IsMIntegralCurveOn γ v s) :
    IsMIntegralCurveOn (fun t => γ (-t)) (-v) (-s) := by
  have h1 := h.comp_mul (-1)
  have h2 : {t : ℝ | t * -1 ∈ s} = -s := by ext t; simp
  rw [h2] at h1
  simpa [Function.comp_def] using h1

/-- **Reversal of time**: the unstable set is the stable set of the opposite field. -/
theorem unstableSet_eq_stableSet_neg : unstableSet v U p = stableSet (-v) U p := by
  ext x
  constructor
  · rintro ⟨γ, h1, h2, h3, h4⟩
    refine ⟨fun t => γ (-t), ?_, by simpa using h2, fun t ht => h3 _ (by simpa using ht),
      h4.comp tendsto_neg_atTop_atBot⟩
    simpa using isMIntegralCurveOn_comp_neg h1
  · rintro ⟨γ, h1, h2, h3, h4⟩
    refine ⟨fun t => γ (-t), ?_, by simpa using h2, fun t ht => h3 _ (by simpa using ht),
      h4.comp tendsto_neg_atBot_atTop⟩
    simpa using isMIntegralCurveOn_comp_neg h1

/-- Two halves of a trajectory make up a trajectory. -/
theorem isMIntegralCurve_glue {γ₁ γ₂ : ℝ → M} (h1 : IsMIntegralCurveOn γ₁ v (Iic 0))
    (h2 : IsMIntegralCurveOn γ₂ v (Ici 0)) (h : γ₁ 0 = γ₂ 0) :
    IsMIntegralCurve (fun t => if t ≤ 0 then γ₁ t else γ₂ t) v := by
  set γ : ℝ → M := fun t => if t ≤ 0 then γ₁ t else γ₂ t
  have e1 : EqOn γ γ₁ (Iic 0) := fun t ht => if_pos ht
  have e2 : EqOn γ γ₂ (Ici 0) := fun t ht => by
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht
    · simpa [γ] using h
    · exact if_neg (not_le.2 ht)
  intro t
  have k1 : t ∈ Iic (0 : ℝ) → HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Iic 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) := fun ht => by
    have := (h1 t ht).congr_of_eventuallyEq (e1.eventuallyEq_of_mem self_mem_nhdsWithin) (e1 ht)
    rwa [← e1 ht] at this
  have k2 : t ∈ Ici (0 : ℝ) → HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Ici 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) := fun ht => by
    have := (h2 t ht).congr_of_eventuallyEq (e2.eventuallyEq_of_mem self_mem_nhdsWithin) (e2 ht)
    rwa [← e2 ht] at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (k1 ht.le).hasMFDerivAt (Iic_mem_nhds ht)
  · have := (k1 self_mem_Iic).union (k2 self_mem_Ici)
    rw [Iic_union_Ici] at this
    exact this.hasMFDerivAt univ_mem
  · exact (k2 ht.le).hasMFDerivAt (Ici_mem_nhds ht)

/-- **The flow**: if the trajectories of a `C¹` field make up a flow `φ`, the stable set of `p` in
`U` consists of the points that the flow keeps in `U` from the time `0` on and moves to `p` in the
end.  With `U = univ` this is the usual `{x | lim φ t x = p}`. -/
theorem stableSet_eq_of_flow [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M))) {φ : ℝ → M → M}
    (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x, IsMIntegralCurve (fun t => φ t x) v) :
    stableSet v U p = {x | (∀ t ≥ 0, φ t x ∈ U) ∧ Tendsto (fun t => φ t x) atTop (𝓝 p)} := by
  ext x
  constructor
  · rintro ⟨γ, h1, h2, h3, h4⟩
    have h5 := isMIntegralCurve_glue ((hφ x).isMIntegralCurveOn (Iic 0)) h1 (by rw [h0, h2])
    have h6 := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv (hφ x) h5 (by simp)
    have h7 : ∀ t ≥ 0, φ t x = γ t := fun t ht => by
      have := congrFun h6 t
      rcases (ge_iff_le.1 ht).eq_or_lt with rfl | ht
      · rw [h0, h2]
      · rwa [if_neg (not_le.2 ht)] at this
    exact ⟨fun t ht => h7 t ht ▸ h3 t ht, h4.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      (h7 t ht).symm)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun t => φ t x, (hφ x).isMIntegralCurveOn _, h0 x, h1, h2⟩

/-- Comparison. Without a region the sets are the stable and the unstable manifold of
`Published2.Morse`. -/
theorem stableSet_univ : stableSet v univ p = Published2.Morse.stableManifold v p ∧
    unstableSet v univ p = Published2.Morse.unstableManifold v p := by
  constructor <;> ext x <;>
    simp [stableSet, unstableSet, Published2.Morse.stableManifold,
      Published2.Morse.unstableManifold, and_left_comm]

/-- Comparison. Without a region and for the field of a flow, the stable set of a point is that of
the flow. -/
theorem stableSet_univ_eq_of_flow [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M))) {φ : Flow ℝ M}
    (hφ : ∀ x, IsMIntegralCurve (φ · x) v) :
    stableSet v univ p = Published2.Dynamics.stableSet φ {p} := by
  rw [stableSet_eq_of_flow hv φ.map_zero_apply hφ]
  simp [Published2.Dynamics.stableSet]

/-- The points of `W(p, q)` are those on the trajectories that run from `p` to `q` in `U`. -/
theorem mem_connectingSet_iff : x ∈ connectingSet v U p q ↔ ∃ γ : ℝ → M, IsMIntegralCurve γ v ∧
    γ 0 = x ∧ (∀ t, γ t ∈ U) ∧ Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q) := by
  constructor
  · rintro ⟨⟨γ₁, h1, h2, h3, h4⟩, γ₂, k1, k2, k3, k4⟩
    refine ⟨_, isMIntegralCurve_glue h1 k1 (h2.trans k2.symm), by simpa using h2, fun t => ?_,
      h4.congr' ((eventually_le_atBot 0).mono fun t ht => (if_pos ht).symm),
      k4.congr' ((eventually_gt_atTop 0).mono fun t ht => (if_neg (not_le.2 ht)).symm)⟩
    split_ifs with ht
    exacts [h3 t ht, k3 t (not_le.1 ht).le]
  · rintro ⟨γ, h1, h2, h3, h4, h5⟩
    exact ⟨⟨γ, h1.isMIntegralCurveOn _, h2, fun t _ => h3 t, h4⟩,
      ⟨γ, h1.isMIntegralCurveOn _, h2, fun t _ => h3 t, h5⟩⟩

/-- A zero in the region lies in its own stable and unstable set. -/
theorem mem_connectingSet_self (hp : v p = 0) (hU : p ∈ U) : p ∈ connectingSet v U p p :=
  mem_connectingSet_iff.2 ⟨fun _ => p, isMIntegralCurve_const hp, rfl, fun _ => hU,
    tendsto_const_nhds, tendsto_const_nhds⟩

/-- **Every zero is used once**: a multi-trajectory from different points `p i` to different points
`q j` meets `W(p i, q j)` for exactly one `j` if `i` is given, and for exactly one `i` if `j` is. -/
theorem existsUnique_of_isMultiTrajectory [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M))) {ι κ : Type*}
    {a : ι → M} {b : κ → M} (ha : a.Injective) (hb : b.Injective) {X : Set M}
    (h : IsMultiTrajectory v U a b X) :
    (∀ i, ∃! j, (X ∩ connectingSet v U (a i) (b j)).Nonempty) ∧
      ∀ j, ∃! i, (X ∩ connectingSet v U (a i) (b j)).Nonempty := by
  obtain ⟨σ, c, rfl, h⟩ := h
  have key : ∀ i j, ((⋃ i, range (c i)) ∩ connectingSet v U (a i) (b j)).Nonempty ↔ σ i = j := by
    intro i j
    constructor
    · rintro ⟨x, hx, hx'⟩
      obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨γ, h1, h2, -, h3, h4⟩ := mem_connectingSet_iff.1 hx'
      obtain ⟨k1, -, k2, k3⟩ := h k
      have h5 := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv h1 (k1.comp_add t)
        (by simp [h2])
      rw [h5] at h3 h4
      have h6 := ha (tendsto_nhds_unique h3
        (k2.comp (tendsto_atBot_add_const_right _ t tendsto_id)))
      have h7 := hb (tendsto_nhds_unique h4
        (k3.comp (tendsto_atTop_add_const_right _ t tendsto_id)))
      rw [h6, h7]
    · rintro rfl
      obtain ⟨k1, k2, k3, k4⟩ := h i
      exact ⟨c i 0, mem_iUnion.2 ⟨i, 0, rfl⟩, mem_connectingSet_iff.2 ⟨c i, k1, rfl, k2, k3, k4⟩⟩
  simp only [key]
  exact ⟨fun i => ⟨σ i, rfl, fun j hj => hj.symm⟩,
    fun j => ⟨σ.symm j, by simp, fun i hi => by simp [← hi]⟩⟩

/-- If a curve converges and its velocity converges too, the velocity tends to zero. -/
theorem eq_zero_of_tendsto_deriv {f f' : ℝ → E} {a w : E} {T : ℝ}
    (h : ∀ t ∈ Ici T, HasDerivWithinAt f (f' t) (Ici T) t) (hf : Tendsto f atTop (𝓝 a))
    (hf' : Tendsto f' atTop (𝓝 w)) : w = 0 := by
  by_contra hw
  have hε : 0 < ‖w‖ / 2 := half_pos (norm_pos_iff.2 hw)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf'.eventually (Metric.ball_mem_nhds w hε))
  set S := max N T
  have h1 : ∀ t ∈ Ici S, HasDerivWithinAt (fun t => f t - t • w) (f' t - (1 : ℝ) • w) (Ici S) t :=
    fun t ht => ((h t (mem_Ici.2 ((le_max_right _ _).trans (mem_Ici.1 ht)))).mono
      (Ici_subset_Ici.2 (le_max_right _ _))).sub ((hasDerivWithinAt_id t _).smul_const w)
  have h2 : ∀ t ∈ Ici S, ‖f (t + 1) - f t - w‖ ≤ ‖w‖ / 2 := fun t ht => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1 (C := ‖w‖ / 2)
      (fun t ht => by
        rw [one_smul, ← dist_eq_norm]
        exact (hN t ((le_max_left _ _).trans ht)).le) (convex_Ici S) ht
      (mem_Ici.2 ((mem_Ici.1 ht).trans (by linarith : t ≤ t + 1)))
    simpa [add_smul, sub_sub_sub_cancel_right, sub_add_eq_sub_sub, sub_right_comm] using this
  have h3 : Tendsto (fun t => ‖f (t + 1) - f t - w‖) atTop (𝓝 ‖a - a - w‖) :=
    (((hf.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub hf).sub_const w).norm
  have h4 := le_of_tendsto h3 (eventually_atTop.2 ⟨S, fun t ht => h2 t ht⟩)
  rw [sub_self, zero_sub, norm_neg] at h4
  linarith [norm_pos_iff.2 hw]

/-- **Trajectories tend to zeros only**: where the continuous field does not vanish, the stable set
is empty. -/
theorem stableSet_eq_empty [IsManifold I 1 M]
    (hv : ContinuousAt (fun x => (⟨x, v x⟩ : TangentBundle I M)) p) (hp : v p ≠ 0) :
    stableSet v U p = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => hp ?_
  obtain ⟨γ, h1, -, -, h4⟩ := hx
  set γ' : ℝ → M := fun t => if 0 ≤ t then γ t else p
  have e : EqOn γ' γ (Ici 0) := fun t ht => if_pos ht
  have h5 : IsMIntegralCurveOn γ' v (Ici 0) := fun t ht => by
    have := (h1 t ht).congr_of_eventuallyEq (e.eventuallyEq_of_mem self_mem_nhdsWithin) (e ht)
    rwa [← e ht] at this
  have h6 : γ' (-1) = p := if_neg (by norm_num)
  have h7 : Tendsto γ' atTop (𝓝 p) :=
    h4.congr' ((eventually_ge_atTop 0).mono fun t ht => (e ht).symm)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h7.eventually (extChartAt_source_mem_nhds (I := I) p))
  have h8 : ∀ t ∈ Ici (max T 0), HasDerivWithinAt (extChartAt I p ∘ γ')
      (tangentCoordChange I (γ' t) p (γ' t) (v (γ' t))) (Ici (max T 0)) t := fun t ht => by
    have := h5.hasDerivWithinAt (t₀ := -1) (t := t)
      (mem_Ici.2 ((le_max_right _ _).trans (mem_Ici.1 ht)))
      (by rw [h6]; exact hT t ((le_max_left _ _).trans ht))
    rw [h6] at this
    exact this.mono (Ici_subset_Ici.2 (le_max_right _ _))
  have h9 : ContinuousAt (fun x => tangentCoordChange I x p x (v x)) p :=
    ((FiberBundle.continuousAt_totalSpace (F := E) (E := (TangentSpace I : M → Type _)) _).1 hv).2
  have h10 := h9.tendsto.comp h7
  have h11 : tangentCoordChange I p p p (v p) = v p :=
    tangentCoordChange_self (mem_extChartAt_source p)
  rw [h11] at h10
  exact eq_zero_of_tendsto_deriv (E := E) h8
    ((continuousAt_extChartAt (I := I) p).tendsto.comp h7) h10

end General

section Examples

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A solution of `f' = f` that tends to zero vanishes. -/
theorem eq_zero_of_growth {f : ℝ → F} (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (f t) (Ici 0) t)
    (hf : Tendsto f atTop (𝓝 0)) : f 0 = 0 := by
  have h1 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => Real.exp (-t) • f t) 0 (Ici 0) t := by
    intro t ht
    have h2 : HasDerivWithinAt (fun t => Real.exp (-t)) (Real.exp (-t) * -1) (Ici 0) t :=
      (hasDerivAt_neg t).exp.hasDerivWithinAt
    have h3 := h2.smul (h t ht)
    simpa [Pi.smul_def'] using h3
  have h2 : ∀ t ≥ 0, Real.exp (-t) • f t = f 0 := fun t ht => by
    have := constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun s hs => ((h1 s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun s hs => (h1 s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
    simpa using this
  have h3 : Tendsto (fun t => Real.exp (-t) • f t) atTop (𝓝 ((0 : ℝ) • (0 : F))) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero).smul hf
  rw [smul_zero] at h3
  exact tendsto_nhds_unique (h3.congr' ((eventually_ge_atTop 0).mono fun t ht => h2 t ht))
    tendsto_const_nhds |>.symm

/-- A solution of `f' = 1 - f²` that tends to `1` starts above `-1`. -/
theorem neg_one_lt_of_tendsto {f : ℝ → ℝ}
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (1 - f t ^ 2) (Ici 0) t)
    (hf : Tendsto f atTop (𝓝 1)) : -1 < f 0 := by
  by_contra! h0
  obtain ⟨T, hT⟩ := ((hf.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
    (eventually_ge_atTop 0)).exists
  have hc : ContinuousOn f (Icc 0 T) := fun s hs =>
    (h s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc hT.2 hc ⟨h0, by linarith [hT.1]⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn
    (continuousOn_const (c := (1 : ℝ)).sub hc)).isBounded.exists_norm_le
  have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun t => 1 + f t)
    (f' := fun t => 1 - f t ^ 2) (K := K) (a := c) (b := T)
    (continuousOn_const.add (hc.mono (Icc_subset_Icc_left hc1.1)))
    (fun s hs => ((h s (hc1.1.trans hs.1)).mono (Ici_subset_Ici.2 (hc1.1.trans hs.1))).const_add 1)
    (by simp [hc2]) (fun s hs => by
      have := hK _ ⟨s, ⟨hc1.1.trans hs.1, hs.2.le⟩, rfl⟩
      rw [show 1 - f s ^ 2 = (1 - f s) * (1 + f s) by ring, norm_mul]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)) T ⟨hc1.2, le_rfl⟩
  linarith [hT.1]

/-- The stable set of the saddle is a line. -/
theorem stableSet_saddle :
    stableSet (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) saddle univ (0 : ℝ × ℝ × ℝ) = {x | x.2 = 0} := by
  ext x
  constructor
  · rintro ⟨γ, h1, rfl, -, h4⟩
    rw [isMIntegralCurveOn_iff_hasDerivWithinAt] at h1
    exact eq_zero_of_growth (f := fun t => (γ t).2) (fun t ht => (h1 t ht).snd)
      ((continuous_snd.tendsto _).comp h4)
  · intro hx
    refine ⟨fun t => (Real.exp (-t) * x.1, 0),
      isMIntegralCurveOn_iff_hasDerivWithinAt.2 fun t _ => ?_,
      Prod.ext (by simp) (by simpa using hx.symm), fun _ _ => mem_univ _, ?_⟩
    · have := ((hasDerivAt_neg t).exp.mul_const x.1).hasDerivWithinAt (s := Ici 0)
      simpa [saddle] using HasDerivWithinAt.prodMk this
        (hasDerivWithinAt_const t (Ici 0) (0 : ℝ × ℝ))
    · have := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const x.1).prodMk_nhds
        (tendsto_const_nhds (x := (0 : ℝ × ℝ)))
      simpa [← Prod.zero_eq_mk] using this

/-- The unstable set of the saddle is a plane. -/
theorem unstableSet_saddle :
    unstableSet (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) saddle univ (0 : ℝ × ℝ × ℝ) = {x | x.1 = 0} := by
  ext x
  constructor
  · rintro ⟨γ, h1, rfl, -, h4⟩
    rw [isMIntegralCurveOn_iff_hasDerivWithinAt] at h1
    have := eq_zero_of_growth (f := fun t => (γ (-t)).1) (fun t ht => ?_)
      ((continuous_fst.tendsto _).comp (h4.comp tendsto_neg_atTop_atBot))
    · simpa using this
    · simpa [saddle] using hasDerivWithinAt_comp_neg
        (hasDerivWithinAt_fst (h1 (-t) (by simpa using ht)))
  · intro hx
    refine ⟨fun t => (0, Real.exp t • x.2), isMIntegralCurveOn_iff_hasDerivWithinAt.2 fun t _ => ?_,
      Prod.ext (by simpa using hx.symm) (by simp), fun _ _ => mem_univ _, ?_⟩
    · have := ((Real.hasDerivAt_exp t).smul_const x.2).hasDerivWithinAt (s := Iic 0)
      simpa [saddle] using HasDerivWithinAt.prodMk (hasDerivWithinAt_const t (Iic 0) (0 : ℝ)) this
    · have := (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds
        (Real.tendsto_exp_atBot.smul_const x.2)
      simpa [← Prod.zero_eq_mk] using this

/-- **The trajectories from the first to the second zero** of the field `link` make up the open
segment between them. -/
theorem connectingSet_link :
    connectingSet (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) link univ ((-1, 0, 0) : ℝ × ℝ × ℝ) (1, 0, 0) =
      {x | x.1 ∈ Ioo (-1) 1 ∧ x.2 = 0} := by
  ext x
  constructor
  · rintro ⟨⟨γ, h1, h2, -, h3⟩, δ, k1, k2, -, k3⟩
    rw [isMIntegralCurveOn_iff_hasDerivWithinAt] at h1 k1
    have h4 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => γ (-t)) (-link (γ (-t))) (Ici 0) t :=
      fun t ht => hasDerivWithinAt_comp_neg (h1 (-t) (by simpa using ht))
    have h5 := h3.comp tendsto_neg_atTop_atBot
    refine ⟨⟨?_, ?_⟩, Prod.ext ?_ ?_⟩
    · have := neg_one_lt_of_tendsto (f := fun t => (δ t).1)
        (fun t ht => hasDerivWithinAt_fst (k1 t ht)) ((continuous_fst.tendsto _).comp k3)
      simpa [k2] using this
    · have := neg_one_lt_of_tendsto (f := fun t => -(γ (-t)).1)
        (fun t ht => by
          simpa [link, Pi.neg_def] using (hasDerivWithinAt_fst (h4 t ht)).neg)
        (by simpa [Function.comp_def] using ((continuous_fst.tendsto _).comp h5).neg)
      simp [h2] at this
      linarith
    · have := eq_zero_of_growth (f := fun t => (δ t).2.1)
        (fun t ht => by simpa [link] using hasDerivWithinAt_fst (hasDerivWithinAt_snd (k1 t ht)))
        (((continuous_fst.comp continuous_snd).tendsto _).comp k3)
      simpa [k2] using this
    · have := eq_zero_of_growth (f := fun t => (γ (-t)).2.2)
        (fun t ht => by simpa [link] using hasDerivWithinAt_snd (hasDerivWithinAt_snd (h4 t ht)))
        (((continuous_snd.comp continuous_snd).tendsto _).comp h5)
      simpa [h2] using this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : 0 < 1 + x.1 := by linarith
    have h5 : 0 < 1 - x.1 := by linarith
    have h6 := div_pos h4 h5
    have h7 : linkCurve ((1 + x.1) / (1 - x.1)) 0 = x := by
      rw [linkCurve_zero h6]
      refine Prod.ext ?_ h3.symm
      simp only
      field_simp
      ring
    exact mem_connectingSet_iff.2 ⟨_, isMIntegralCurve_linkCurve h6, h7, fun _ => mem_univ _,
      tendsto_linkCurve_atBot, tendsto_linkCurve_atTop h6⟩

/-- A trajectory of the field `link` from the first to the second zero runs through the whole open
segment between them. -/
theorem range_eq_of_trajectory_link {γ : ℝ → ℝ × ℝ × ℝ}
    (h1 : IsMIntegralCurve (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) γ link) (h2 : Tendsto γ atBot (𝓝 (-1, 0, 0)))
    (h3 : Tendsto γ atTop (𝓝 (1, 0, 0))) : range γ = {x | x.1 ∈ Ioo (-1) 1 ∧ x.2 = 0} := by
  have h4 : ∀ t, (γ t).1 ∈ Ioo (-1) 1 ∧ (γ t).2 = 0 := fun t => by
    have : γ t ∈ connectingSet (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) link univ
        ((-1, 0, 0) : ℝ × ℝ × ℝ) (1, 0, 0) :=
      mem_connectingSet_iff.2 ⟨_, h1.comp_add t, by simp, fun _ => mem_univ _,
        h2.comp (tendsto_atBot_add_const_right _ t tendsto_id),
        h3.comp (tendsto_atTop_add_const_right _ t tendsto_id)⟩
    rwa [connectingSet_link] at this
  refine Subset.antisymm (range_subset_iff.2 h4) fun x ⟨hx1, hx2⟩ => ?_
  obtain ⟨s, hs⟩ := (((continuous_fst.tendsto _).comp h2).eventually (gt_mem_nhds hx1.1)).exists
  obtain ⟨t, ht⟩ := (((continuous_fst.tendsto _).comp h3).eventually (lt_mem_nhds hx1.2)).exists
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge (continuous_fst.comp h1.continuous)
    ⟨s, hs.le⟩ ⟨t, ht.le⟩
  exact ⟨r, Prod.ext hr ((h4 r).2.trans hx2.symm)⟩

/-- **The region matters**: in a region without the origin no trajectory of the field `link` runs
from the first zero to the second. -/
theorem connectingSet_link_compl :
    connectingSet (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) link {0}ᶜ ((-1, 0, 0) : ℝ × ℝ × ℝ) (1, 0, 0) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨γ, h1, -, h2, h3, h4⟩ := mem_connectingSet_iff.1 hx
  have h5 : (0 : ℝ × ℝ × ℝ) ∈ range γ := by
    rw [range_eq_of_trajectory_link h1 h3 h4]
    simp
  obtain ⟨t, ht⟩ := h5
  exact h2 t ht

/-- **The direction matters**: no trajectory of the field `link` runs from the second zero to the
first. -/
theorem connectingSet_link_reverse :
    connectingSet (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) link univ ((1, 0, 0) : ℝ × ℝ × ℝ) (-1, 0, 0) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨γ, h1, -, -, h3, h4⟩ := mem_connectingSet_iff.1 hx
  have h5 : ∀ t, HasDerivAt (fun t => (γ t).1 - (γ t).1 ^ 3 / 3) ((1 - (γ t).1 ^ 2) ^ 2) t := by
    intro t
    have k1 := hasDerivWithinAt_fst (isMIntegralCurveOn_iff_hasDerivWithinAt.1
      (isMIntegralCurve_iff_isMIntegralCurveOn.1 h1) t (mem_univ t))
    have k2 := (hasDerivWithinAt_univ.1 k1).sub (((hasDerivWithinAt_univ.1 k1).pow 3).div_const 3)
    refine k2.congr_deriv ?_
    simp only [link]
    push_cast
    ring
  have h6 : Monotone fun t => (γ t).1 - (γ t).1 ^ 3 / 3 :=
    monotone_of_deriv_nonneg (fun t => (h5 t).differentiableAt) fun t => by
      rw [(h5 t).deriv]
      positivity
  have h7 : Continuous fun x : ℝ × ℝ × ℝ => x.1 - x.1 ^ 3 / 3 := by fun_prop
  have h8 := h6.le_of_tendsto ((h7.tendsto _).comp h3) 0
  have h9 := h6.ge_of_tendsto ((h7.tendsto _).comp h4) 0
  norm_num at h8 h9
  linarith

/-- The only multi-trajectory of the field `link` is the open segment between its zeros. -/
theorem isMultiTrajectory_link {X : Set (ℝ × ℝ × ℝ)} :
    IsMultiTrajectory (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) link univ (fun _ : Fin 1 => ((-1, 0, 0) : ℝ × ℝ × ℝ))
      (fun _ : Fin 1 => (1, 0, 0)) X ↔ X = {x | x.1 ∈ Ioo (-1) 1 ∧ x.2 = 0} := by
  constructor
  · rintro ⟨σ, c, rfl, h⟩
    obtain ⟨h1, -, h2, h3⟩ := h 0
    exact (iSup_unique (f := fun i => range (c i))).trans (range_eq_of_trajectory_link h1 h2 h3)
  · rintro rfl
    have h1 := isMIntegralCurve_linkCurve one_pos
    have h2 := tendsto_linkCurve_atTop one_pos
    exact ⟨Equiv.refl _, fun _ => linkCurve 1,
      (range_eq_of_trajectory_link h1 tendsto_linkCurve_atBot h2).symm.trans
        (iSup_unique (f := fun _ : Fin 1 => range (linkCurve 1))).symm,
      fun _ => ⟨h1, fun _ => mem_univ _, tendsto_linkCurve_atBot, h2⟩⟩

/-- A zero of index two that no trajectory can reach, for want of zeros of index one, leaves no
multi-trajectory. -/
theorem not_isMultiTrajectory_link : ¬ IsMultiTrajectory (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) link univ
    (fun _ : Fin 0 => ((-1, 0, 0) : ℝ × ℝ × ℝ)) (fun _ : Fin 1 => (1, 0, 0)) ∅ := by
  rintro ⟨σ, -⟩
  exact (σ.symm 0).elim0

end Examples

end Published3.Dynamics
