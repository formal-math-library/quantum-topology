import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Lift
import Canon.TangleGeneral.Higher.Proofs.Charts.Projections
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.FromPatch

/-!
# Balls over which the members of a family are graphs near given points

Let smooth frames of planes be given along points of a family such that the coordinates in the
frames are injective on the tangent spaces at the points.  Near the points each member is then a
graph over a ball of coordinates.  The radii of these balls form an open set, with a radius it
contains the smaller ones, and over the balls of smoothly chosen radii the graph is smooth in the
coordinates and the parameter.

## Main definitions

* `TangleGeneral.Higher.IsFramedCentre σ c e`: the points with frames.
* `TangleGeneral.Higher.IsGraphBall σ c e s δ ρ`: in a ball of radius `δ` a graph over one of `3 ρ`.
* `TangleGeneral.Higher.graphLift`: the point with given coordinates.
* `TangleGeneral.Higher.graphNear`: the neighbourhood in which the family is the graph.

## Main results

* `TangleGeneral.Higher.IsFramedCentre.eventually_isGraphBall`, `exists_isGraphBall`.
* `TangleGeneral.Higher.IsFramedCentre.contDiffAt_graphLift`: smoothness.
* `TangleGeneral.Higher.isGraphBall_spatial_iff`, `graphLift_spatial`: naturality.
-/

open Set Filter Function Metric HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {n d l m : ℕ} {K : Fin d → ℕ}

/-- The coordinates in a frame of a position from a moving centre. -/
def graphCoord (c : ExtSimplex l → Fin d → ℝ) (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin d → ℝ))
    (s : ExtSimplex l) (y : Fin d → ℝ) : Fin n → ℝ :=
  leftInverse (e s) (y - c s)

/-- The coordinates are injective on the tangent space at a position. -/
def IsFrameTransverseAt (σ : PBordSimplex 0 n d K l)
    (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin d → ℝ)) (s : ExtSimplex l) (y : Fin d → ℝ) : Prop :=
  ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y, s), leftInverse (e s) v.2 = 0 → v = 0

/-- **Points of a family with frames** whose coordinates are injective on the tangent spaces. -/
structure IsFramedCentre (σ : PBordSimplex 0 n d K l) (c : ExtSimplex l → Fin d → ℝ)
    (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin d → ℝ)) : Prop where
  /-- The points move smoothly. -/
  smooth : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i
  /-- They are points of the family. -/
  mem : ∀ s, ((0 : Fin 0 → ℝ), c s, s) ∈ σ.M
  /-- The frames move smoothly. -/
  smooth_frame : ExtSimplex.IsSmooth e
  /-- They are frames. -/
  injective_frame : ∀ s, Injective (e s)
  /-- The coordinates are injective on the tangent spaces at the points. -/
  transverse : ∀ s, IsFrameTransverseAt σ e s (c s)

/-- **The member is a graph near the point**: within `δ` its coordinates are injective, on the
tangent spaces too, and take all values in the ball of radius `3 ρ`. -/
structure IsGraphBall (σ : PBordSimplex 0 n d K l) (c : ExtSimplex l → Fin d → ℝ)
    (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin d → ℝ)) (s : ExtSimplex l) (δ ρ : ℝ) : Prop where
  /-- The radius in the position is positive. -/
  pos : 0 < δ
  /-- The closed ball is inside the box. -/
  subset_box : ∀ y, dist y (c s) ≤ δ → (y, s) ∈ boxFamily σ.I
  /-- The coordinates are injective on the tangent spaces. -/
  transverse : ∀ y, dist y (c s) ≤ δ → ((0 : Fin 0 → ℝ), y, s) ∈ σ.M → IsFrameTransverseAt σ e s y
  /-- They are injective. -/
  injOn : InjOn (graphCoord c e s) {y | dist y (c s) ≤ δ ∧ ((0 : Fin 0 → ℝ), y, s) ∈ σ.M}
  /-- They take the values in the ball. -/
  exists_coord : ∀ v, ‖v‖ ≤ 3 * ρ →
    ∃ y, dist y (c s) < δ ∧ ((0 : Fin 0 → ℝ), y, s) ∈ σ.M ∧ graphCoord c e s y = v

variable {σ : PBordSimplex 0 n d K l} {c : ExtSimplex l → Fin d → ℝ}
  {e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin d → ℝ)} {s : ExtSimplex l}

/-- Smaller radii of coordinates are allowed. -/
theorem IsGraphBall.mono {δ ρ ρ' : ℝ} (h : IsGraphBall σ c e s δ ρ) (hρ : ρ' ≤ ρ) :
    IsGraphBall σ c e s δ ρ' :=
  { h with exists_coord := fun v hv ↦ h.exists_coord v (hv.trans (by linarith)) }

/-- A point of the member in a ball of the graph of a radius. -/
def IsGraphPoint (σ : PBordSimplex 0 n d K l) (c : ExtSimplex l → Fin d → ℝ)
    (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin d → ℝ)) (s : ExtSimplex l) (ρ : ℝ)
    (y : Fin d → ℝ) : Prop :=
  ∃ δ, IsGraphBall σ c e s δ ρ ∧ dist y (c s) < δ ∧ ((0 : Fin 0 → ℝ), y, s) ∈ σ.M

/-- **Such points are given by their coordinates.** -/
theorem IsGraphPoint.eq {ρ : ℝ} {y y' : Fin d → ℝ} (h : IsGraphPoint σ c e s ρ y)
    (h' : IsGraphPoint σ c e s ρ y') (he : graphCoord c e s y = graphCoord c e s y') : y = y' := by
  obtain ⟨δ, hb, hy, hm⟩ := h
  obtain ⟨δ', hb', hy', hm'⟩ := h'
  rcases le_total δ δ' with hle | hle
  · exact hb'.injOn ⟨hy.le.trans hle, hm⟩ ⟨hy'.le, hm'⟩ he
  · exact hb.injOn ⟨hy.le, hm⟩ ⟨hy'.le.trans hle, hm'⟩ he

open Classical in
/-- **The point with given coordinates.** -/
def graphLift (σ : PBordSimplex 0 n d K l) (c : ExtSimplex l → Fin d → ℝ)
    (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin d → ℝ)) (s : ExtSimplex l) (ρ : ℝ)
    (v : Fin n → ℝ) : Fin d → ℝ :=
  if h : ∃ y, IsGraphPoint σ c e s ρ y ∧ graphCoord c e s y = v then h.choose else c s + e s v

/-- It is the point with these coordinates. -/
theorem graphLift_eq {ρ : ℝ} {y : Fin d → ℝ} {v : Fin n → ℝ} (h : IsGraphPoint σ c e s ρ y)
    (hv : graphCoord c e s y = v) : graphLift σ c e s ρ v = y := by
  have hex : ∃ y, IsGraphPoint σ c e s ρ y ∧ graphCoord c e s y = v := ⟨y, h, hv⟩
  rw [graphLift, dif_pos hex]
  exact hex.choose_spec.1.eq h (hex.choose_spec.2.trans hv.symm)

/-- **Over the ball it is a point of the member** with these coordinates. -/
theorem isGraphPoint_graphLift {ρ : ℝ} {v : Fin n → ℝ} (hρ : ∃ δ, IsGraphBall σ c e s δ ρ)
    (hv : ‖v‖ ≤ 3 * ρ) : IsGraphPoint σ c e s ρ (graphLift σ c e s ρ v) ∧
      graphCoord c e s (graphLift σ c e s ρ v) = v := by
  obtain ⟨δ, hb⟩ := hρ
  obtain ⟨y, hy, hm, hc⟩ := hb.exists_coord v hv
  rw [graphLift_eq ⟨δ, hb, hy, hm⟩ hc]
  exact ⟨⟨δ, hb, hy, hm⟩, hc⟩

/-- The neighbourhood in which the family is the graph over the balls of given radii. -/
def graphNear (σ : PBordSimplex 0 n d K l) (c : ExtSimplex l → Fin d → ℝ)
    (e : ExtSimplex l → (Fin n → ℝ) →L[ℝ] (Fin d → ℝ)) (ρ₀ ρ : ExtSimplex l → ℝ) :
    Set ((Fin d → ℝ) × ExtSimplex l) :=
  {p | ‖graphCoord c e p.2 p.1‖ < ρ p.2 ∧
    ∃ δ, IsGraphBall σ c e p.2 δ (ρ₀ p.2) ∧ dist p.1 (c p.2) < δ}

namespace IsFramedCentre

variable (h : IsFramedCentre σ c e)
include h

/-- The points move continuously. -/
theorem continuous : Continuous c :=
  continuous_pi fun i ↦ ExtSimplex.IsSmooth.continuous (h.smooth i)

/-- At the projected parameters they move smoothly. -/
theorem contDiff_centre : ContDiff ℝ ∞ fun p : Fin (l + 1) → ℝ ↦ c (toSimplex p) :=
  contDiff_pi.2 fun i ↦ (contDiff_toSimplex_of_isSmooth (h.smooth i))

/-- So do the coordinates. -/
theorem contDiff_leftInverse :
    ContDiff ℝ ∞ fun p : Fin (l + 1) → ℝ ↦ leftInverse (e (toSimplex p)) :=
  contDiff_iff_contDiffAt.2 fun p ↦ ContDiffAt.comp (g := leftInverse)
    (f := fun p : Fin (l + 1) → ℝ ↦ e (toSimplex p)) p
    (contDiffAt_leftInverse (h.injective_frame _))
    (contDiff_toSimplex_of_isSmooth h.smooth_frame).contDiffAt

/-- The coordinates are continuous. -/
theorem continuous_graphCoord :
    Continuous fun p : (Fin d → ℝ) × ExtSimplex l ↦ graphCoord c e p.2 p.1 := by
  have hL : Continuous fun t : ExtSimplex l ↦ leftInverse (e t) :=
    (h.contDiff_leftInverse.continuous.comp continuous_subtype_val).congr fun t ↦ by
      simp only [comp_apply, toSimplex_val]
  exact (hL.comp continuous_snd).clm_apply (continuous_fst.sub (h.continuous.comp continuous_snd))

omit h in
/-- The coordinates of the points vanish. -/
theorem graphCoord_centre (t : ExtSimplex l) : graphCoord c e t (c t) = 0 := by
  simp [graphCoord]

/-- **Near a transverse point the coordinates and parameters parametrise the family smoothly.** -/
theorem exists_localInverse {y₀ : Fin d → ℝ} (hy : ((0 : Fin 0 → ℝ), y₀, s) ∈ σ.M)
    (ht : IsFrameTransverseAt σ e s y₀) :
    ∃ ψ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ,
      ContDiffAt ℝ ∞ ψ (graphCoord c e s y₀, s.1) ∧ ψ (graphCoord c e s y₀, s.1) = y₀ ∧
      (∀ᶠ b in 𝓝 (graphCoord c e s y₀, s.1), ((0 : Fin 0 → ℝ), ψ b, toSimplex b.2) ∈ σ.M ∧
        graphCoord c e (toSimplex b.2) (ψ b) = b.1) ∧
      ∀ᶠ p : (Fin d → ℝ) × ExtSimplex l in 𝓝 (y₀, s), ((0 : Fin 0 → ℝ), p.1, p.2) ∈ σ.M →
        ψ (graphCoord c e p.2 p.1, p.2.1) = p.1 ∧ IsFrameTransverseAt σ e p.2 p.1 := by
  let q : (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin n → ℝ) :=
    fun p ↦ (leftInverse (e (toSimplex p))).comp (ContinuousLinearMap.snd ℝ _ _)
  have hqs : ∀ (t : ExtSimplex l) (v : (Fin 0 → ℝ) × (Fin d → ℝ)),
      q t.1 v = leftInverse (e t) v.2 := fun t v ↦ by simp [q, toSimplex_val]
  obtain ⟨ψ, hψ, hψ₀, hev, hev'⟩ := exists_projectionInverse σ
    (q := q) (h.contDiff_leftInverse.clm_comp contDiff_const) (Module.finrank_fin_fun ℝ) hy
    (fun v hv hv0 ↦ ht v hv (by rwa [hqs] at hv0))
  let A : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
    fun b ↦ (b.1 + leftInverse (e (toSimplex b.2)) (c (toSimplex b.2)), b.2)
  have hA : ContDiff ℝ ∞ A := (contDiff_fst.add
    ((h.contDiff_leftInverse.clm_apply h.contDiff_centre).comp contDiff_snd)).prodMk contDiff_snd
  have hAc : ∀ (t : ExtSimplex l) (y : Fin d → ℝ),
      A (graphCoord c e t y, t.1) = (q t.1 ((0 : Fin 0 → ℝ), y), t.1) := fun t y ↦ by
    simp [A, hqs, graphCoord, toSimplex_val]
  have hA₀ := hAc s y₀
  refine ⟨fun b ↦ (ψ (A b)).2, contDiff_snd.contDiffAt.comp _ (ContDiffAt.comp (g := ψ) _
    (hA₀.symm ▸ hψ) hA.contDiffAt), by simp only [hA₀, hψ₀], ?_, ?_⟩
  · filter_upwards [hA.continuous.continuousAt.tendsto.eventually (hA₀.symm ▸ hev)]
      with b ⟨hb, hb'⟩
    refine ⟨(Subsingleton.elim (ψ (A b)).1 (0 : Fin 0 → ℝ)) ▸ hb, ?_⟩
    rw [hqs] at hb'
    rw [graphCoord, map_sub, hb']
    simp [A]
  · have hι : Continuous fun p : (Fin d → ℝ) × ExtSimplex l ↦
        (((0 : Fin 0 → ℝ), p.1, p.2) : Total 0 d l) := by fun_prop
    filter_upwards [(hι.tendsto (y₀, s)).eventually hev'] with p hp hm
    obtain ⟨h1, h2⟩ := hp hm
    exact ⟨by rw [hAc, h1], fun v hv hv0 ↦ h2 v hv (by rw [hqs]; exact hv0)⟩

/-- **The graph balls form an open set.** -/
theorem eventually_isGraphBall {δ ρ : ℝ} (hb : IsGraphBall σ c e s δ ρ) (hρ : 0 ≤ ρ) :
    ∀ᶠ z : ExtSimplex l × ℝ in 𝓝 (s, ρ), IsGraphBall σ c e z.1 δ z.2 := by
  have hbox : IsOpen (boxFamily σ.I) := by
    simp only [boxFamily, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt (((σ.I i).continuous_a 0).comp continuous_snd)
        ((continuous_apply i).comp continuous_fst)).inter (isOpen_lt
        ((continuous_apply i).comp continuous_fst) (((σ.I i).continuous_b _).comp continuous_snd))
  -- positions relative to the moving point
  have hmove : Continuous fun q : ExtSimplex l × (Fin d → ℝ) ↦ (c q.1 + q.2, q.1) :=
    ((h.continuous.comp continuous_fst).add continuous_snd).prodMk continuous_fst
  have hdist : ∀ {t : ExtSimplex l} {u : Fin d → ℝ}, u ∈ closedBall (0 : Fin d → ℝ) δ ↔
      dist (c t + u) (c t) ≤ δ := fun {t u} ↦ by simp [dist_eq_norm]
  have hK : IsCompact (closedBall (0 : Fin d → ℝ) δ) := isCompact_closedBall _ _
  have hbox' : ∀ᶠ t in 𝓝 s, ∀ u ∈ closedBall (0 : Fin d → ℝ) δ, (c t + u, t) ∈ boxFamily σ.I :=
    hK.eventually_forall_of_forall_eventually fun u hu ↦
      (hmove.tendsto (s, u)).eventually (hbox.mem_nhds (hb.subset_box _ (hdist.1 hu)))
  have hnot : ∀ u ∈ closedBall (0 : Fin d → ℝ) δ, ((0 : Fin 0 → ℝ), c s + u, s) ∉ σ.M →
      ∀ᶠ z : ExtSimplex l × (Fin d → ℝ) in 𝓝 (s, u),
        ((0 : Fin 0 → ℝ), c z.1 + z.2, z.1) ∉ σ.M := fun u hu hm ↦
    (hmove.tendsto (s, u)).eventually
      (eventually_times_notMem σ (p := (c s + u, s)) (hb.subset_box _ (hdist.1 hu)) hm)
  have htr : ∀ᶠ t in 𝓝 s, ∀ u ∈ closedBall (0 : Fin d → ℝ) δ,
      ((0 : Fin 0 → ℝ), c t + u, t) ∈ σ.M → IsFrameTransverseAt σ e t (c t + u) :=
    hK.eventually_forall_of_forall_eventually fun u hu ↦ by
      by_cases hm : ((0 : Fin 0 → ℝ), c s + u, s) ∈ σ.M
      · obtain ⟨ψ, -, -, -, hψ⟩ := h.exists_localInverse hm (hb.transverse _ (hdist.1 hu) hm)
        filter_upwards [(hmove.tendsto (s, u)).eventually hψ] with z hz hz' using (hz hz').2
      · filter_upwards [hnot u hu hm] with z hz hz' using absurd hz' hz
  have hinj : ∀ᶠ t in 𝓝 s, ∀ uv ∈ closedBall (0 : Fin d → ℝ) δ ×ˢ closedBall (0 : Fin d → ℝ) δ,
      ((0 : Fin 0 → ℝ), c t + uv.1, t) ∈ σ.M → ((0 : Fin 0 → ℝ), c t + uv.2, t) ∈ σ.M →
      graphCoord c e t (c t + uv.1) = graphCoord c e t (c t + uv.2) → uv.1 = uv.2 :=
    (hK.prod hK).eventually_forall_of_forall_eventually fun ⟨u, u'⟩ ⟨hu, hu'⟩ ↦ by
      have h₁ : Continuous fun z : ExtSimplex l × (Fin d → ℝ) × (Fin d → ℝ) ↦ (z.1, z.2.1) := by
        fun_prop
      have h₂ : Continuous fun z : ExtSimplex l × (Fin d → ℝ) × (Fin d → ℝ) ↦ (z.1, z.2.2) := by
        fun_prop
      by_cases hm : ((0 : Fin 0 → ℝ), c s + u, s) ∈ σ.M
      swap
      · filter_upwards [(h₁.tendsto (s, u, u')).eventually (hnot u hu hm)] with z hz hz'
          using absurd hz' hz
      by_cases hm' : ((0 : Fin 0 → ℝ), c s + u', s) ∈ σ.M
      swap
      · filter_upwards [(h₂.tendsto (s, u, u')).eventually (hnot u' hu' hm')] with z hz _ hz'
          using absurd hz' hz
      by_cases he : graphCoord c e s (c s + u) = graphCoord c e s (c s + u')
      · obtain rfl : u = u' :=
          add_left_cancel (hb.injOn ⟨hdist.1 hu, hm⟩ ⟨hdist.1 hu', hm'⟩ he)
        obtain ⟨ψ, -, -, -, hψ⟩ := h.exists_localInverse hm (hb.transverse _ (hdist.1 hu) hm)
        filter_upwards [((hmove.comp h₁).tendsto (s, u, u)).eventually hψ,
          ((hmove.comp h₂).tendsto (s, u, u)).eventually hψ] with z hz hz' hzm hzm' hze
        exact add_left_cancel ((hz hzm).1.symm.trans
          ((congrArg (fun a ↦ ψ (a, z.1.1)) hze).trans (hz' hzm').1))
      · filter_upwards [((isOpen_ne_fun (h.continuous_graphCoord.comp (hmove.comp h₁))
          (h.continuous_graphCoord.comp (hmove.comp h₂))).mem_nhds
            (show (s, u, u') ∈ _ from he))] with z hz _ _ hze using absurd hze hz
  have hcov : ∀ᶠ z : ExtSimplex l × ℝ in 𝓝 (s, ρ), ∀ w ∈ closedBall (0 : Fin n → ℝ) 3,
      ∃ y, dist y (c z.1) < δ ∧ ((0 : Fin 0 → ℝ), y, z.1) ∈ σ.M ∧
        graphCoord c e z.1 y = z.2 • w :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w hw ↦ by
      obtain ⟨y, hy, hm, hc⟩ := hb.exists_coord (ρ • w) (by
        rw [norm_smul, Real.norm_of_nonneg hρ, mul_comm]
        exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hw) hρ)
      obtain ⟨ψ, hψc, hψ₀, hψ, -⟩ := h.exists_localInverse hm (hb.transverse y hy.le hm)
      rw [hc] at hψc hψ₀ hψ
      have hb' : Continuous fun z : (ExtSimplex l × ℝ) × (Fin n → ℝ) ↦
          (z.1.2 • z.2, z.1.1.1) := by fun_prop
      have ht := hb'.tendsto ((s, ρ), w)
      have hd : ContinuousAt (fun z : (ExtSimplex l × ℝ) × (Fin n → ℝ) ↦
          dist (ψ (z.1.2 • z.2, z.1.1.1)) (c z.1.1)) ((s, ρ), w) :=
        (ContinuousAt.comp (g := ψ) (f := fun z : (ExtSimplex l × ℝ) × (Fin n → ℝ) ↦
            (z.1.2 • z.2, z.1.1.1)) hψc.continuousAt hb'.continuousAt).dist
          (h.continuous.comp (continuous_fst.comp continuous_fst)).continuousAt
      filter_upwards [ht.eventually hψ,
        hd.eventually (Iio_mem_nhds (show _ < δ by simp only [hψ₀]; exact hy))]
        with z ⟨hzm, hzc⟩ hzd
      simp only [toSimplex_val] at hzm hzc
      exact ⟨_, hzd, hzm, hzc⟩
  filter_upwards [(continuous_fst.tendsto (s, ρ)).eventually (hbox'.and (htr.and hinj)), hcov]
    with z ⟨hzb, hzt, hzi⟩ hzc
  have hmem : ∀ y, dist y (c z.1) ≤ δ → y - c z.1 ∈ closedBall (0 : Fin d → ℝ) δ := fun y hy ↦ by
    simpa [dist_eq_norm] using hy
  refine ⟨hb.pos, fun y hy ↦ ?_, fun y hy hm ↦ ?_, fun y hy y' hy' he ↦ ?_, fun v hv ↦ ?_⟩
  · simpa using hzb _ (hmem y hy)
  · simpa using hzt _ (hmem y hy) (by simpa using hm)
  · simpa using hzi (y - c z.1, y' - c z.1) ⟨hmem y hy.1, hmem y' hy'.1⟩ (by simpa using hy.2)
      (by simpa using hy'.2) (by simpa using he)
  · obtain ⟨y, hy, hm, hc⟩ := hzc (z.2⁻¹ • v) (mem_closedBall_zero_iff.2 (by
      rcases eq_or_ne z.2 0 with h0 | h0
      · simp [h0]
      · have hz : 0 ≤ z.2 := by linarith [norm_nonneg v]
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hz, inv_mul_le_iff₀ (hz.lt_of_ne' h0)]
        linarith))
    refine ⟨y, hy, hm, hc.trans ?_⟩
    rcases eq_or_ne z.2 0 with h0 | h0
    · have hv0 : v = 0 := norm_le_zero_iff.1 (by simpa [h0] using hv)
      rw [h0, zero_smul, hv0]
    · rw [smul_inv_smul₀ h0]

/-- **Small balls are graph balls.** -/
theorem exists_isGraphBall (s : ExtSimplex l) : ∃ δ ρ, 0 < ρ ∧ IsGraphBall σ c e s δ ρ := by
  obtain ⟨ψ, hψc, hψ₀, hψ, hψ'⟩ := h.exists_localInverse (h.mem s) (h.transverse s)
  rw [graphCoord_centre] at hψc hψ₀ hψ
  have hbox : ∀ᶠ y in 𝓝 (c s), (y, s) ∈ boxFamily σ.I := by
    have hm : (c s, s) ∈ boxFamily σ.I := σ.subset_box _ (h.mem s)
    refine eventually_all.2 fun i ↦ ?_
    exact ((continuous_apply i).tendsto (c s)).eventually
      ((eventually_gt_nhds (hm i).1).and (eventually_lt_nhds (hm i).2))
  obtain ⟨δ, hδ, hball⟩ := (nhds_basis_closedBall.eventually_iff).1
    (hbox.and (((Continuous.prodMk_left s).tendsto (c s)).eventually hψ'))
  have hv : ∀ᶠ v in 𝓝 (0 : Fin n → ℝ), dist (ψ (v, s.1)) (c s) < δ ∧
      ((0 : Fin 0 → ℝ), ψ (v, s.1), s) ∈ σ.M ∧ graphCoord c e s (ψ (v, s.1)) = v := by
    have hc : ContinuousAt (fun v ↦ dist (ψ (v, s.1)) (c s)) (0 : Fin n → ℝ) :=
      (ContinuousAt.comp (g := ψ) (f := fun v ↦ (v, s.1)) hψc.continuousAt
        (Continuous.prodMk_left s.1).continuousAt).dist continuousAt_const
    filter_upwards [hc.eventually (Iio_mem_nhds
        (show _ < δ by simp only [hψ₀, dist_self]; exact hδ)),
      ((Continuous.prodMk_left s.1).tendsto (0 : Fin n → ℝ)).eventually hψ] with v hv hv'
    simp only [toSimplex_val] at hv'
    exact ⟨hv, hv'⟩
  obtain ⟨ρ, hρ, hρv⟩ := (nhds_basis_closedBall.eventually_iff).1 hv
  refine ⟨δ, ρ / 3, by positivity, hδ, fun y hy ↦ (hball hy).1, fun y hy hm ↦ ((hball hy).2 hm).2,
    fun y hy y' hy' he ↦ ?_, fun v hv ↦ ?_⟩
  · exact ((hball hy.1).2 hy.2).1.symm.trans
      ((congrArg (fun a ↦ ψ (a, s.1)) he).trans ((hball hy'.1).2 hy'.2).1)
  · obtain ⟨h1, h2, h3⟩ := hρv (mem_closedBall_zero_iff.2 (by linarith))
    exact ⟨_, h1, h2, h3⟩

variable {ρ : ExtSimplex l → ℝ} (hρc : Continuous ρ) (hρ : ∀ t, 0 ≤ ρ t)
  (hρb : ∀ t, ∃ δ, IsGraphBall σ c e t δ (ρ t))
include hρb

/-- The origin lifts to the point. -/
theorem graphLift_zero (t : ExtSimplex l) : graphLift σ c e t (ρ t) 0 = c t := by
  obtain ⟨δ, hb⟩ := hρb t
  exact graphLift_eq ⟨δ, hb, by simpa using hb.pos, h.mem t⟩ (graphCoord_centre t)

include hρc hρ

/-- **The lift is smooth** over the balls. -/
theorem contDiffAt_graphLift {v : Fin n → ℝ} {p : Fin (l + 1) → ℝ}
    (hv : ‖v‖ < 3 * ρ (toSimplex p)) :
    ContDiffAt ℝ ∞ (fun b : (Fin n → ℝ) × (Fin (l + 1) → ℝ) ↦
      graphLift σ c e (toSimplex b.2) (ρ (toSimplex b.2)) b.1) (v, p) := by
  set t := toSimplex p
  obtain ⟨δ, hb⟩ := hρb t
  obtain ⟨y, hy, hm, hc⟩ := hb.exists_coord v hv.le
  obtain ⟨ψ, hψc, hψ₀, hψ, -⟩ := h.exists_localInverse hm (hb.transverse y hy.le hm)
  rw [hc] at hψc hψ₀ hψ
  let P : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
    fun b ↦ (b.1, (toSimplex b.2).1)
  have hP : ContDiff ℝ ∞ P := contDiff_fst.prodMk (contDiff_toSimplex.comp contDiff_snd)
  have hψP : ContDiffAt ℝ ∞ (fun b ↦ ψ (P b)) (v, p) :=
    ContDiffAt.comp (g := ψ) (v, p) hψc hP.contDiffAt
  refine hψP.congr_of_eventuallyEq ?_
  have hS : Continuous fun b : (Fin n → ℝ) × (Fin (l + 1) → ℝ) ↦ toSimplex b.2 :=
    continuous_toSimplex.comp continuous_snd
  filter_upwards [(hP.continuous.tendsto (v, p)).eventually hψ,
    ((hS.prodMk (hρc.comp hS)).tendsto (v, p)).eventually (h.eventually_isGraphBall hb (hρ t)),
    (hψP.continuousAt.dist (h.continuous.comp hS).continuousAt).eventually
      (Iio_mem_nhds (show dist (ψ (P (v, p))) (c t) < δ by
        show dist (ψ (v, t.1)) (c t) < δ
        rw [hψ₀]; exact hy))] with b ⟨hbm, hbc⟩ hbb hbd
  simp only [P, toSimplex_val] at hbm hbc
  exact graphLift_eq ⟨δ, hbb, hbd, hbm⟩ hbc

omit hρb in
/-- **The neighbourhood is open.** -/
theorem isOpen_graphNear {ρ' : ExtSimplex l → ℝ} (hρ' : Continuous ρ') :
    IsOpen (graphNear σ c e ρ ρ') := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨hp, δ, hb, hd⟩ ↦ ?_
  filter_upwards [(isOpen_lt h.continuous_graphCoord.norm (hρ'.comp continuous_snd)).mem_nhds hp,
    ((continuous_snd.prodMk (hρc.comp continuous_snd)).tendsto p).eventually
      (h.eventually_isGraphBall hb (hρ p.2)),
    (isOpen_lt (continuous_fst.dist (h.continuous.comp continuous_snd)) continuous_const).mem_nhds
      hd] with q h1 h2 h3 using ⟨h1, δ, h2, h3⟩

end IsFramedCentre

section Spatial

variable (σ c e) (f : Fin (m + 1) → Fin (l + 1)) (t : ExtSimplex m) (δ ρ : ℝ)

/-- The coordinates are injective where they were. -/
theorem isTransverseAt_spatial_iff {y : Fin d → ℝ}
    (hy : ((0 : Fin 0 → ℝ), y, ExtSimplex.map f t) ∈ σ.M) :
    IsFrameTransverseAt (σ.spatial f) (e ∘ ExtSimplex.map f) t y ↔
      IsFrameTransverseAt σ e (ExtSimplex.map f t) y := by
  simp only [IsFrameTransverseAt, comp_apply]
  rw [show verticalSpace (σ.spatial f).M ((0 : Fin 0 → ℝ), y, t) =
    verticalSpace σ.M ((0 : Fin 0 → ℝ), y, ExtSimplex.map f t) from
      σ.verticalSpace_spatial f ((0 : Fin 0 → ℝ), y, t) hy]

/-- **Graph balls pull back.** -/
theorem isGraphBall_spatial_iff :
    IsGraphBall (σ.spatial f) (c ∘ ExtSimplex.map f) (e ∘ ExtSimplex.map f) t δ ρ ↔
      IsGraphBall σ c e (ExtSimplex.map f t) δ ρ :=
  ⟨fun h ↦ ⟨h.pos, h.subset_box,
      fun y hy hm ↦ (isTransverseAt_spatial_iff σ e f t hm).1 (h.transverse y hy hm),
      h.injOn, h.exists_coord⟩,
    fun h ↦ ⟨h.pos, h.subset_box,
      fun y hy hm ↦ (isTransverseAt_spatial_iff σ e f t hm).2 (h.transverse y hy hm),
      h.injOn, h.exists_coord⟩⟩

/-- **The lift pulls back.** -/
theorem graphLift_spatial (v : Fin n → ℝ) :
    graphLift (σ.spatial f) (c ∘ ExtSimplex.map f) (e ∘ ExtSimplex.map f) t ρ v =
      graphLift σ c e (ExtSimplex.map f t) ρ v := by
  have hiff : ∀ y, (IsGraphPoint (σ.spatial f) (c ∘ ExtSimplex.map f) (e ∘ ExtSimplex.map f) t ρ y ∧
      graphCoord (c ∘ ExtSimplex.map f) (e ∘ ExtSimplex.map f) t y = v) ↔
      (IsGraphPoint σ c e (ExtSimplex.map f t) ρ y ∧
        graphCoord c e (ExtSimplex.map f t) y = v) := fun y ↦
    and_congr_left fun _ ↦ exists_congr fun δ ↦ and_congr_left fun _ ↦
      isGraphBall_spatial_iff σ c e f t δ ρ
  by_cases hex : ∃ y, IsGraphPoint σ c e (ExtSimplex.map f t) ρ y ∧
      graphCoord c e (ExtSimplex.map f t) y = v
  · obtain ⟨y, hy, hyv⟩ := hex
    rw [graphLift_eq hy hyv]
    exact graphLift_eq ((hiff y).2 ⟨hy, hyv⟩).1 hyv
  · rw [graphLift, graphLift, dif_neg hex, dif_neg fun ⟨y, hy⟩ ↦ hex ⟨y, (hiff y).1 hy⟩]
    rfl

/-- **The neighbourhood pulls back.** -/
theorem graphNear_spatial (ρ₀ ρ₁ : ExtSimplex l → ℝ) :
    graphNear (σ.spatial f) (c ∘ ExtSimplex.map f) (e ∘ ExtSimplex.map f)
        (ρ₀ ∘ ExtSimplex.map f) (ρ₁ ∘ ExtSimplex.map f) =
      (fun q ↦ (q.1, ExtSimplex.map f q.2)) ⁻¹' graphNear σ c e ρ₀ ρ₁ := by
  ext q
  exact and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_left fun _ ↦
    isGraphBall_spatial_iff σ c e f q.2 δ (ρ₀ (ExtSimplex.map f q.2))

end Spatial

end TangleGeneral.Higher
