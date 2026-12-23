import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Inverse
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Coords
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Pushing a curve to one side

A curve on a marked surface is moved to one side by finitely many pushes in preferred charts,
each in a fixed direction of the chart that is positively transverse to the curve. The result is
a smooth family starting at the curve whose velocity in the time is independent of the velocity
of the curve at each interior parameter and which is linear near the ends of an arc, where it
vanishes to first order exactly.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-! ### Frames in the preferred charts -/

/-- The preferred chart at a point as plane coordinates. -/
def chartCoords (x : S.carrier) : PlaneCoords S where
  toPartialEquiv := extChartAt (𝓡∂ 2) x
  open_source := isOpen_extChartAt_source x
  contMDiffOn_toFun := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm x

@[simp] lemma mem_chartCoords_source (x : S.carrier) : x ∈ (chartCoords x).source :=
  mem_extChartAt_source x

/-- The differential of a preferred chart is a change of coordinates of the tangent bundle. -/
lemma chartCoords_differential {x y : S.carrier} (hy : y ∈ (chartCoords x).source) :
    (chartCoords x).differential y = tangentCoordChange (𝓡∂ 2) y x y := by
  have hy' : y ∈ (chartAt (EuclideanHalfSpace 2) x).source := by
    simpa [chartCoords] using hy
  have h := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡∂ 2) hy'
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy'] at h
  exact h.symm

/-- A point in the source of a preferred chart is interior exactly if its first coordinate is
positive. -/
lemma isInteriorPoint_iff_chartCoords {x y : S.carrier} (hy : y ∈ (chartCoords x).source) :
    (𝓡∂ 2).IsInteriorPoint y ↔ 0 < chartCoords x y 0 := by
  have hy' : y ∈ (chartAt (EuclideanHalfSpace 2) x).source := by
    simpa [chartCoords] using hy
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x) hy']
  constructor
  · intro h
    have h' := OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h'
    exact h'
  · intro h
    refine OpenPartialHomeomorph.mem_interior_extend_target (chartAt (EuclideanHalfSpace 2) x)
      ((chartAt (EuclideanHalfSpace 2) x).map_source hy') ?_
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact h

/-- The determinant of the coordinates of two vectors of the plane. -/
def frameDet (v w : EuclideanSpace ℝ (Fin 2)) : ℝ := v 0 * w 1 - w 0 * v 1

/-- Near a point, read in the chart there, the positive frames are those whose determinant has
one sign. -/
lemma exists_frame_sign (x : S.carrier) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ (chartCoords x).source ∧ ∀ v w,
      IsPositiveFrame y v w ↔
        0 < s * frameDet ((chartCoords x).differential y v) ((chartCoords x).differential y w) := by
  obtain ⟨f, hf, hfo⟩ : ∃ (f : EuclideanSpace ℝ (Fin 2)
      [⋀^Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ) (hf : f ≠ 0),
      rayOfNeZero ℝ f hf = S.orientation.orient x := by
    induction S.orientation.orient x using Module.Ray.ind with
    | h f hf => exact ⟨f, hf, rfl⟩
  refine ⟨f planeFrameBasis, (f.map_basis_ne_zero_iff _).2 hf, ?_⟩
  filter_upwards [S.orientation.eventually_preserves x,
    (chartCoords x).open_source.mem_nhds (mem_chartCoords_source x)] with y hA hy
  refine ⟨hy, fun v w => ?_⟩
  rw [chartCoords_differential hy, frameDet]
  exact isPositiveFrame_iff_det hf hfo hA v w

/-- If a frame is not negative, adding a positively transverse vector with a positive weight
makes it positive. -/
lemma isPositiveFrame_add_smul {x : S.carrier} {v q u : EuclideanSpace ℝ (Fin 2)} {β : ℝ}
    (hβ : 0 < β) (hq : ¬IsPositiveFrame x q v) (hu : IsPositiveFrame x v u) :
    IsPositiveFrame x v (q + β • u) := by
  obtain ⟨s, -, h⟩ := exists_frame_sign x
  obtain ⟨-, h⟩ := h.self_of_nhds
  rw [h, not_lt] at hq
  rw [h] at hu ⊢
  simp only [frameDet, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hq hu ⊢
  nlinarith [mul_pos hβ hu]

/-- A positive frame is not positive in the other order. -/
lemma not_isPositiveFrame_swap {x : S.carrier} {v w : EuclideanSpace ℝ (Fin 2)}
    (h : IsPositiveFrame x v w) : ¬IsPositiveFrame x w v := by
  obtain ⟨s, -, hs⟩ := exists_frame_sign x
  obtain ⟨-, hs⟩ := hs.self_of_nhds
  rw [hs] at h ⊢
  simp only [frameDet] at h ⊢
  nlinarith

/-- A positive frame is linearly independent. -/
lemma linearIndependent_of_isPositiveFrame {x : S.carrier} {v w : EuclideanSpace ℝ (Fin 2)}
    (h : IsPositiveFrame x v w) : LinearIndependent ℝ ![v, w] := by
  obtain ⟨s, -, hs⟩ := exists_frame_sign x
  obtain ⟨-, hs⟩ := hs.self_of_nhds
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [hs] at h
  have h' := congrArg ((chartCoords x).differential x) hab
  rw [map_add, map_smul, map_smul, map_zero] at h'
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h'
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
  set p := (chartCoords x).differential x v
  set r := (chartCoords x).differential x w
  have hd : frameDet p r ≠ 0 := fun hd => by rw [hd, mul_zero] at h; exact h.false
  constructor
  · refine mul_right_cancel₀ hd ?_
    simp only [frameDet, zero_mul]
    linear_combination r 1 * h0 - r 0 * h1
  · refine mul_right_cancel₀ hd ?_
    simp only [frameDet, zero_mul]
    linear_combination p 0 * h1 - p 1 * h0

/-! ### Velocities -/

/-- The velocity of a periodic curve is periodic. -/
lemma curveVelocityWithin_add_intCast {c : ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain false)) (hp : Function.Periodic c 1)
    (t : ℝ) (k : ℤ) :
    curveVelocityWithin S false c (t + k) = curveVelocityWithin S false c t := by
  have he : c (t + k) = c t := by simpa using hp.int_mul k t
  have h : HasDerivAt (extChartAt (𝓡∂ 2) (c t) ∘ c)
      ((chartCoords (c t)).differential (c (t + k)) (curveVelocityWithin S false c (t + k)))
      (t + k) := hasDerivWithinAt_univ.1 (PlaneCoords.hasDerivWithinAt_comp
        (κ := chartCoords (c t)) hc trivial (by rw [he]; exact mem_chartCoords_source _))
  have h' := h.comp_add_const t k
  have hg : (fun u => (extChartAt (𝓡∂ 2) (c t) ∘ c) (u + (k : ℝ))) =
      extChartAt (𝓡∂ 2) (c t) ∘ c := by
    funext u
    simp [show c (u + k) = c u by simpa using hp.int_mul k u]
  rw [hg, he] at h'
  exact ((chartCoords (c t)).injective_differential (mem_chartCoords_source _)
    ((PlaneCoords.differential_velocity_eq hc trivial (mem_chartCoords_source _)
      h'.hasDerivWithinAt))).symm

/-- The coordinates of the velocities of a curve depend continuously on the parameter. -/
lemma continuousWithinAt_differential_velocity {a : Bool} {c : ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a)) (κ : PlaneCoords S) {t : ℝ}
    (ht : t ∈ paramDomain a) (hs : c t ∈ κ.source) :
    ContinuousWithinAt (fun u => κ.differential (c u) (curveVelocityWithin S a c u))
      (paramDomain a) t := by
  obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 hc.continuousOn κ.source κ.open_source
  have hmem : ∀ u ∈ paramDomain a ∩ U, c u ∈ κ.source := fun u hu =>
    (hUe.symm.subset (⟨hu.2, hu.1⟩ : u ∈ U ∩ paramDomain a)).1
  have htU : t ∈ U := (hUe.subset (⟨hs, ht⟩ : t ∈ c ⁻¹' κ.source ∩ paramDomain a)).1
  have hd := (uniqueDiffOn_paramDomain a).inter hU
  have hC : ContDiffOn ℝ ∞ (κ ∘ c) (paramDomain a ∩ U) := contMDiffOn_iff_contDiffOn.1
    (κ.contMDiffOn_toFun.comp (hc.mono inter_subset_left) hmem)
  have h := (hC.continuousOn_derivWithin hd (by simp)).congr fun u hu =>
    ((PlaneCoords.hasDerivWithinAt_comp hc hu.1 (hmem u hu)).mono
      inter_subset_left |>.derivWithin (hd u hu)).symm
  exact (h t ⟨ht, htU⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (hU.mem_nhds htU))

variable (S) in
/-- The velocity in the time of a family of points at time zero. -/
def sideVelocity (Φ : ℝ → ℝ → S.carrier) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun θ => Φ θ t) 0 (1 : ℝ)

/-- A family of curves that starts at a given curve, is periodic for a loop, keeps the ends of an
arc, and moves the curve nowhere to its negative side. -/
structure IsPushFamily (a : Bool) (c : ℝ → S.carrier) (ρ : ℝ) (Φ : ℝ → ℝ → S.carrier) : Prop where
  pos : 0 < ρ
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ p.1 p.2)
    (Ioo (-ρ) ρ ×ˢ paramDomain a)
  zero : EqOn (Φ 0) c (paramDomain a)
  periodic : a = false → ∀ θ, Function.Periodic (Φ θ) 1
  ends : a = true → ∀ θ b, Φ θ (endParam b) = c (endParam b)
  not_negative : ∀ t ∈ innerDomain a,
    ¬IsPositiveFrame (c t) (sideVelocity S Φ t) (curveVelocityWithin S a c t)

namespace IsPushFamily

variable {a : Bool} {c : ℝ → S.carrier} {ρ : ℝ} {Φ : ℝ → ℝ → S.carrier}

lemma zero_mem (h : IsPushFamily a c ρ Φ) : (0 : ℝ) ∈ Ioo (-ρ) ρ :=
  ⟨neg_lt_zero.2 h.pos, h.pos⟩

/-- The family is continuous at time zero. -/
lemma continuousWithinAt (h : IsPushFamily a c ρ Φ) {t : ℝ} (ht : t ∈ paramDomain a) :
    ContinuousWithinAt (fun p : ℝ × ℝ => Φ p.1 p.2) (univ ×ˢ paramDomain a) (0, t) :=
  (h.contMDiffOn.continuousOn (0, t) ⟨h.zero_mem, ht⟩).mono_of_mem_nhdsWithin (by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod (Ioo_mem_nhds h.zero_mem.1 h.zero_mem.2) self_mem_nhdsWithin)

/-- The coordinates of the velocity in the time. -/
lemma hasDerivAt_sideVelocity (h : IsPushFamily a c ρ Φ) {t : ℝ} (ht : t ∈ paramDomain a)
    {κ : PlaneCoords S} (hs : c t ∈ κ.source) :
    HasDerivAt (fun θ => κ (Φ θ t)) (κ.differential (c t) (sideVelocity S Φ t)) 0 := by
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun θ => Φ θ t) 0 :=
    ((h.contMDiffOn (0, t) ⟨h.zero_mem, ht⟩).comp (f := fun θ => (θ, t)) 0
      (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const) (s := Ioo (-ρ) ρ)
      fun θ hθ => ⟨hθ, ht⟩).contMDiffAt (Ioo_mem_nhds h.zero_mem.1 h.zero_mem.2)
      |>.mdifferentiableAt (by simp)
  have hd := (κ.hasMFDerivAt (x := Φ 0 t) (by rwa [h.zero ht])).comp 0 hg.hasMFDerivAt
  have hd' : HasFDerivAt (fun θ => κ (Φ θ t)) (_ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 hd
  rw [← h.zero ht]
  exact hd'.hasDerivAt

/-- The curve itself is such a family. -/
lemma const (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    (hp : a = false → Function.Periodic c 1) : IsPushFamily a c 1 fun _ => c where
  pos := one_pos
  contMDiffOn := hc.comp contMDiffOn_snd fun _ hp => hp.2
  zero := eqOn_refl _ _
  periodic ha _ := hp ha
  ends _ _ _ := rfl
  not_negative t _ := by
    obtain ⟨s, -, hs⟩ := exists_frame_sign (c t)
    obtain ⟨-, hs⟩ := hs.self_of_nhds
    have h0 : sideVelocity S (fun _ => c) t = 0 := by
      rw [sideVelocity, mfderiv_const]
      rfl
    simp [hs, h0, frameDet]

/-- The velocity in the time of a periodic family is periodic. -/
lemma sideVelocity_add_intCast (h : IsPushFamily a c ρ Φ) (ha : a = false) (t : ℝ) (k : ℤ) :
    sideVelocity S Φ (t + k) = sideVelocity S Φ t := by
  have : (fun θ => Φ θ (t + k)) = fun θ => Φ θ t := by
    funext θ
    simpa using (h.periodic ha θ).int_mul k t
  rw [sideVelocity, this]
  rfl

/-- One push: where `β` does not vanish the family is moved by `θ * β • ν` in the chart at `x`. -/
lemma exists_push (h : IsPushFamily a c ρ Φ) {x : S.carrier} {β : ℝ → ℝ}
    {ν : EuclideanSpace ℝ (Fin 2)} (hβ : ContDiff ℝ ∞ β)
    (hβp : a = false → Function.Periodic β 1) (hβe : a = true → ∀ b, β (endParam b) = 0)
    (hβ0 : ∀ t ∈ paramDomain a, 0 ≤ β t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ tsupport β →
      c t ∈ (chartCoords x).source ∧ (ν 0 = 0 ∨ 0 < chartCoords x (c t) 0))
    (hν : ∀ t ∈ innerDomain a, β t ≠ 0 → c t ∈ (chartCoords x).source ∧ ∀ u,
      (chartCoords x).differential (c t) u = ν →
        IsPositiveFrame (c t) (curveVelocityWithin S a c t) u) :
    ∃ ρ' Φ', IsPushFamily a c ρ' Φ' ∧ ρ' ≤ ρ ∧ (∀ θ t, β t = 0 → Φ' θ t = Φ θ t) ∧
      (∀ θ ∈ Ioo (-ρ') ρ', ∀ t ∈ Icc (0 : ℝ) 1, β t ≠ 0 →
        Φ θ t ∈ (chartCoords x).source ∧ Φ' θ t ∈ (chartCoords x).source ∧
          chartCoords x (Φ' θ t) = chartCoords x (Φ θ t) + (θ * β t) • ν) ∧
      ∀ t ∈ innerDomain a, (β t ≠ 0 ∨
        IsPositiveFrame (c t) (curveVelocityWithin S a c t) (sideVelocity S Φ t)) →
        IsPositiveFrame (c t) (curveVelocityWithin S a c t) (sideVelocity S Φ' t) := by
  classical
  set κ := chartCoords x
  set F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun z => κ (Φ z.1 z.2) + (z.1 * β z.2) • ν with hF
  set D : Set (ℝ × ℝ) := Ioo (-ρ) ρ ×ˢ paramDomain a with hD
  set G : Set (ℝ × ℝ) := {z | Φ z.1 z.2 ∈ κ.source ∧ F z ∈ κ.target} with hG
  have hIcc : Icc (0 : ℝ) 1 ⊆ paramDomain a := by cases a <;> simp [paramDomain]
  -- the push stays in the chart near time zero
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1 ∩ tsupport β, ∀ᶠ z in 𝓝[D] (0, t), z ∈ G := by
    intro t ht
    obtain ⟨hs, hside⟩ := hK t ht.1 ht.2
    have hz : ((0 : ℝ), t) ∈ D := ⟨h.zero_mem, hIcc ht.1⟩
    have hΦc : ContinuousWithinAt (fun z : ℝ × ℝ => Φ z.1 z.2) D (0, t) :=
      h.contMDiffOn.continuousOn _ hz
    have e0 : Φ 0 t = c t := h.zero (hIcc ht.1)
    have hsrc : ∀ᶠ z in 𝓝[D] (0, t), Φ z.1 z.2 ∈ κ.source :=
      hΦc.preimage_mem_nhdsWithin (κ.open_source.mem_nhds (by rwa [e0]))
    have hFc : ContinuousWithinAt F D (0, t) :=
      ((κ.contMDiffOn_toFun.continuousOn.continuousAt
        (κ.open_source.mem_nhds (by rwa [e0]))).comp_continuousWithinAt hΦc).add
        ((continuous_fst.mul (hβ.continuous.comp continuous_snd)).smul
          continuous_const).continuousWithinAt
    have hF0 : F (0, t) = κ (c t) := by simp [F, e0]
    have hrange : ∀ᶠ z in 𝓝[D] (0, t), F z ∈ range (𝓡∂ 2) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      rcases hside with hν0 | hpos
      · refine Eventually.of_forall fun z => ?_
        show 0 ≤ F z 0
        simp only [F, PiLp.add_apply, PiLp.smul_apply, hν0, smul_zero, add_zero]
        exact (chartAt (EuclideanHalfSpace 2) x (Φ z.1 z.2)).2
      · exact (((PiLp.continuous_apply 2 _ (0 : Fin 2)).continuousAt.comp_continuousWithinAt
          hFc).eventually (lt_mem_nhds (by rwa [Function.comp_apply, hF0]))).mono fun _ hz =>
            le_of_lt hz
    have htg : ∀ᶠ z in 𝓝[D] (0, t), F z ∈ κ.target :=
      (tendsto_nhdsWithin_iff.2 ⟨hF0 ▸ hFc.tendsto, hrange⟩).eventually_mem
        (extChartAt_target_mem_nhdsWithin' hs)
    filter_upwards [hsrc, htg] with z h1 h2 using ⟨h1, h2⟩
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ θ ∈ Metric.ball (0 : ℝ) η,
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ tsupport β, ∀ᶠ z in 𝓝[D] (θ, t), z ∈ G :=
    Metric.eventually_nhds_iff_ball.1 ((isCompact_Icc.inter_right
      (isClosed_tsupport β)).eventually_forall_of_forall_eventually fun t ht =>
      ((eventually_nhdsWithin_iff.1 (h0 t ht)).eventually_nhds).mono fun z hz =>
        eventually_nhdsWithin_iff.2 hz)
  set ρ' := min ρ η
  have hρ' : 0 < ρ' := lt_min h.pos hη
  set D' : Set (ℝ × ℝ) := Ioo (-ρ') ρ' ×ˢ paramDomain a with hD'
  have hD'D : D' ⊆ D := prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
    (min_le_left _ _)) subset_rfl
  have hgood : ∀ z ∈ D', z.2 ∈ tsupport β → ∀ᶠ w in 𝓝[D] z, w ∈ G := by
    rintro ⟨θ, t⟩ ⟨hθ, ht⟩ hts
    have hθ' : θ ∈ Metric.ball (0 : ℝ) η := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨(neg_le_neg (min_le_right ρ η)).trans_lt hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
    rcases ha : a with _ | _
    · set k : ℤ := -⌊t⌋
      have hk : t + k ∈ Icc (0 : ℝ) 1 :=
        ⟨by push_cast [k]; linarith [Int.floor_le t],
          by push_cast [k]; linarith [Int.lt_floor_add_one t]⟩
      have hts' : t + k ∈ tsupport β := by
        have e : (Homeomorph.addRight (k : ℝ)) ⁻¹' Function.support β = Function.support β := by
          ext u
          simp [show β (u + k) = β u by simpa using (hβp ha).int_mul k u]
        have := congrArg closure e
        rw [← (Homeomorph.addRight (k : ℝ)).preimage_closure] at this
        exact (Set.ext_iff.1 this t).2 hts
      have hev := eventually_nhdsWithin_iff.1 (hball θ hθ' _ ⟨hk, hts'⟩)
      have hT : Tendsto (fun w : ℝ × ℝ => (w.1, w.2 + (k : ℝ))) (𝓝 (θ, t))
          (𝓝 (θ, t + k)) := Continuous.tendsto (by fun_prop) _
      refine eventually_nhdsWithin_iff.2 ((hT.eventually hev).mono fun w hw hwD => ?_)
      have hΦk : Φ w.1 (w.2 + k) = Φ w.1 w.2 := by
        simpa using (h.periodic ha w.1).int_mul k w.2
      have hβk : β (w.2 + k) = β w.2 := by simpa using (hβp ha).int_mul k w.2
      simpa [G, F, hΦk, hβk] using hw ⟨hwD.1, by simp [ha, paramDomain]⟩
    · exact hball θ hθ' t ⟨by simpa [ha, paramDomain] using ht, hts⟩
  have hmem : ∀ θ ∈ Ioo (-ρ') ρ', ∀ t ∈ paramDomain a, β t ≠ 0 → (θ, t) ∈ G :=
    fun θ hθ t ht hb => (hgood (θ, t) ⟨hθ, ht⟩
      (subset_tsupport β hb)).self_of_nhdsWithin (hD'D ⟨hθ, ht⟩)
  set Φ' : ℝ → ℝ → S.carrier := fun θ t => if β t = 0 then Φ θ t else κ.invFun (F (θ, t))
    with hΦ'
  have heq : ∀ z ∈ G, Φ' z.1 z.2 = κ.invFun (F z) := fun z hz => by
    by_cases hb : β z.2 = 0
    · simp only [Φ', if_pos hb, F, hb, mul_zero, zero_smul, add_zero]
      exact (κ.left_inv hz.1).symm
    · simp [Φ', hb]
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => Φ' p.1 p.2) D' := by
    intro z hz
    by_cases hts : z.2 ∈ tsupport β
    · have hev : ∀ᶠ w in 𝓝[D'] z, w ∈ G := (hgood z hz hts).filter_mono (nhdsWithin_mono _ hD'D)
      have hzG : z ∈ G := hev.self_of_nhdsWithin hz
      have hFs : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ F
          D' z :=
        (((κ.contMDiffOn_toFun _ hzG.1).contMDiffAt (κ.open_source.mem_nhds hzG.1)
          ).comp_contMDiffWithinAt z ((h.contMDiffOn z (hD'D hz)).mono hD'D)).add
          ((contMDiffWithinAt_fst.mul
            (hβ.contMDiff.contMDiffAt.comp_contMDiffWithinAt z contMDiffWithinAt_snd)).smul
            contMDiffWithinAt_const)
      refine ((κ.contMDiffOn_invFun (F z) hzG.2).comp z (hFs.mono (inter_subset_left (t := G)))
        fun w hw => hw.2.2).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hev)
        |>.congr_of_eventuallyEq ?_ (heq z hzG)
      filter_upwards [hev] with w hw using heq w hw
    · refine ((h.contMDiffOn z (hD'D hz)).mono hD'D).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport β).isOpen_compl.mem_nhds hts))] with w hw
        simp [Φ', image_eq_zero_of_notMem_tsupport hw]
      · simp [Φ', image_eq_zero_of_notMem_tsupport hts]
  have hzero : EqOn (Φ' 0) c (paramDomain a) := fun t ht => by
    by_cases hb : β t = 0
    · simpa [Φ', hb] using h.zero ht
    · have := hmem 0 ⟨neg_lt_zero.2 hρ', hρ'⟩ t ht hb
      simp only [Φ', hb, if_false, F, zero_mul, zero_smul, add_zero]
      exact (κ.left_inv this.1).trans (h.zero ht)
  have hchart : ∀ θ ∈ Ioo (-ρ') ρ', ∀ t ∈ paramDomain a, β t ≠ 0 →
      Φ θ t ∈ κ.source ∧ Φ' θ t ∈ κ.source ∧
        κ (Φ' θ t) = κ (Φ θ t) + (θ * β t) • ν := by
    intro θ hθ t ht hb
    have := hmem θ hθ t ht hb
    simp only [Φ', hb, if_false]
    exact ⟨this.1, κ.map_target this.2, κ.right_inv this.2⟩
  -- the velocity in the time
  have hside : ∀ t ∈ innerDomain a,
      (β t = 0 → sideVelocity S Φ' t = sideVelocity S Φ t) ∧
      (β t ≠ 0 → ∃ u, IsPositiveFrame (c t) (curveVelocityWithin S a c t) u ∧
        sideVelocity S Φ' t = sideVelocity S Φ t + β t • u) := by
    intro t ht
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [sideVelocity, sideVelocity, show (fun θ => Φ' θ t) = fun θ => Φ θ t from
        funext fun θ => if_pos hb]
      rfl
    have htP := innerDomain_subset _ ht
    obtain ⟨hs, hpos⟩ := hν t ht hb
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective
      (f := (κ.differential (c t)).toLinearMap)).1 (κ.injective_differential hs) ν
    refine ⟨u, hpos u hu, κ.injective_differential hs ?_⟩
    have h2 : HasDerivAt (fun θ => κ (Φ' θ t))
        (κ.differential (c t) (sideVelocity S Φ t) + β t • ν) 0 := by
      refine ((h.hasDerivAt_sideVelocity htP hs).add
        (((hasDerivAt_id (0 : ℝ)).mul_const (β t)).smul_const ν)).congr_of_eventuallyEq ?_
        |>.congr_deriv (by simp)
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hρ') hρ'] with θ hθ
      exact (hchart θ hθ t htP hb).2.2
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun θ => Φ' θ t) 0 :=
      ((hsmooth (0, t) ⟨⟨neg_lt_zero.2 hρ', hρ'⟩, htP⟩).comp (f := fun θ => (θ, t)) 0
        (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const) (s := Ioo (-ρ') ρ')
        fun θ hθ => ⟨hθ, htP⟩).contMDiffAt (Ioo_mem_nhds (neg_lt_zero.2 hρ') hρ')
        |>.mdifferentiableAt (by simp)
    have hd := (κ.hasMFDerivAt (x := Φ' 0 t) (by rwa [hzero htP])).comp 0 hg.hasMFDerivAt
    have hd' : HasFDerivAt (fun θ => κ (Φ' θ t)) (_ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 hd
    rw [map_add, map_smul, show κ.differential (c t) u = ν from hu]
    have e := h2.unique hd'.hasDerivAt
    rw [hzero htP] at e
    exact e.symm
  have hfin : ∀ t ∈ innerDomain a, (β t ≠ 0 ∨
      IsPositiveFrame (c t) (curveVelocityWithin S a c t) (sideVelocity S Φ t)) →
      IsPositiveFrame (c t) (curveVelocityWithin S a c t) (sideVelocity S Φ' t) := by
    intro t ht hor
    by_cases hb : β t = 0
    · rw [(hside t ht).1 hb]
      exact hor.resolve_left fun h => h hb
    · obtain ⟨u, hu, he⟩ := (hside t ht).2 hb
      rw [he]
      exact isPositiveFrame_add_smul ((hβ0 t (innerDomain_subset _ ht)).lt_of_ne' hb)
        (h.not_negative t ht) hu
  refine ⟨ρ', Φ', ⟨hρ', hsmooth, hzero, fun ha θ t => ?_, fun ha θ b => ?_, fun t ht => ?_⟩,
    min_le_left _ _, fun θ t hb => by simp [Φ', hb],
    fun θ hθ t ht hb => hchart θ hθ t (hIcc ht) hb, hfin⟩
  · simp only [Φ', F, hβp ha t, h.periodic ha θ t]
  · simp [Φ', hβe ha b, h.ends ha θ b]
  · by_cases hb : β t = 0
    · rw [(hside t ht).1 hb]
      exact h.not_negative t ht
    · exact not_isPositiveFrame_swap (hfin t ht (.inl hb))

end IsPushFamily

/-! ### Bumps -/

/-- A bump about a parameter, read modulo one. -/
def pushBump (t₀ d t : ℝ) : ℝ :=
  smoothTransition (1 - sin (π * (t - t₀)) ^ 2 / (4 * d ^ 2))

lemma contDiff_pushBump (t₀ d : ℝ) : ContDiff ℝ ∞ (pushBump t₀ d) :=
  smoothTransition.contDiff.comp (contDiff_const.sub
    (((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2
      ).div_const _))

lemma periodic_pushBump (t₀ d : ℝ) : Function.Periodic (pushBump t₀ d) 1 := fun t => by
  rw [pushBump, pushBump, show π * (t + 1 - t₀) = π * (t - t₀) + π by ring, sin_add_pi, neg_sq]

@[simp] lemma pushBump_self (t₀ d : ℝ) : pushBump t₀ d t₀ = 1 := by simp [pushBump]

/-- The bump lives in the translates of an interval about its parameter. -/
lemma exists_int_of_mem_tsupport_pushBump {t₀ d t : ℝ} (hd : 0 < d)
    (ht : t ∈ tsupport (pushBump t₀ d)) : ∃ k : ℤ, |t - t₀ - k| ≤ d := by
  have hsub : tsupport (pushBump t₀ d) ⊆ {u | sin (π * (u - t₀)) ^ 2 ≤ 4 * d ^ 2} := by
    refine closure_minimal (fun u hu => ?_) (isClosed_le (by fun_prop) continuous_const)
    by_contra h
    exact hu (smoothTransition.zero_of_nonpos
      (sub_nonpos.2 ((one_le_div (by positivity)).2 (not_le.1 h).le)))
  refine ⟨round (t - t₀), ?_⟩
  set u := t - t₀ - round (t - t₀) with hu
  have hu2 : |u| ≤ 1 / 2 := abs_sub_round (t - t₀)
  have hsq : sin (π * u) ^ 2 = sin (π * (t - t₀)) ^ 2 := by
    rw [show π * u = π * (t - t₀) - round (t - t₀) * π by rw [hu]; ring, sin_sub_int_mul_pi,
      mul_pow, ← sq_abs ((-1 : ℝ) ^ (round (t - t₀))), abs_neg_one_zpow, one_pow, one_mul]
  have hj : 2 * |u| ≤ |sin (π * u)| := by
    have := mul_abs_le_abs_sin (x := π * u)
      (by rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos])
    rw [abs_mul, abs_of_pos pi_pos, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at this
    exact this
  have h : sin (π * u) ^ 2 ≤ (2 * d) ^ 2 := by
    rw [hsq, mul_pow]
    norm_num
    exact hsub ht
  have := abs_le_of_sq_le_sq h (by positivity)
  linarith

/-! ### Existence -/

/-- Two vectors of the plane with non-zero determinant are independent. -/
lemma linearIndependent_of_frameDet {v w : EuclideanSpace ℝ (Fin 2)} (h : frameDet v w ≠ 0) :
    LinearIndependent ℝ ![v, w] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hab
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hab
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
  constructor
  · refine mul_right_cancel₀ h ?_
    simp only [frameDet, zero_mul]
    linear_combination w 1 * h0 - w 0 * h1
  · refine mul_right_cancel₀ h ?_
    simp only [frameDet, zero_mul]
    linear_combination v 0 * h1 - v 1 * h0

/-- The velocity of a curve read in the chart at its point. -/
lemma chartCoords_differential_self (x : S.carrier) (v : EuclideanSpace ℝ (Fin 2)) :
    (chartCoords x).differential x v = v := by
  rw [chartCoords_differential (mem_chartCoords_source x),
    tangentCoordChange_self (mem_extChartAt_source x)]

/-- A direction of a chart that is positively transverse to a curve near a parameter. -/
lemma eventually_isPositiveFrame {a : Bool} {c : ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a)) {t₀ s : ℝ}
    {ν : EuclideanSpace ℝ (Fin 2)} (ht₀ : t₀ ∈ paramDomain a)
    (hs : ∀ᶠ y in 𝓝 (c t₀), y ∈ (chartCoords (c t₀)).source ∧ ∀ v w, IsPositiveFrame y v w ↔
      0 < s * frameDet ((chartCoords (c t₀)).differential y v)
        ((chartCoords (c t₀)).differential y w))
    (hν : 0 < s * frameDet (curveVelocityWithin S a c t₀) ν) :
    ∀ᶠ t in 𝓝[paramDomain a] t₀, c t ∈ (chartCoords (c t₀)).source ∧ ∀ u,
      (chartCoords (c t₀)).differential (c t) u = ν →
        IsPositiveFrame (c t) (curveVelocityWithin S a c t) u := by
  have hv := continuousWithinAt_differential_velocity hc (chartCoords (c t₀)) ht₀
    (mem_chartCoords_source _)
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin 2) => s * frameDet v ν := by
    unfold frameDet; fun_prop
  filter_upwards [(hc.continuousOn _ ht₀).eventually hs,
    (hcont.continuousAt.comp_continuousWithinAt hv).eventually
      (lt_mem_nhds (a := 0) (by simpa [chartCoords_differential_self] using hν))] with t ht ht'
  refine ⟨ht.1, fun u hu => (ht.2 _ _).2 ?_⟩
  rw [hu]
  exact ht'

namespace IsPushFamily

variable {a : Bool} {c : ℝ → S.carrier}

/-- A push at an end of an arc along which nothing has moved yet. -/
lemma exists_end_push {ρ : ℝ} {Φ : ℝ → ℝ → S.carrier} (h : IsPushFamily a c ρ Φ) (ha : a = true)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    (hv : ∀ t ∈ paramDomain a, curveVelocityWithin S a c t ≠ 0) (b : Bool)
    (hend : (𝓡∂ 2).IsBoundaryPoint (c (endParam b)) → endVelocity S c b 0 ≠ 0)
    (hfree : ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam b| ≤ 1 / 3 → Φ θ t = c t) :
    ∃ ρ' Φ', IsPushFamily a c ρ' Φ' ∧ ρ' ≤ ρ ∧
      (∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, 1 / 3 < |t - endParam b| → Φ' θ t = Φ θ t) ∧
      (∀ t ∈ innerDomain a,
        IsPositiveFrame (c t) (curveVelocityWithin S a c t) (sideVelocity S Φ t) →
          IsPositiveFrame (c t) (curveVelocityWithin S a c t) (sideVelocity S Φ' t)) ∧
      ∃ ν : EuclideanSpace ℝ (Fin 2), ∃ r > (0 : ℝ), r ≤ 1 / 6 ∧
        LinearIndependent ℝ ![endVelocity S c b, ν] ∧
        ((𝓡∂ 2).IsBoundaryPoint (c (endParam b)) → ν 0 = 0) ∧
        (∀ t ∈ innerDomain a, |t - endParam b| < 2 * r →
          IsPositiveFrame (c t) (curveVelocityWithin S a c t) (sideVelocity S Φ' t)) ∧
        ∀ θ ∈ Ioo (-ρ') ρ', ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam b| ≤ r →
          c t ∈ (chartCoords (c (endParam b))).source ∧
            Φ' θ t ∈ (chartCoords (c (endParam b))).source ∧
            chartCoords (c (endParam b)) (Φ' θ t) =
              chartCoords (c (endParam b)) (c t) + (θ * |t - endParam b|) • ν := by
  subst ha
  set e := endParam b
  set κ := chartCoords (c e)
  have heP : e ∈ paramDomain true := endParam_mem_paramDomain b
  set v := curveVelocityWithin S true c e
  have hv0 : v ≠ 0 := hv e heP
  obtain ⟨s, hs0, hs⟩ := exists_frame_sign (c e)
  have hint : ¬(𝓡∂ 2).IsBoundaryPoint (c e) → 0 < κ (c e) 0 := fun hb =>
    (isInteriorPoint_iff_chartCoords (mem_chartCoords_source _)).1
      (((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (c e)).resolve_right hb)
  obtain ⟨ν, hν, hνb⟩ : ∃ ν : EuclideanSpace ℝ (Fin 2), 0 < s * frameDet v ν ∧
      ((𝓡∂ 2).IsBoundaryPoint (c e) → ν 0 = 0) := by
    by_cases hb : (𝓡∂ 2).IsBoundaryPoint (c e)
    · refine ⟨!₂[0, s * v 0], ?_, fun _ => by simp⟩
      have : v 0 ≠ 0 := fun h0 => hend hb (by
        simp [endVelocity]
        exact .inr h0)
      simp only [frameDet, Matrix.cons_val_one, Matrix.cons_val_zero]
      nlinarith [mul_self_pos.2 (mul_ne_zero hs0 this)]
    · refine ⟨!₂[-(s * v 1), s * v 0], ?_, fun h => absurd h hb⟩
      have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra! hh
        exact hv0 (by ext i; fin_cases i <;> simp [hh.1, hh.2])
      simp only [frameDet, Matrix.cons_val_one, Matrix.cons_val_zero]
      rcases this with h' | h'
      · nlinarith [mul_self_pos.2 (mul_ne_zero hs0 h'), mul_self_nonneg (s * v 1)]
      · nlinarith [mul_self_pos.2 (mul_ne_zero hs0 h'), mul_self_nonneg (s * v 0)]
  have hli : LinearIndependent ℝ ![endVelocity S c b, ν] := by
    refine linearIndependent_of_frameDet ?_
    have hd : frameDet v ν ≠ 0 := fun h0 => by simp [h0] at hν
    cases b
    · simpa [endVelocity, v, e] using hd
    · simp only [endVelocity, frameDet, Bool.cond_true, PiLp.smul_apply, smul_eq_mul]
      simp only [frameDet, v, e] at hd
      exact fun h0 => hd (by linarith)
  have hside : ∀ᶠ t in 𝓝[paramDomain true] e, ν 0 = 0 ∨ 0 < κ (c t) 0 := by
    by_cases hb : (𝓡∂ 2).IsBoundaryPoint (c e)
    · exact .of_forall fun t => .inl (hνb hb)
    · exact (((PiLp.continuous_apply 2 _ (0 : Fin 2)).continuousAt.comp
        (κ.contMDiffOn_toFun.continuousOn.continuousAt (κ.open_source.mem_nhds
          (mem_chartCoords_source _)))).comp_continuousWithinAt
        (hc.continuousOn e heP) |>.eventually (lt_mem_nhds (hint hb))).mono fun t ht => .inr ht
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((eventually_isPositiveFrame hc heP hs hν).and hside)
  set r := min (δ / 4) (1 / 6)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr6 : r ≤ 1 / 6 := min_le_right _ _
  set w : ℝ → ℝ := fun t => bif b then 1 - t else t
  set β : ℝ → ℝ := fun t => w t * smoothTransition (2 - w t / r) with hβdef
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, w t = |t - e| := fun t ht => by
    cases b
    · simp [w, e, endParam, abs_of_nonneg ht.1]
    · simp [w, e, endParam, abs_of_nonpos (sub_nonpos.2 ht.2)]
  have hwc : ContDiff ℝ ∞ w := by
    cases b
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  have hnz : ∀ t, β t ≠ 0 → w t ≤ 2 * r := fun t ht => by
    by_contra h'
    exact ht (by simp [β, smoothTransition.zero_of_nonpos
      (show 2 - w t / r ≤ 0 by rw [sub_nonpos, le_div_iff₀ hr]; linarith)])
  have hsupp : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ tsupport β → |t - e| ≤ 2 * r := fun t ht hts =>
    hw t ht ▸ closure_minimal (fun u hu => hnz u hu) (isClosed_le hwc.continuous continuous_const)
      hts
  have hnear : ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ 2 * r → t ∈ Metric.ball e δ ∩ paramDomain true :=
    fun t ht hle => ⟨by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith [min_le_left (δ / 4) (1 / 6)], ht⟩
  have hend0 : ∀ b', β (endParam b') = 0 := fun b' => by
    by_contra h'
    have := hnz _ h'
    cases b <;> cases b' <;> simp [β, w, endParam] at h' this ⊢ <;> linarith
  obtain ⟨ρ', Φ', hF, hρ, hoff, hch, hfr⟩ := h.exists_push (x := c e) (β := β) (ν := ν)
    (hwc.mul (smoothTransition.contDiff.comp (contDiff_const.sub (hwc.div_const _))))
    (fun h => absurd h (by decide)) (fun _ => hend0)
    (fun t ht => mul_nonneg (by rw [hw t ht]; exact abs_nonneg _) (smoothTransition.nonneg _))
    (fun t ht hts => ⟨(hball (hnear t ht (hsupp t ht hts))).1.1,
      (hball (hnear t ht (hsupp t ht hts))).2⟩)
    (fun t ht hb => (hball (hnear t (innerDomain_subset _ ht)
      (hsupp t (innerDomain_subset _ ht) (subset_tsupport β hb)))).1)
  have hβr : ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ r → β t = |t - e| := fun t ht hle => by
    simp only [β, hw t ht]
    rw [smoothTransition.one_of_one_le (by rw [le_sub_comm]; norm_num; exact (div_le_one hr).2 hle),
      mul_one]
  refine ⟨ρ', Φ', hF, hρ, fun θ t ht hlt => hoff θ t ?_, fun t ht hp => hfr t ht (.inr hp),
    ν, r, hr, hr6, hli, hνb, fun t ht hlt => hfr t ht (.inl ?_), fun θ hθ t ht hle => ?_⟩
  · by_contra h'
    linarith [hsupp t ht (subset_tsupport β h')]
  · have htI : t ∈ Icc (0 : ℝ) 1 := innerDomain_subset _ ht
    refine mul_ne_zero ?_ (smoothTransition.pos_of_pos ?_).ne'
    · rw [hw t htI]
      exact abs_ne_zero.2 (sub_ne_zero.2 fun h' => by
        have : t ∈ Ioo (0 : ℝ) 1 := ht
        rw [h'] at this
        cases b <;> simp [e, endParam] at this)
    · rw [hw t htI, sub_pos, div_lt_iff₀ hr]
      exact hlt
  · have hcs := (hball (hnear t ht (by linarith))).1.1
    refine ⟨hcs, ?_⟩
    by_cases hb : β t = 0
    · have h0 : |t - e| = 0 := (hβr t ht hle).symm.trans hb
      rw [hoff θ t hb, hfree θ t ht (by linarith), h0]
      exact ⟨hcs, by simp⟩
    · obtain ⟨-, h2, h3⟩ := hch θ hθ t ht hb
      rw [hfree θ t ht (by linarith), hβr t ht hle] at h3
      exact ⟨h2, h3⟩

/-- Finitely many pushes make the family positive on a compact set of inner parameters, without
changing it near the ends. -/
lemma exists_push_compact (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    (hp : a = false → Function.Periodic c 1)
    (hv : ∀ t ∈ paramDomain a, curveVelocityWithin S a c t ≠ 0)
    (hint : ∀ t ∈ innerDomain a, (𝓡∂ 2).IsInteriorPoint (c t)) {K : Set ℝ} (hK : IsCompact K)
    (hKi : K ⊆ innerDomain a) {δ : ℝ} (hδ : 0 < δ) (hKδ : a = true → K ⊆ Icc δ (1 - δ))
    {ρ : ℝ} {Φ : ℝ → ℝ → S.carrier} (h : IsPushFamily a c ρ Φ) :
    ∃ ρ' Φ', IsPushFamily a c ρ' Φ' ∧ ρ' ≤ ρ ∧
      (∀ t ∈ innerDomain a, (t ∈ K ∨
        IsPositiveFrame (c t) (curveVelocityWithin S a c t) (sideVelocity S Φ t)) →
        IsPositiveFrame (c t) (curveVelocityWithin S a c t) (sideVelocity S Φ' t)) ∧
      (a = true → ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ / 2 ∨ 1 - δ / 2 ≤ t → Φ' θ t = Φ θ t) := by
  refine hK.induction_on (p := fun A => ∀ {ρ : ℝ} {Φ : ℝ → ℝ → S.carrier}, IsPushFamily a c ρ Φ →
    ∃ ρ' Φ', IsPushFamily a c ρ' Φ' ∧ ρ' ≤ ρ ∧
      (∀ t ∈ innerDomain a, (t ∈ A ∨
        IsPositiveFrame (c t) (curveVelocityWithin S a c t) (sideVelocity S Φ t)) →
        IsPositiveFrame (c t) (curveVelocityWithin S a c t) (sideVelocity S Φ' t)) ∧
      (a = true → ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ / 2 ∨ 1 - δ / 2 ≤ t → Φ' θ t = Φ θ t))
    ?_ ?_ ?_ ?_ h
  · exact fun {ρ} {Φ} h => ⟨ρ, Φ, h, le_rfl, fun t _ ht => ht.resolve_left id, fun _ _ _ _ _ => rfl⟩
  · intro A B hAB hB ρ Φ h
    obtain ⟨ρ', Φ', h₁, h₂, h₃, h₄⟩ := hB h
    exact ⟨ρ', Φ', h₁, h₂, fun t ht ht' => h₃ t ht (ht'.imp_left (@hAB t)), h₄⟩
  · intro A B hA hB ρ Φ h
    obtain ⟨ρ₁, Φ₁, h₁, l₁, p₁, e₁⟩ := hA h
    obtain ⟨ρ₂, Φ₂, h₂, l₂, p₂, e₂⟩ := hB h₁
    refine ⟨ρ₂, Φ₂, h₂, l₂.trans l₁, fun t ht ht' => p₂ t ht ?_, fun ha θ t hI ht =>
      (e₂ ha θ t hI ht).trans (e₁ ha θ t hI ht)⟩
    rcases ht' with (hA | hB) | hp
    · exact .inr (p₁ t ht (.inl hA))
    · exact .inl hB
    · exact .inr (p₁ t ht (.inr hp))
  · intro t₀ ht₀
    have hti := hKi ht₀
    have htP := innerDomain_subset _ hti
    set κ := chartCoords (c t₀)
    set v := curveVelocityWithin S a c t₀
    obtain ⟨s, hs0, hs⟩ := exists_frame_sign (c t₀)
    set ν : EuclideanSpace ℝ (Fin 2) := !₂[-(s * v 1), s * v 0]
    have hν : 0 < s * frameDet v ν := by
      have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra! hh
        exact hv t₀ htP (by
          ext i
          fin_cases i
          exacts [hh.1, hh.2])
      simp only [ν, frameDet, Matrix.cons_val_one, Matrix.cons_val_zero]
      rcases this with h' | h'
      · nlinarith [mul_self_pos.2 (mul_ne_zero hs0 h'), mul_self_nonneg (s * v 1)]
      · nlinarith [mul_self_pos.2 (mul_ne_zero hs0 h'), mul_self_nonneg (s * v 0)]
    have hpos : ∀ᶠ t in 𝓝 t₀, t ∈ innerDomain a ∧ (c t ∈ κ.source ∧ ∀ u,
        κ.differential (c t) u = ν → IsPositiveFrame (c t) (curveVelocityWithin S a c t) u) ∧
        0 < κ (c t) 0 := by
      have hn : paramDomain a ∈ 𝓝 t₀ :=
        mem_of_superset ((isOpen_innerDomain a).mem_nhds hti) (innerDomain_subset a)
      have he := eventually_isPositiveFrame hc htP hs hν
      rw [nhdsWithin_eq_nhds.2 hn] at he
      filter_upwards [(isOpen_innerDomain a).mem_nhds hti, he] with t ht ht'
      exact ⟨ht, ht', (isInteriorPoint_iff_chartCoords ht'.1).1 (hint t ht)⟩
    obtain ⟨d₀, hd₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpos
    set d := min (d₀ / 2) (δ / 3)
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    have hshift : ∀ t ∈ paramDomain a, t ∈ tsupport (pushBump t₀ d) →
        ∃ k : ℤ, |t - t₀ - k| ≤ d ∧ (a = true → k = 0) := by
      intro t ht hts
      obtain ⟨k, hk⟩ := exists_int_of_mem_tsupport_pushBump hd hts
      refine ⟨k, hk, fun ha => ?_⟩
      subst ha
      have h1 := abs_le.1 hk
      have h2 := hKδ rfl ht₀
      have h3 : t ∈ Icc (0 : ℝ) 1 := ht
      have l1 : (-1 : ℝ) < k := by linarith [h2.2, h3.1, min_le_right (d₀ / 2) (δ / 3)]
      have l2 : (k : ℝ) < 1 := by linarith [h2.1, h3.2, min_le_right (d₀ / 2) (δ / 3)]
      have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast l1, by exact_mod_cast l2⟩
      omega
    have hgood : ∀ t ∈ paramDomain a, t ∈ tsupport (pushBump t₀ d) →
        (c t ∈ κ.source ∧ ∀ u,
          κ.differential (c t) u = ν → IsPositiveFrame (c t) (curveVelocityWithin S a c t) u) ∧
        0 < κ (c t) 0 := by
      intro t ht hts
      obtain ⟨k, hk, hka⟩ := hshift t ht hts
      have hb := hball (t - k) (by
        rw [Metric.mem_ball, Real.dist_eq, show t - k - t₀ = t - t₀ - k by ring]
        linarith [min_le_left (d₀ / 2) (δ / 3)])
      rcases ha : a with _ | _
      · subst ha
        have e1 : c t = c (t - k) := by simpa using ((hp rfl).sub_int_mul_eq (n := k) (x := t)).symm
        have e2 : curveVelocityWithin S false c t = curveVelocityWithin S false c (t - k) := by
          simpa using curveVelocityWithin_add_intCast hc (hp rfl) (t - k) k
        rw [e1, e2]
        exact hb.2
      · subst ha
        simpa [hka rfl] using hb.2
    refine ⟨{t | pushBump t₀ d t ≠ 0}, mem_nhdsWithin_of_mem_nhds
      ((contDiff_pushBump t₀ d).continuous.continuousAt.eventually_ne (by simp)), ?_⟩
    intro ρ Φ h
    have hzero : a = true → ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ / 2 ∨ 1 - δ / 2 ≤ t →
        pushBump t₀ d t = 0 := by
      intro ha t ht hor
      by_contra h'
      subst ha
      obtain ⟨k, hk, hk0⟩ := hshift t ht (subset_tsupport _ h')
      rw [hk0 rfl, Int.cast_zero, sub_zero] at hk
      have := hKδ rfl ht₀
      rcases hor with hor | hor <;>
        linarith [abs_le.1 hk, this.1, this.2, min_le_right (d₀ / 2) (δ / 3)]
    obtain ⟨ρ', Φ', hF, hρ, hoff, -, hfr⟩ := h.exists_push (x := c t₀)
      (β := pushBump t₀ d) (ν := ν) (contDiff_pushBump t₀ d) (fun _ => periodic_pushBump t₀ d)
      (fun ha b => hzero ha _ (endParam_mem_paramDomain b)
        (by
          cases b
          · exact .inl (by simp [endParam]; linarith)
          · exact .inr (by simp [endParam]; linarith)))
      (fun t _ => smoothTransition.nonneg _)
      (fun t ht hts => have hg := hgood t (by cases a <;> simp [paramDomain, ht]) hts
        ⟨hg.1.1, .inr hg.2⟩)
      (fun t ht hb => (hgood t (innerDomain_subset _ ht) (subset_tsupport _ hb)).1)
    exact ⟨ρ', Φ', hF, hρ, fun t ht ht' => hfr t ht ht',
      fun ha θ t hI ht => hoff θ t (hzero ha t hI ht)⟩

end IsPushFamily

/-- A regular curve is the start of a family that leaves it transversely at every inner parameter
and is linear in a chart near each end of an arc. -/
theorem exists_pushFamily {a : Bool} {c : ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    (hp : a = false → Function.Periodic c 1)
    (hv : ∀ t ∈ paramDomain a, curveVelocityWithin S a c t ≠ 0)
    (hint : ∀ t ∈ innerDomain a, (𝓡∂ 2).IsInteriorPoint (c t))
    (hend : a = true → ∀ b, (𝓡∂ 2).IsBoundaryPoint (c (endParam b)) →
      endVelocity S c b 0 ≠ 0) :
    ∃ ρ Φ, IsPushFamily a c ρ Φ ∧
      (∀ t ∈ innerDomain a,
        LinearIndependent ℝ ![curveVelocityWithin S a c t, sideVelocity S Φ t]) ∧
      (a = true → ∀ b, ∃ ν : EuclideanSpace ℝ (Fin 2), ∃ r > (0 : ℝ),
        LinearIndependent ℝ ![endVelocity S c b, ν] ∧
        ((𝓡∂ 2).IsBoundaryPoint (c (endParam b)) → ν 0 = 0) ∧
        ∀ θ ∈ Ioo (-ρ) ρ, ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam b| ≤ r →
          c t ∈ (chartCoords (c (endParam b))).source ∧
            Φ θ t ∈ (chartCoords (c (endParam b))).source ∧
            chartCoords (c (endParam b)) (Φ θ t) =
              chartCoords (c (endParam b)) (c t) + (θ * |t - endParam b|) • ν) := by
  cases a with
  | false =>
    obtain ⟨ρ, Φ, h, -, hpos, -⟩ := IsPushFamily.exists_push_compact hc hp hv hint
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (fun _ _ => trivial) one_pos (by simp)
      (IsPushFamily.const hc hp)
    refine ⟨ρ, Φ, h, fun t _ => linearIndependent_of_isPositiveFrame (x := c t) ?_, by simp⟩
    set k : ℤ := -⌊t⌋
    have hk := hpos (t + k) trivial (.inl ⟨by push_cast [k]; linarith [Int.floor_le t],
      by push_cast [k]; linarith [Int.lt_floor_add_one t]⟩)
    rw [curveVelocityWithin_add_intCast hc (hp rfl), h.sideVelocity_add_intCast rfl,
      show c (t + k) = c t by simpa using (hp rfl).int_mul k t] at hk
    exact hk
  | true =>
    obtain ⟨ρ₁, Φ₁, h₁, -, hoff₁, -, ν₀, r₀, hr₀, hr₀', hli₀, hb₀, hpos₀, hform₀⟩ :=
      (IsPushFamily.const hc hp).exists_end_push rfl hc hv false (hend rfl false)
        fun _ _ _ _ => rfl
    obtain ⟨ρ₂, Φ₂, h₂, hρ₂, hoff₂, hkeep₂, ν₁, r₁, hr₁, hr₁', hli₁, hb₁, hpos₁, hform₁⟩ :=
      h₁.exists_end_push rfl hc hv true (hend rfl true) fun θ t ht hle => hoff₁ θ t ht (by
        simp only [endParam, Bool.cond_true, Bool.cond_false, sub_zero] at hle ⊢
        rw [abs_of_nonneg ht.1]
        linarith [abs_le.1 hle])
    set δ := min r₀ r₁
    have hδ : 0 < δ := lt_min hr₀ hr₁
    obtain ⟨ρ, Φ, h, hρ, hpos, heq⟩ := IsPushFamily.exists_push_compact hc hp hv hint
      (isCompact_Icc (a := δ) (b := 1 - δ))
      (fun t ht => ⟨hδ.trans_le ht.1, by linarith [ht.2]⟩) hδ (fun _ => subset_rfl) h₂
    refine ⟨ρ, Φ, h, fun t ht => linearIndependent_of_isPositiveFrame (hpos t ht ?_), fun _ b => ?_⟩
    · by_cases ht' : t ∈ Icc δ (1 - δ)
      · exact .inl ht'
      right
      have hI : t ∈ Ioo (0 : ℝ) 1 := ht
      rcases not_and_or.1 ht' with h' | h'
      · refine hkeep₂ t ht (hpos₀ t ht ?_)
        simp only [endParam, Bool.cond_false, sub_zero, abs_of_pos hI.1]
        linarith [not_le.1 h', min_le_left r₀ r₁]
      · refine hpos₁ t ht ?_
        simp only [endParam, Bool.cond_true, abs_of_neg (sub_neg.2 hI.2)]
        linarith [not_le.1 h', min_le_right r₀ r₁]
    cases b
    · refine ⟨ν₀, δ / 2, half_pos hδ, hli₀, hb₀, fun θ hθ t ht hle => ?_⟩
      have hle' : t ≤ δ / 2 := by simpa [endParam, abs_of_nonneg ht.1] using hle
      have hθ₁ : θ ∈ Ioo (-ρ₁) ρ₁ := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [heq rfl θ t ht (.inl hle'), hoff₂ θ t ht (by
        simp only [endParam, Bool.cond_true]
        linarith [neg_abs_le (t - 1), min_le_left r₀ r₁])]
      exact hform₀ θ hθ₁ t ht (by linarith [min_le_left r₀ r₁])
    · refine ⟨ν₁, δ / 2, half_pos hδ, hli₁, hb₁, fun θ hθ t ht hle => ?_⟩
      have hle' : 1 - δ / 2 ≤ t := by
        simp only [endParam, Bool.cond_true] at hle
        linarith [abs_le.1 hle]
      rw [heq rfl θ t ht (.inr hle')]
      exact hform₁ θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ t ht
        (by linarith [min_le_right r₀ r₁])

end Canon.MarkedSurface

end
