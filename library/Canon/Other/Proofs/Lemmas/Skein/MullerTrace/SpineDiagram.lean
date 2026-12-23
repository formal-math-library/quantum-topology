import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.QuadRadii
import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Crossing

/-!
# Diagrams on the spine of a quadrilateral

Arcs of the disc which run along the axes near their ends, such as the two diameters and the two
smoothings of their crossing, become through the spine map of a smooth quadrilateral curve
diagrams on the surface, and each curve is arc homotopic to its image under the chart.

## Main definitions

* `Canon.discSurface.IsSpineArc`
* `Canon.IdealTriangulation.IsSmoothQuad.spineDiagram`

## Main results

* `Canon.IdealTriangulation.IsSmoothQuad.isArcHomotopic_spine`
* `Canon.IdealTriangulation.IsSmoothQuad.isArcHomotopic_of_sameEnds`
-/

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

open MarkedSurface IdealTriangulation

namespace discSurface

open SmoothDisc

/-- The signed distance from the middle of the parameter interval towards the end `b`, scaled to
one at that end. -/
def endDepth (b : Bool) (t : ℝ) : ℝ := bif b then 2 * t - 1 else 1 - 2 * t

lemma endDepth_endParam (b : Bool) : endDepth b (endParam b) = 1 := by
  cases b <;> norm_num [endDepth, endParam]

lemma contDiff_endDepth (b : Bool) : ContDiff ℝ ∞ (endDepth b) := by
  cases b
  · exact contDiff_const.sub (contDiff_const.mul contDiff_id)
  · exact (contDiff_const.mul contDiff_id).sub contDiff_const

lemma exists_endDepth_eq (t : ℝ) : ∃ b, endDepth b t = |2 * t - 1| := by
  rcases le_total 0 (2 * t - 1) with h | h
  · exact ⟨true, (abs_of_nonneg h).symm⟩
  · exact ⟨false, by simp only [endDepth, cond_false]; rw [abs_of_nonpos h]; ring⟩

/-- The half axes at which a plane arc ends and along which it runs near them; elsewhere it stays
in the disc of radius `9 / 10`. -/
structure IsSpineArc (c : ℝ → EuclideanSpace ℝ (Fin 2)) (k : Bool → Fin 4) : Prop where
  isPlaneArc : IsPlaneArc cardinalPoints c
  axis : ∀ b t, 1 / 2 < endDepth b t → c t = endDepth b t • spineDir (k b)
  middle : ∀ t, |2 * t - 1| ≤ 1 / 2 → ‖c t‖ < 9 / 10

namespace IsSpineArc

variable {c : ℝ → EuclideanSpace ℝ (Fin 2)} {k : Bool → Fin 4} (hc : IsSpineArc c k)
include hc

lemma norm_lt {t : ℝ} (ht : |2 * t - 1| < 9 / 10) : ‖c t‖ < 9 / 10 := by
  rcases le_or_gt |2 * t - 1| (1 / 2) with h | h
  · exact hc.middle t h
  · obtain ⟨b, hb⟩ := exists_endDepth_eq t
    rwa [hc.axis b t (hb ▸ h), norm_smul_spineDir (by linarith), hb]

/-- Inside the arc, outside the small disc one is on a half axis. -/
lemma exists_axis {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : 9 / 10 ≤ ‖c t‖) :
    ∃ b, endDepth b t ∈ Ico (9 / 10 : ℝ) 1 ∧ c t = endDepth b t • spineDir (k b) := by
  obtain ⟨b, hb⟩ := exists_endDepth_eq t
  have h' : 9 / 10 ≤ |2 * t - 1| := not_lt.1 fun h' => (hc.norm_lt h').not_ge h
  refine ⟨b, ⟨hb ▸ h', ?_⟩, hc.axis b t (by linarith)⟩
  cases b <;> simp only [endDepth, cond_true, cond_false] <;> linarith [ht.1, ht.2]

lemma mem_spineSet {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : c t ∈ spineSet := by
  by_cases h : ‖c t‖ ≤ 9 / 10
  · exact .inl (mem_closedBall_zero_iff.2 h)
  obtain ⟨b, hb, he⟩ := hc.exists_axis ht (not_le.1 h).le
  refine .inr ⟨k b, endDepth b t, ⟨?_, hb.2⟩, he⟩
  rw [he, norm_smul_spineDir (by linarith [hb.1])] at h
  exact not_le.1 h

lemma norm_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖c t‖ ≤ 1 := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
  · exact (hc.isPlaneArc.end_norm false).le
  · exact (hc.isPlaneArc.end_norm true).le
  · exact (hc.isPlaneArc.inner_norm t h).le

end IsSpineArc

lemma isSpineArc_hLine : IsSpineArc hLine fun b => bif b then 0 else 2 where
  isPlaneArc := isPlaneArc_hLine
  axis b t _ := by
    cases b <;> refine plane_ext ?_ ?_ <;> simp [hLine, endDepth]
  middle t ht := by
    rw [← abs_of_nonneg (norm_nonneg (hLine t)), ← sq_lt_sq₀ (abs_nonneg _) (by norm_num),
      sq_abs, norm_sq_plane]
    simp only [hLine, planePoint_zero, planePoint_one]
    nlinarith [abs_le.1 ht]

lemma isSpineArc_vLine : IsSpineArc vLine fun b => bif b then 1 else 3 where
  isPlaneArc := isPlaneArc_vLine
  axis b t _ := by
    cases b <;> refine plane_ext ?_ ?_ <;> simp [vLine, endDepth]
  middle t ht := by
    rw [← abs_of_nonneg (norm_nonneg (vLine t)), ← sq_lt_sq₀ (abs_nonneg _) (by norm_num),
      sq_abs, norm_sq_plane]
    simp only [vLine, planePoint_zero, planePoint_one]
    nlinarith [abs_le.1 ht]

/-- The half axes at the ends of a smoothed arc. -/
def smoothEnd (η ε : ℝ) (b : Bool) : Fin 4 :=
  if 0 < ε * (bif b then 1 else -1) then bif b then 0 else 2
  else if 0 < η * (bif b then 1 else -1) then 1 else 3

lemma isSpineArc_smoothArc {η ε : ℝ} (hη : η = 1 ∨ η = -1) (hε : ε = 1 ∨ ε = -1) :
    IsSpineArc (smoothArc η ε) (smoothEnd η ε) where
  isPlaneArc := isPlaneArc_smoothArc hη hε
  axis b t ht := by
    have hη' : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
    have hε' : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hu : 1 / 4 < (2 * t - 1) ^ 2 := by
      cases b <;> simp only [endDepth, cond_true, cond_false] at ht <;> nlinarith
    rw [smoothArc, discArc_eq_axisPoint hη' hε' hu, axisPoint]
    cases b <;> simp only [endDepth, cond_true, cond_false] at ht ⊢ <;>
      rcases hη with rfl | rfl <;> rcases hε with rfl | rfl <;>
      (split_ifs with h₁ <;> first
        | (exfalso; linarith)
        | (refine plane_ext ?_ ?_ <;> norm_num [smoothEnd]))
  middle t ht := by
    have hη' : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
    have hε' : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    set u := 2 * t - 1 with hu
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 ht]
    set s := stretch u
    have hs : s ^ 2 ≤ 1 / 3 := by
      rw [stretch_sq (by linarith), div_le_iff₀ (by linarith)]
      linarith
    set v := modelArc η ε s
    have hv : v 0 ^ 2 + v 1 ^ 2 = s ^ 2 + 2 * Skein.bend (s ^ 2) := by
      have h1 : v 0 + η * v 1 = s := modelArc_sum hη' s
      have h2 : v 0 - η * v 1 = ε * Skein.smoothingWidth s := modelArc_diff hη' s
      linear_combination (v 0 + η * v 1 + s) / 2 * h1 +
        (v 0 - η * v 1 + ε * Skein.smoothingWidth s) / 2 * h2 +
        Skein.smoothingWidth s ^ 2 / 2 * hε' + (1 / 2) * Skein.sq_smoothingWidth s -
        v 1 ^ 2 * hη'
    have hN : 1 + v 0 ^ 2 + v 1 ^ 2 ≤ 3 / 2 := by linarith [Skein.bend_le (s ^ 2)]
    have hc : smoothArc η ε t = compress v := if_pos (by linarith)
    have hC := one_sub_compress_sq v
    rw [inv_pow, Real.sq_sqrt (by positivity)] at hC
    have hinv : (3 / 2 : ℝ)⁻¹ ≤ (1 + v 0 ^ 2 + v 1 ^ 2)⁻¹ := inv_anti₀ (by positivity) hN
    rw [hc, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), norm_sq_plane]
    norm_num at hinv ⊢
    linarith

end discSurface

open discSurface

namespace IdealTriangulation.IsSmoothQuad

variable {S : MarkedSurface} {T : IdealTriangulation S} {f₁ f₂ : Fin T.numFaces} {k₁ k₂ : Fin 3}
  {Φ : ℝ × ℝ → S.carrier} (hQ : T.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) (hne : f₁ ≠ f₂)
  (h : T.side f₁ k₁ = T.side f₂ k₂) (hb : S.BoundaryMarked) {g : Fin 4 → ℝ → S.carrier}
  (hg : StraightenedEnds (quadRadius Φ) (9 / 10) (quadCore Φ) g)

variable {c : ℝ → EuclideanSpace ℝ (Fin 2)} {k : Bool → Fin 4} (hc : IsSpineArc c k)

section Arc

include hg hc

/-- Towards an end the arc on the spine is the straightened radius. -/
lemma spine_apply_axis (b : Bool) {t : ℝ} (ht : 1 / 2 < endDepth b t) :
    spineMap Φ g (c t) = g (k b) (endDepth b t) := by
  rw [hc.axis b t ht, spineMap_smul hg _ (by linarith)]

omit hg in
/-- In the middle the arc on the spine is the chart of the arc. -/
lemma spine_eventuallyEq {t : ℝ} (ht : |2 * t - 1| < 9 / 10) :
    spineMap Φ g ∘ c =ᶠ[𝓝 t] fun s => Φ (planePair (c s)) := by
  have hopen : IsOpen {s : ℝ | |2 * s - 1| < 9 / 10} := isOpen_lt (by fun_prop) continuous_const
  exact eventuallyEq_of_mem (hopen.mem_nhds ht) fun s hs =>
    if_pos (hc.norm_lt (show |2 * s - 1| < 9 / 10 from hs)).le

include hQ

/-- The arc on the spine is smooth. -/
lemma contMDiffOn_spine : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (spineMap Φ g ∘ c) (Icc 0 1) := fun t ht => by
  rcases lt_or_ge |2 * t - 1| (9 / 10) with h' | h'
  · exact ((hQ.contMDiffAt_comp_curve hc.isPlaneArc.smooth.contDiffAt
      ((hc.norm_lt h').trans (by norm_num))).1.congr_of_eventuallyEq
        (spine_eventuallyEq hc h')).contMDiffWithinAt
  · obtain ⟨b, hb'⟩ := exists_endDepth_eq t
    have hopen : IsOpen {s : ℝ | 1 / 2 < endDepth b s} :=
      isOpen_lt continuous_const (contDiff_endDepth b).continuous
    have hmem : t ∈ {s : ℝ | 1 / 2 < endDepth b s} := show 1 / 2 < endDepth b t by linarith
    refine ContMDiffWithinAt.congr_of_eventuallyEq (f := g (k b) ∘ endDepth b) ?_ ?_
      (spine_apply_axis hg hc b hmem)
    · refine ((hQ.contMDiffOn_radius hg (k b)).comp (f := endDepth b)
        (s := Icc (0 : ℝ) 1 ∩ {s : ℝ | 1 / 2 < endDepth b s})
        (contDiff_endDepth b).contMDiff.contMDiffOn
        (fun s hs => ⟨hs.2, ?_⟩) t ⟨ht, hmem⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (hopen.mem_nhds hmem))
      cases b <;> simp only [endDepth, cond_true, cond_false] <;> linarith [hs.1.1, hs.1.2]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem)] with s hs
      exact spine_apply_axis hg hc b hs

/-- Towards an end the velocity of the arc on the spine is that of the straightened radius. -/
lemma velocity_spine_axis (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : 1 / 2 < endDepth b t) :
    curveVelocityWithin S true (spineMap Φ g ∘ c) t = (bif b then (2 : ℝ) else -2) •
      (show EuclideanSpace ℝ (Fin 2) from
        mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g (k b)) (Ioc (1 / 2 : ℝ) 1) (endDepth b t) (1 : ℝ)) := by
  set U : Set ℝ := {s : ℝ | 1 / 2 < endDepth b s}
  have hU : U ∈ 𝓝 t :=
    (isOpen_lt continuous_const (contDiff_endDepth b).continuous).mem_nhds hd
  have hmaps : MapsTo (endDepth b) (Icc (0 : ℝ) 1 ∩ U) (Ioc (1 / 2 : ℝ) 1) := fun s hs =>
    ⟨hs.2, by cases b <;> simp only [endDepth, cond_true, cond_false] <;>
      linarith [hs.1.1, hs.1.2]⟩
  have hdep : HasDerivAt (endDepth b) (bif b then (2 : ℝ) else -2) t := by
    cases b
    · show HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) t
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub 1
    · show HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ∩ U) t :=
    (uniqueDiffOn_Icc one_pos t ht).inter hU
  show mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (spineMap Φ g ∘ c) (Icc 0 1) t (1 : ℝ) = _
  rw [← mfderivWithin_inter hU, (eventuallyEq_nhdsWithin_of_eqOn (f := spineMap Φ g ∘ c)
      (g := g (k b) ∘ endDepth b)
      fun s hs => spine_apply_axis hg hc b hs.2).mfderivWithin_eq (spine_apply_axis hg hc b hd),
    mfderivWithin_comp (u := Ioc (1 / 2 : ℝ) 1) t
      ((hQ.contMDiffOn_radius hg (k b) _ (hmaps ⟨ht, hd⟩)).mdifferentiableWithinAt (by simp))
      hdep.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hmaps
      hu.uniqueMDiffWithinAt]
  have h1 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (endDepth b) (Icc (0 : ℝ) 1 ∩ U) t (1 : ℝ) =
      (bif b then (2 : ℝ) else -2) := by
    rw [mfderivWithin_eq_fderivWithin]
    show fderivWithin ℝ (endDepth b) _ t 1 = _
    rw [fderivWithin_derivWithin]
    exact hdep.hasDerivWithinAt.derivWithin hu
  refine (congrArg (fun r : ℝ => mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g (k b)) (Ioc (1 / 2 : ℝ) 1)
    (endDepth b t) r) h1).trans ?_
  conv_lhs => rw [← mul_one (bif b then (2 : ℝ) else -2)]
  exact (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g (k b)) (Ioc (1 / 2 : ℝ) 1) (endDepth b t)).map_smul
    (bif b then (2 : ℝ) else -2) (1 : ℝ)

/-- The arc on the spine starts at each end along the straightened radius. -/
lemma endVelocity_spine (b : Bool) :
    endVelocity S (spineMap Φ g ∘ c) b = (-2 : ℝ) • (show EuclideanSpace ℝ (Fin 2) from
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g (k b)) (Ioc (9 / 10 : ℝ) 1) 1 (1 : ℝ)) := by
  have ht : endParam b ∈ Icc (0 : ℝ) 1 := endParam_mem_paramDomain b
  rw [endVelocity, velocity_spine_axis hQ hg hc b ht (by rw [endDepth_endParam]; norm_num),
    endDepth_endParam, smul_smul,
    mfderivWithin_congr_set (show (Ioc (1 / 2 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 1] Ioc (9 / 10 : ℝ) 1 from ?_)]
  · cases b <;> norm_num
  · filter_upwards [Ioi_mem_nhds (show (9 / 10 : ℝ) < 1 by norm_num)] with s hs
    exact propext ⟨fun hh => ⟨hs, hh.2⟩, fun hh => ⟨by linarith [hh.1], hh.2⟩⟩

omit hg in
/-- In the middle the velocity is pushed by the chart. -/
lemma velocity_spine_middle {t : ℝ} (ht : |2 * t - 1| < 9 / 10) :
    curveVelocityWithin S true (spineMap Φ g ∘ c) t =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (planePair (c t)) (planePair (deriv c t)) := by
  show mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (spineMap Φ g ∘ c) (Icc 0 1) t (1 : ℝ) = _
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)),
    (spine_eventuallyEq hc ht).mfderiv_eq]
  exact (hQ.contMDiffAt_comp_curve hc.isPlaneArc.smooth.contDiffAt
    ((hc.norm_lt ht).trans (by norm_num))).2

/-- The arc on the spine is immersed. -/
lemma velocity_spine_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    curveVelocityWithin S true (spineMap Φ g ∘ c) t ≠ 0 := by
  rcases lt_or_ge |2 * t - 1| (9 / 10) with h' | h'
  · rw [velocity_spine_middle hQ hc h']
    intro h0
    have h1 := hQ.injective_mfderiv (planePair_mem_seamDisc ((hc.norm_lt h').trans (by norm_num)))
      (h0.trans (map_zero _).symm)
    exact hc.isPlaneArc.deriv_ne t ht (plane_ext (congrArg Prod.fst h1) (congrArg Prod.snd h1))
  · obtain ⟨b, hb'⟩ := exists_endDepth_eq t
    rw [velocity_spine_axis hQ hg hc b ht (by linarith)]
    refine smul_ne_zero (by cases b <;> norm_num)
      (hQ.velocity_radius_ne_zero hg (k b) ⟨by linarith, ?_⟩)
    cases b <;> simp only [endDepth, cond_true, cond_false] <;> linarith [ht.1, ht.2]

omit hQ in
/-- The ends of the arc on the spine are the corners. -/
lemma spine_apply_end (b : Bool) :
    spineMap Φ g (c (endParam b)) = Φ (planePair (spineDir (k b))) := by
  rw [spine_apply_axis hg hc b (by rw [endDepth_endParam]; norm_num), endDepth_endParam,
    hg.apply_one, quadRadius, one_smul]

end Arc

include hQ hne h hb hg in
/-- **Plane arcs on the spine form a diagram**: their ends being on different half axes. -/
theorem isTransverse_spine {n : ℕ} {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    {k : Fin n → Bool → Fin 4} (hc : ∀ i, IsSpineArc (c i) (k i))
    (hk : Function.Injective (Function.uncurry k))
    (hp : IsPlaneMulticurve cardinalPoints (fun _ => true) c) :
    IsTransverseMulticurve S (fun _ : Fin n => true) fun i => spineMap Φ g ∘ c i := by
  refine ⟨fun i hi => absurd hi (by simp), fun i => hQ.contMDiffOn_spine hg (hc i),
    fun i t ht => hQ.velocity_spine_ne_zero hg (hc i) ht, fun i _ b => ⟨?_, fun _ => ?_⟩,
    fun i t ht => ⟨?_, ?_⟩, fun i j s hs t ht e hne' => ?_, fun i j l r hr s hs t ht e e' => ?_,
    fun i j _ _ a b e hne' r hr => ?_⟩
  · show spineMap Φ g (c i (endParam b)) ∈ _
    rw [spine_apply_end hg (hc i) b]
    exact hQ.corner_mem_marked _
  · rw [hQ.endVelocity_spine hg (hc i) b, PiLp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (by norm_num) (hg.velocity_transversal _)
  · exact hQ.spineMap_mem_interior hne h hg ((hc i).mem_spineSet ht)
  · exact fun hm => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hQ.spineMap_mem_interior hne h hg ((hc i).mem_spineSet ht)) (hb hm)
  · have hst : c i s = c j t :=
      hQ.spineMap_injOn hg ((hc i).mem_spineSet hs) ((hc j).mem_spineSet ht) e
    have hcase : |2 * s - 1| < 9 / 10 ∧ |2 * t - 1| < 9 / 10 := by
      by_contra hcon
      have hn : 9 / 10 ≤ ‖c i s‖ := by
        rw [not_and_or, not_lt, not_lt] at hcon
        rcases hcon with hh | hh
        · obtain ⟨b, hb'⟩ := exists_endDepth_eq s
          rw [(hc i).axis b s (by linarith), norm_smul_spineDir (by linarith), hb']
          exact hh
        · obtain ⟨b, hb'⟩ := exists_endDepth_eq t
          rw [hst, (hc j).axis b t (by linarith), norm_smul_spineDir (by linarith), hb']
          exact hh
      obtain ⟨a, ha, ea⟩ := (hc i).exists_axis hs hn
      obtain ⟨b, hb', eb⟩ := (hc j).exists_axis ht (hst ▸ hn)
      have e1 : k i a = k j b := by
        rw [← spineIndex_smul (show 0 < endDepth a s by linarith [ha.1]) (k i a), ← ea, hst, eb,
          spineIndex_smul (by linarith [hb'.1])]
      obtain ⟨rfl, rfl⟩ : i = j ∧ a = b := by simpa [Prod.ext_iff] using @hk (i, a) (j, b) e1
      exact hne' ⟨rfl, 0, by simp [(hc i).isPlaneArc.injOn hs ht hst]⟩
    rw [hQ.velocity_spine_middle (hc i) hcase.1, hQ.velocity_spine_middle (hc j) hcase.2,
      ← hst]
    set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (planePair (c i s))).comp planePair
    have hD : Function.Injective D := fun v w e => by
      have := hQ.injective_mfderiv
        (planePair_mem_seamDisc (((hc i).norm_lt hcase.1).trans (by norm_num))) e
      exact plane_ext (congrArg Prod.fst this) (congrArg Prod.snd this)
    have hli := SmoothDisc.linearIndependent_of_cross (hp.crossing i j s hs t ht hst hne')
    have hmap := hli.map' D.toLinearMap (LinearMap.ker_eq_bot.2 hD)
    have hfun : (D.toLinearMap ∘ ![deriv (c i) s, deriv (c j) t]) =
        ![D (deriv (c i) s), D (deriv (c j) t)] := by ext m : 1; fin_cases m <;> rfl
    rw [hfun] at hmap
    exact hmap
  · exact hp.double i j l r hr s hs t ht
      (hQ.spineMap_injOn hg ((hc i).mem_spineSet hr) ((hc j).mem_spineSet hs) e)
      (hQ.spineMap_injOn hg ((hc j).mem_spineSet hs) ((hc l).mem_spineSet ht) e')
  · rw [hQ.endVelocity_spine hg (hc i) a, hQ.endVelocity_spine hg (hc j) b, smul_comm r (-2 : ℝ)]
    have e' : Φ (planePair (spineDir (k i a))) = Φ (planePair (spineDir (k j b))) := by
      rw [← spine_apply_end hg (hc i) a, ← spine_apply_end hg (hc j) b]
      exact e
    have hkne : k i a ≠ k j b := fun e1 =>
      hne' (by simpa [Prod.ext_iff] using @hk (i, a) (j, b) e1)
    exact fun he => hg.velocity_distinct _ _ (by simpa [quadRadius] using e') hkne r hr
      (smul_right_injective _ (by norm_num : (-2 : ℝ) ≠ 0) he)

/-- The diagram of plane arcs on the spine. -/
def spineDiagram {n : ℕ} {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {k : Fin n → Bool → Fin 4}
    (hc : ∀ i, IsSpineArc (c i) (k i)) (hk : Function.Injective (Function.uncurry k))
    (hp : IsPlaneMulticurve cardinalPoints (fun _ => true) c) : CurveDiagram S where
  numCurves := n
  isArc _ := true
  curve i := spineMap Φ g ∘ c i
  isTransverse := hQ.isTransverse_spine hne h hb hg hc hk hp

include hQ hb hg hc in
/-- An arc on the spine is arc homotopic to its image under the chart. -/
theorem isArcHomotopic_spine :
    IsArcHomotopic (spineMap Φ g ∘ c) fun t => Φ (planePair (c t)) := by
  obtain ⟨H₀, hc₀, he₀, hf₀, hi₀⟩ := hg.homotopic (k false)
  obtain ⟨H₁, hc₁, he₁, hf₁, hi₁⟩ := hg.homotopic (k true)
  have hax : ∀ b t, 1 / 2 < endDepth b t →
      Φ (planePair (c t)) = quadRadius Φ (k b) (endDepth b t) := fun b t ht => by
    rw [quadRadius, hc.axis b t ht]
  have hmid : ∀ t ∈ Icc (1 / 20 : ℝ) (19 / 20), ‖c t‖ ≤ 9 / 10 := fun t ht => by
    rcases lt_or_ge |2 * t - 1| (9 / 10) with h' | h'
    · exact (hc.norm_lt h').le
    · obtain ⟨b, hb'⟩ := exists_endDepth_eq t
      rw [hc.axis b t (by linarith), norm_smul_spineDir (by linarith), hb', abs_le]
      constructor <;> linarith [ht.1, ht.2]
  have notm : ∀ {x : S.carrier}, (𝓡∂ 2).IsInteriorPoint x → x ∉ S.marked := fun hx hm =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx (hb hm)
  set K : ℝ × ℝ → S.carrier := fun q => if q.2 ≤ 1 / 20 then H₀ (q.1, 1 - 2 * q.2) else
    if q.2 < 19 / 20 then Φ (planePair (c q.2)) else H₁ (q.1, 2 * q.2 - 1)
  refine IsArcHomotopic.symm ⟨K, ?_, fun t ht => ?_, fun t ht => ?_, fun s hs => ⟨?_, ?_⟩,
    fun s hs t ht => ?_⟩
  · have hL : EqOn K (fun q => Φ (planePair (c q.2)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (1 / 20 : ℝ) (19 / 20)) := fun q hq => by
      simp only [K]
      split_ifs with h1 h2
      · rw [show 1 - 2 * q.2 = (9 / 10 : ℝ) by linarith [hq.2.1], (hf₀ _ hq.1).1,
          hax false q.2 (by simp [endDepth]; linarith [hq.2.1]),
          show endDepth false q.2 = (9 / 10 : ℝ) by simp [endDepth]; linarith [hq.2.1]]
      · rfl
      · rw [show 2 * q.2 - 1 = (9 / 10 : ℝ) by linarith [hq.2.2, not_lt.1 h2], (hf₁ _ hq.1).1,
          hax true q.2 (by simp [endDepth]; linarith [hq.2.2, not_lt.1 h2]),
          show endDepth true q.2 = (9 / 10 : ℝ) by simp [endDepth]; linarith [hq.2.2, not_lt.1 h2]]
    rw [show Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 20) ∪
      (Icc (0 : ℝ) 1 ×ˢ Icc (1 / 20 : ℝ) (19 / 20) ∪ Icc (0 : ℝ) 1 ×ˢ Icc (19 / 20 : ℝ) 1) by
        rw [← prod_union, ← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
          Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc))
      (isClosed_Icc.prod isClosed_Icc)
      ((isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc))
    · exact (hc₀.comp (by fun_prop) fun q hq =>
        ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩).congr fun q hq => if_pos hq.2.2
    · refine ContinuousOn.congr (hQ.continuousOn_quadPoint.comp
        (hc.isPlaneArc.smooth.continuous.comp continuous_snd).continuousOn fun q hq => ?_) hL
      rw [mem_closedBall_zero_iff]
      exact (hmid q.2 hq.2).trans (by norm_num)
    · refine (hc₁.comp (f := fun q : ℝ × ℝ => (q.1, 2 * q.2 - 1)) (by fun_prop) fun q hq =>
        ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩).congr fun q hq => ?_
      simp only [K, Function.comp_apply]
      rw [if_neg (by linarith [hq.2.1]), if_neg (by linarith [hq.2.1])]
  · simp only [K]
    split_ifs with h1 h2
    · have hd : 1 / 2 < endDepth false t := by simp [endDepth]; linarith
      rw [(he₀ _ ⟨by linarith, by linarith [ht.1]⟩).1, hax false t hd]
      rfl
    · rfl
    · have hd : 1 / 2 < endDepth true t := by simp [endDepth]; linarith [not_lt.1 h2]
      rw [(he₁ _ ⟨by linarith [not_lt.1 h2], by linarith [ht.2]⟩).1, hax true t hd]
      rfl
  · simp only [K]
    split_ifs with h1 h2
    · rw [(he₀ _ ⟨by linarith, by linarith [ht.1]⟩).2, Function.comp_apply,
        spine_apply_axis hg hc false (show 1 / 2 < endDepth false t by simp [endDepth]; linarith)]
      rfl
    · exact (if_pos (hmid t ⟨(not_le.1 h1).le, h2.le⟩)).symm
    · rw [(he₁ _ ⟨by linarith [not_lt.1 h2], by linarith [ht.2]⟩).2, Function.comp_apply,
        spine_apply_axis hg hc true (show 1 / 2 < endDepth true t by
          simp [endDepth]; linarith [not_lt.1 h2])]
      rfl
  · simp only [K]
    rw [if_pos (by norm_num), show (1 : ℝ) - 2 * 0 = 1 by norm_num, (hf₀ s hs).2,
      hax false 0 (by norm_num [endDepth])]
    norm_num [endDepth]
  · simp only [K]
    rw [if_neg (by norm_num), if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num,
      (hf₁ s hs).2, hax true 1 (by norm_num [endDepth])]
    norm_num [endDepth]
  · simp only [K]
    split_ifs with h1 h2
    · exact notm (hi₀ s hs _ ⟨by linarith, by linarith [ht.1]⟩)
    · exact hQ.notMem_marked (planePair_mem_seamDisc (hc.isPlaneArc.inner_norm t ht))
    · exact notm (hi₁ s hs _ ⟨by linarith [not_lt.1 h2], by linarith [ht.2]⟩)

include hQ in
/-- In the chart two paths with the same ends, one of them inside the open disc, are arc homotopic
when the other meets no marked point inside. -/
theorem isArcHomotopic_of_sameEnds {p q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp : ContinuousOn p (Icc 0 1)) (hq : ContinuousOn q (Icc 0 1))
    (hp1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖p t‖ ≤ 1) (hq1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖q t‖ ≤ 1)
    (hpi : ∀ t ∈ Ioo (0 : ℝ) 1, ‖p t‖ < 1)
    (hqm : ∀ t ∈ Ioo (0 : ℝ) 1, Φ (planePair (q t)) ∉ S.marked) (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) :
    IsArcHomotopic (fun t => Φ (planePair (p t))) fun t => Φ (planePair (q t)) := by
  refine ⟨fun w => Φ (planePair ((1 - w.1) • p w.2 + w.1 • q w.2)), ?_, fun t _ => by simp,
    fun t _ => by simp, fun s _ => ⟨?_, ?_⟩, fun s hs t ht => ?_⟩
  · refine hQ.continuousOn_quadPoint.comp ?_ fun w hw => ?_
    · exact ((continuous_const.sub continuous_fst).continuousOn.smul
        (hp.comp continuous_snd.continuousOn fun w hw => hw.2)).add
        (continuous_fst.continuousOn.smul (hq.comp continuous_snd.continuousOn fun w hw => hw.2))
    · exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (mem_closedBall_zero_iff.2 (hp1 _ hw.2)) (mem_closedBall_zero_iff.2 (hq1 _ hw.2))
        (sub_nonneg.2 hw.1.2) hw.1.1 (sub_add_cancel 1 w.1)
  · simp [h₀, ← add_smul]
  · simp [h₁, ← add_smul]
  · rcases hs.2.eq_or_lt with rfl | hs1
    · simpa using hqm t ht
    refine hQ.notMem_marked (planePair_mem_seamDisc ((norm_add_le _ _).trans_lt ?_))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1,
      abs_of_pos (sub_pos.2 hs1)]
    nlinarith [hpi t ht, hq1 t (Ioo_subset_Icc_self ht), sub_pos.2 hs1, hs.1]

end IdealTriangulation.IsSmoothQuad

end Canon
