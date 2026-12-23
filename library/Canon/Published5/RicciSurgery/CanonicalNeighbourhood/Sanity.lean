/-
Tests of canonical neighbourhoods.
-/
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Lemmas.Published5.CapExists
import Canon.Lemmas.Published5.ConstantRate
import Canon.Lemmas.Published5.CovectorNorm
import Canon.Lemmas.Published5.Diameter
import Canon.Lemmas.Published5.HalfVolume
import Canon.Lemmas.Published5.RoundComponent
import Canon.Lemmas.Published5.ShortFlow
import Canon.Lemmas.Published5.SphereBall
import Canon.Lemmas.Riemannian.SphericalSpaceFormMetric
import Canon.Published5.RicciSurgery.CanonicalNeighbourhood
import Canon.Published5.RicciSurgery.SectionalCurvatures.Sanity
import Canon.Published5.RicciSurgery.StrongNeck.Sanity
import Canon.Riemannian.SphericalSpaceForm.Sanity

/-!
# Tests for `Published5.RicciSurgery.SurgeryFlow.IsCanonicalNeighbourhood`
-/

namespace Published5.RicciSurgery.SurgeryFlow.IsCanonicalNeighbourhood

universe u

open scoped Manifold ContDiff
open Filter Riemannian Set

variable {F : SurgeryFlow.{u}} {ε C : ℝ} {j : Fin (F.card + 1)} {t : Icc (F.start j) (F.finish j)}
  {x : F.carrier j} {U : Set (F.carrier j)}

/-- Only points of positive scalar curvature have canonical neighbourhoods. -/
theorem scalarCurvature_pos (h : F.IsCanonicalNeighbourhood ε C j t x U) :
    0 < scalarCurvature (F.metric j t) x := by
  obtain ⟨σ, hσ, -⟩ := h.exists_ball
  by_contra hR
  have h1 := hσ.1.trans hσ.2
  rw [Real.sqrt_eq_zero_of_nonpos (not_lt.1 hR), inv_zero, mul_zero] at h1
  exact lt_irrefl _ h1

/-- A metric of constant curvature at most zero has no canonical neighbourhoods. -/
theorem not_of_hasConstantCurvature {κ : ℝ} (hg : HasConstantCurvature (F.metric j t) κ)
    (hκ : κ ≤ 0) : ¬ F.IsCanonicalNeighbourhood ε C j t x U := fun h => by
  have h1 := h.scalarCurvature_pos
  rw [scalarCurvature.eq_scal, scal_of_hasConstantCurvature hg] at h1
  norm_num at h1
  linarith

/-- A point lies in its canonical neighbourhoods. -/
theorem mem (h : F.IsCanonicalNeighbourhood ε C j t x U) : x ∈ U := by
  obtain ⟨σ, hσ, hU, -⟩ := h.exists_ball
  exact hU (mem_ball_self _ x hσ.1)

/-- The constant `C` is more than one. -/
theorem one_lt (h : F.IsCanonicalNeighbourhood ε C j t x U) : 1 < C :=
  lt_of_mul_lt_mul_right ((one_mul _).trans_lt (h.scalarCurvature_mem x h.mem).2)
    h.scalarCurvature_pos.le

/-- Canonical neighbourhoods are open. -/
theorem isOpen (h : F.IsCanonicalNeighbourhood ε C j t x U) : IsOpen U := by
  obtain ⟨⟨e, -, rfl⟩ | ⟨V, e, h', rfl⟩ | ⟨π, h', rfl, -⟩, -⟩ | h' := h.isCanonical
  · exact e.open_source
  · exact h'.isOpen
  · exact h'.isLocalHomeomorph.isOpenMap.isOpen_range
  · exact h'.1.isOpen

/-- A canonical neighbourhood is small if the scalar curvature is large. -/
theorem subset_ball (h : F.IsCanonicalNeighbourhood ε C j t x U) :
    U ⊆ Riemannian.ball (F.metric j t) x (2 * C * (√(scalarCurvature (F.metric j t) x))⁻¹) := by
  obtain ⟨σ, hσ, -, hU⟩ := h.exists_ball
  exact hU.trans (ball_subset_ball _ x (by linarith [hσ.2]))

/-- As long as a point has canonical neighbourhoods, the inverse of its scalar curvature changes at
most at the rate `C`. -/
theorem abs_inv_sub_inv_le (h : ∀ s, ∃ U, F.IsCanonicalNeighbourhood ε C j s x U)
    (s t : Icc (F.start j) (F.finish j)) :
    |(scalarCurvature (F.metric j s) x)⁻¹ - (scalarCurvature (F.metric j t) x)⁻¹| ≤
      C * |(s : ℝ) - t| := by
  set f : ℝ → ℝ := fun s => scalarCurvature (F.metric j s) x
  have hf (r) (hr : r ∈ Icc (F.start j) (F.finish j)) : HasDerivWithinAt (fun r => (f r)⁻¹)
      (-derivWithin f (Icc (F.start j) (F.finish j)) r / f r ^ 2)
        (Icc (F.start j) (F.finish j)) r := by
    have h1 := ((F.isRicciFlowOn j).hasDerivWithinAt_scal hr x).differentiableWithinAt
    have h2 : f = fun s => Global.scal (F.metric j s) x :=
      funext fun s => scalarCurvature.eq_scal _ x
    obtain ⟨_, hU⟩ := h ⟨r, hr⟩
    exact (h2 ▸ h1).hasDerivWithinAt.fun_inv hU.scalarCurvature_pos.ne'
  refine (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hf (fun r hr => ?_) t.2 s.2
  obtain ⟨_, hU⟩ := h ⟨r, hr⟩
  have h0 : 0 < f r := hU.scalarCurvature_pos
  rw [norm_div, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos h0 2),
    div_le_iff₀ (pow_pos h0 2)]
  exact hU.abs_derivWithin_le

/-- If the metric has constant positive curvature `κ`, then the whole manifold is a canonical
neighbourhood of all points, if `C` is more than `D √(6 κ)` for the diameter `D`. -/
theorem of_hasConstantCurvature [ConnectedSpace (F.carrier j)] {κ D : ℝ}
    (hg : HasConstantCurvature (F.metric j t) κ) (hκ : 0 < κ) (hD : 0 < D)
    (h : Riemannian.ball (F.metric j t) x D = univ) (hC : 1 < C) (hC' : D * √(6 * κ) < C)
    (hε : 0 < ε) : F.IsCanonicalNeighbourhood ε C j t x univ := by
  have hR (x) : scalarCurvature (F.metric j t) x = 6 * κ := by
    rw [scalarCurvature.eq_scal, scal_of_hasConstantCurvature hg]
    norm_num
  have hd := abs_derivatives_le (F.start_lt_finish j) (F.isRicciFlowOn j) t.2 hg (C := C)
    (by linarith) x
  refine ⟨.inr ⟨isClopen_univ, isConnected_univ,
    exists_isCloseOn_of_hasConstantCurvature hg hκ hε _⟩, ⟨D, ⟨hD, ?_⟩, subset_univ _,
      h.ge.trans (ball_subset_ball _ x (by linarith))⟩, fun y _ => ?_, hd.1, hd.2⟩
  · rwa [hR, ← div_eq_mul_inv, lt_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
  · rw [hR, hR]
    exact ⟨div_lt_self (by positivity) hC, lt_mul_of_one_lt_left (by positivity) hC⟩

/-- The points of a canonical neighbourhood have positive scalar curvature, so the cap of a metric
that is flat somewhere in it is none. -/
theorem scalarCurvature_pos_of_mem (h : F.IsCanonicalNeighbourhood ε C j t x U) {y : F.carrier j}
    (hy : y ∈ U) : 0 < scalarCurvature (F.metric j t) y :=
  (div_pos h.scalarCurvature_pos (one_pos.trans h.one_lt)).trans (h.scalarCurvature_mem y hy).1

/-- A neck needs a past: at the first time of a flow the canonical neighbourhoods that are not
compact are caps. -/
theorem exists_isCap_of_start (h : F.IsCanonicalNeighbourhood ε C j t x U)
    (ht : (t : ℝ) = F.start 0) (hU : ¬ IsCompact U) :
    ∃ V e, IsCap ε (F.metric j t) x V e ∧ V ∪ e.source = U := by
  obtain ⟨⟨e, h', -⟩ | h' | ⟨π, h', rfl, -⟩, -⟩ | h' := h.isCanonical
  · have h1 := h'.start_zero_le
    have h2 := one_div_pos.2 h'.isNeck.scalarCurvature_pos
    linarith
  · exact h'
  · exact absurd (isCompact_range h'.contMDiff.continuous) hU
  · exact absurd h'.1.isClosed.isCompact hU

/-- A metric of constant positive curvature on the three-sphere or on its quotient by the antipodal
map makes it a canonical neighbourhood of its points, for all numbers `ε`. -/
theorem exists_of_isLocalDiffeomorph {κ : ℝ} (hg : HasConstantCurvature (F.metric j t) κ)
    (hκ : 0 < κ) {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → F.carrier j}
    (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π) (hs : Function.Surjective π)
    (hq : Function.Injective π ∨ ∀ p q, π p = π q ↔ q = p ∨ q = -p) (ε : ℝ) :
    ∃ C, ∀ x, F.IsCanonicalNeighbourhood ε C j t x univ := by
  have := connectedSpace_sphere
  have : ConnectedSpace (F.carrier j) := hs.connectedSpace hπ.contMDiff.continuous
  obtain ⟨D, hD, hD'⟩ := exists_ball_eq_univ (F.metric j t)
  obtain ⟨v, hv, hV⟩ := exists_mul_pow_le_volume (F.metric j t) one_pos
  have hR (y) : scalarCurvature (F.metric j t) y = 6 * κ := by
    rw [scalarCurvature.eq_scal, scal_of_hasConstantCurvature hg]
    norm_num
  have h6 : 0 < √(6 * κ) := Real.sqrt_pos.2 (by positivity)
  have hDs : 0 < D * √(6 * κ) := mul_pos hD h6
  have hvs : 0 < v⁻¹ * (√(6 * κ))⁻¹ ^ 3 := by positivity
  have hd := abs_derivatives_le (F.start_lt_finish j) (F.isRicciFlowOn j) t.2 hg
    (C := D * √(6 * κ) + v⁻¹ * (√(6 * κ))⁻¹ ^ 3 + 7) (by linarith)
  refine ⟨D * √(6 * κ) + v⁻¹ * (√(6 * κ))⁻¹ ^ 3 + 7, fun x => ⟨.inl ⟨.inr (.inr ⟨π, hπ, hs.range_eq,
    hq, fun y _ => ?_⟩), ?_⟩,
      ⟨D, ⟨hD, ?_⟩, subset_univ _, (hD' x).ge.trans (ball_subset_ball _ x (by linarith))⟩,
      fun y _ => ?_, (hd x).1, (hd x).2⟩⟩
  · rw [sectionalCurvatures.of_hasConstantCurvature (by norm_num) hg, hR, singleton_subset_iff,
      mem_Ioi, div_lt_iff₀ (by positivity)]
    nlinarith
  · refine ((ENNReal.ofReal_lt_ofReal_iff hv).2 ?_).trans_le
      (((hV x 1 ⟨one_pos, le_rfl⟩).trans' (by simp)).trans
        (MeasureTheory.measure_mono (subset_univ _)))
    rw [hR, div_lt_iff₀ (by positivity)]
    calc (√(6 * κ))⁻¹ ^ 3 = v * (v⁻¹ * (√(6 * κ))⁻¹ ^ 3) := (mul_inv_cancel_left₀ hv.ne' _).symm
      _ < _ := by gcongr; linarith
  · rw [hR, ← div_eq_mul_inv, lt_div_iff₀ h6]
    linarith
  · rw [hR, hR]
    exact ⟨(div_lt_iff₀ (by positivity)).2 (by nlinarith), by nlinarith⟩

/-- A three-sphere of constant curvature is a canonical neighbourhood of its points for all numbers
`ε`, also for `ε = 0`: it need not be a round component. -/
theorem exists_of_diffeomorph {κ : ℝ} (hg : HasConstantCurvature (F.metric j t) κ) (hκ : 0 < κ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ F.carrier j) (ε : ℝ) :
    ∃ C, ∀ x, F.IsCanonicalNeighbourhood ε C j t x univ :=
  exists_of_isLocalDiffeomorph hg hκ f.isLocalDiffeomorph f.surjective (.inl f.injective) ε

/-- The round three-sphere is a canonical neighbourhood of its points. -/
theorem exists_sphere (ε : ℝ) : ∃ (F : SurgeryFlow.{0}) (t : Icc (F.start 0) (F.finish 0)) (C : ℝ),
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ F.carrier 0) ∧
      ∀ x, F.IsCanonicalNeighbourhood ε C 0 t x univ := by
  obtain ⟨b, hb, h, hh, h0⟩ := exists_isRicciFlowOn_Icc (sphereRoundMetric 3) 0
  obtain ⟨C, hC⟩ := exists_of_diffeomorph (F := .ofFlow hh) (j := 0) (t := ⟨0, le_rfl, hb.le⟩)
    (h0 ▸ hasConstantCurvature_sphereRoundMetric 3 : HasConstantCurvature (h 0) 1) one_pos
      (Diffeomorph.refl _ _ _) ε
  exact ⟨ofFlow hh, ⟨0, le_rfl, hb.le⟩, C, ⟨Diffeomorph.refl _ _ _⟩, hC⟩

/-- The round projective three-space is a canonical neighbourhood of its points, for all numbers
`ε`. -/
theorem exists_projectiveSpace (ε : ℝ) :
    ∃ (F : SurgeryFlow.{0}) (t : Icc (F.start 0) (F.finish 0)) (C : ℝ),
      Nonempty (FinRealProjectiveSpace 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ F.carrier 0) ∧
        ∀ x, F.IsCanonicalNeighbourhood ε C 0 t x univ := by
  obtain ⟨g, hg⟩ := (SphericalSpaceFormSanity.projectiveSpace 3).exists_hasConstantCurvature_one
  obtain ⟨b, hb, h, hh, rfl⟩ := exists_isRicciFlowOn_Icc g 0
  obtain ⟨C, hC⟩ := exists_of_isLocalDiffeomorph (F := .ofFlow hh) (j := 0)
    (t := ⟨0, le_rfl, hb.le⟩) hg one_pos FinRealProjectiveSpace.isLocalDiffeomorph_proj
    (FinRealProjectiveSpace.surjective_proj 3) (.inr fun _ _ =>
      eq_comm.trans FinRealProjectiveSpace.proj_eq_proj_iff) ε
  exact ⟨ofFlow hh, ⟨0, le_rfl, hb.le⟩, C, ⟨Diffeomorph.refl _ _ _⟩, hC⟩

/-- There are canonical neighbourhoods that are strong necks. -/
theorem exists_isStrongNeck (hε : 0 < ε) (hε' : ε ≤ 1 / 5) :
    ∃ (F : SurgeryFlow.{0}) (t : Icc (F.start 0) (F.finish 0)) (x : F.carrier 0)
      (e : OpenPartialHomeomorph (F.carrier 0) (EuclideanSpace ℝ (Fin 3))) (C : ℝ),
        F.IsStrongNeck ε 0 t x e ∧ F.IsCanonicalNeighbourhood ε C 0 t x e.source := by
  obtain ⟨M, _, _, _, _, _, g, x, e, hg, hn, h, hR, hb, hb'⟩ := exists_isNeck_isCloseOn_ball hε
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨κ, hκ, hV⟩ := exists_mul_pow_le_volume (g 0) one_pos
  have hRx := hR x hn.mem_source
  have hs := IsStrongNeck.ofFlow hg hn hRx h
  have h5 : 5 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have hκ' : 0 < κ⁻¹ := inv_pos.2 hκ
  set D := |derivWithin (fun s => scalarCurvature (g s) x) (Icc (-1) 0) 0| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  refine ⟨ofFlow hg, ⟨0, neg_one_lt_zero.le, le_rfl⟩, x, e, ε⁻¹ + κ⁻¹ + D, hs, .inl
    ⟨.inl ⟨e, hs, rfl⟩, ?_⟩,
    ⟨ε⁻¹, ⟨inv_pos.2 hε, ?_⟩, hb, hb'.trans (ball_subset_ball _ x (by linarith))⟩, fun y hy => ?_,
    fun v => ?_, ?_⟩
  · change ENNReal.ofReal ((√(scalarCurvature (g 0) x))⁻¹ ^ 3 / (ε⁻¹ + κ⁻¹ + D)) <
      Riemannian.volumeMeasure (g 0) e.source
    rw [hRx, Real.sqrt_one, inv_one, one_pow]
    refine ((ENNReal.ofReal_lt_ofReal_iff hκ).2 ?_).trans_le
      ((hV x 1 ⟨one_pos, le_rfl⟩).trans' (by simp) |>.trans
        (MeasureTheory.measure_mono ((ball_subset_ball _ x (by linarith)).trans hb)))
    rw [one_div_lt (by positivity) hκ, one_div]
    linarith
  · change ε⁻¹ < (ε⁻¹ + κ⁻¹ + D) * (√(scalarCurvature (g 0) x))⁻¹
    rw [hRx, Real.sqrt_one, inv_one, mul_one]
    linarith
  · change scalarCurvature (g 0) y ∈ Ioo (scalarCurvature (g 0) x / (ε⁻¹ + κ⁻¹ + D))
      ((ε⁻¹ + κ⁻¹ + D) * scalarCurvature (g 0) x)
    rw [hRx, hR y hy, mul_one]
    exact ⟨(div_lt_one (by positivity)).2 (by linarith), by linarith⟩
  · have h1 : scalarCurvature (g 0) =ᶠ[nhds x] fun _ => 1 :=
      eventually_of_mem (e.open_source.mem_nhds hn.mem_source) hR
    change abs (α := ℝ) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (scalarCurvature (g 0)) x v) ≤ _
    rw [h1.mfderiv_eq, mfderiv_const]
    exact (abs_zero (α := ℝ)).trans_le (by positivity)
  · change D ≤ (ε⁻¹ + κ⁻¹ + D) * scalarCurvature (g 0) x ^ 2
    rw [hRx]
    linarith

/-- There are canonical neighbourhoods that are caps. -/
theorem exists_isCap (hε : 0 < ε) (hε' : ε ≤ 1 / 5) :
    ∃ (F : SurgeryFlow.{0}) (t : Icc (F.start 0) (F.finish 0)) (x : F.carrier 0)
      (V : Set (F.carrier 0)) (e : OpenPartialHomeomorph (F.carrier 0) (EuclideanSpace ℝ (Fin 3)))
      (C : ℝ), IsCap ε (F.metric 0 t) x V e ∧
        F.IsCanonicalNeighbourhood ε C 0 t x (V ∪ e.source) := by
  obtain ⟨x⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨g, V, e, hc, hb, hb', K, hK, hUK, hR⟩ := exists_metric_isCap (sphereRoundMetric 3) x hε
  obtain ⟨b, hb0, h, hh, rfl⟩ := exists_isRicciFlowOn_Icc g 0
  let _ : MeasurableSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := borel _
  have : BorelSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := ⟨rfl⟩
  obtain ⟨v, hv, hV⟩ := exists_mul_pow_le_volume (h 0) one_pos
  have hcont : Continuous (scalarCurvature (h 0)) :=
    (funext (sum_inv_gram_mul_ricciTensor (h 0)) : scalarCurvature (h 0) = _) ▸
      (Global.contMDiff_scal (h 0)).continuous
  have hxK : x ∈ K := hUK (.inl (interior_subset hc.mem_interior))
  obtain ⟨p, hp, hp'⟩ := hK.exists_isMinOn ⟨x, hxK⟩ hcont.continuousOn
  obtain ⟨q, hq, hq'⟩ := hK.exists_isMaxOn ⟨x, hxK⟩ hcont.continuousOn
  have h5 : 5 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have hx := hR x hxK
  have hp0 := hR p hp
  have hq0 := hR q hq
  set R := scalarCurvature (h 0)
  have hs : 0 < √(R x) := Real.sqrt_pos.2 hx
  obtain ⟨K, hKv⟩ := exists_forall_abs_le (h 0) x (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) R x)
  obtain ⟨C, h1, h2, h3, h4, h5, h6⟩ := ((eventually_gt_atTop (2 * ε⁻¹ * √(R x))).and
    ((eventually_gt_atTop ((√(R x))⁻¹ ^ 3 / v)).and
      ((eventually_gt_atTop (R x / R p)).and ((eventually_gt_atTop (R q / R x)).and
        ((eventually_ge_atTop (K / √(R x) ^ 3)).and (eventually_ge_atTop
          (|derivWithin (fun s => scalarCurvature (h s) x) (Icc 0 b) 0| / R x ^ 2))))))).exists
  have hC : 0 < C := (div_pos hx hp0).trans h3
  refine ⟨.ofFlow hh, ⟨0, le_rfl, hb0.le⟩, x, V, e, C, hc,
    .inl ⟨.inr (.inl ⟨V, e, hc, rfl⟩), ?_⟩, ⟨2 * ε⁻¹, ⟨by positivity,
      (lt_mul_inv_iff₀ hs).2 h1⟩, hb, hb'.trans (ball_subset_ball _ x (by linarith))⟩,
      fun y hy => ⟨((div_lt_comm₀ hp0 hC).1 h3).trans_le (hp' (hUK hy)),
        (hq' (hUK hy)).trans_lt ((div_lt_iff₀ hx).1 h4)⟩,
      fun w => (hKv w).trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).1 h5)
        (Real.sqrt_nonneg _)), (div_le_iff₀ (by positivity)).1 h6⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff hv).2 ((div_lt_comm₀ hv hC).1 h2)).trans_le
    ((hV x 1 ⟨one_pos, le_rfl⟩).trans' (by simp) |>.trans
      (MeasureTheory.measure_mono ((ball_subset_ball (h 0) x (by linarith)).trans hb)))

end Published5.RicciSurgery.SurgeryFlow.IsCanonicalNeighbourhood
