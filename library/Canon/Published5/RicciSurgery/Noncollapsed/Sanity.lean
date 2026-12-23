/-
Tests of noncollapsed Ricci flows with surgery.
-/
import Canon.Lemmas.Published5.FlatCurvature
import Canon.Lemmas.Published5.FlatFlow
import Canon.Lemmas.Published5.HalfVolume
import Canon.Lemmas.Published5.RefilledBall
import Canon.Lemmas.Riemannian.Entropy.EntropyLe
import Canon.Lemmas.Riemannian.Entropy.LowerBound
import Canon.Lemmas.Riemannian.Entropy.NoncollapsingOfBounds
import Canon.Lemmas.Riemannian.Entropy.UpperBound
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Published5.RicciSurgery.Ancestor.Sanity
import Canon.Published5.RicciSurgery.Noncollapsed

/-!
# Tests for `Published5.RicciSurgery.SurgeryFlow.IsNoncollapsed`
-/

namespace Published5.RicciSurgery.SurgeryFlow.IsNoncollapsed

universe u

open scoped Manifold ContDiff
open MeasureTheory Riemannian Set

variable {F : SurgeryFlow.{u}} {κ κ' ρ ρ' : ℝ}

/-- The condition is stronger for larger constants and scales. -/
theorem mono (h : F.IsNoncollapsed κ ρ) (hκ : 0 < κ') (hκ' : κ' ≤ κ) (hρ : ρ' ≤ ρ) :
    F.IsNoncollapsed κ' ρ' :=
  ⟨hκ, fun j t x r hr H => le_trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hκ' (pow_pos hr.1 3).le)) (h.2 j t x r ⟨hr.1, hr.2.trans hρ⟩ H)⟩

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {g : ℝ → RiemannianMetric 3 M} {a b : ℝ}

/-- If there is no surgery, then a ball of radius `r` counts if the flow has lasted for the time
`r²` and the norm of the curvature tensor was at most `r⁻²` in the ball in this time. -/
theorem ofFlow_iff (hg : IsRicciFlowOn g (Icc a b)) : (ofFlow hg).IsNoncollapsed κ ρ ↔
    0 < κ ∧ ∀ t ∈ Icc a b, ∀ x, ∀ r ∈ Ioc 0 ρ, a ≤ t - r ^ 2 →
      (∀ y ∈ Riemannian.ball (g t) x r, ∀ s ∈ Icc (t - r ^ 2) t,
        curvatureNorm (g s) y ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (g t) (Riemannian.ball (g t) x r) := by
  obtain rfl := BorelSpace.measurable_eq (α := M)
  refine and_congr_right fun _ => ⟨fun h t ht x r hr ha H => ?_, fun h j t x r hr H => ?_⟩
  · exact h 0 ⟨t, ht⟩ x r hr fun y hy s hs => ⟨0, y, ⟨ha.trans hs.1, hs.2.trans ht.2⟩, .refl _,
      H y hy s hs⟩
  · have key (y) (hy : y ∈ Riemannian.ball (g t) x r) (s) (hs : s ∈ Icc (t - r ^ 2) (t : ℝ)) :
        s ∈ Icc a b ∧ curvatureNorm (g s) y ≤ (r ^ 2)⁻¹ := by
      obtain ⟨i, z, hs, hz, hR⟩ := H y hy s hs
      obtain rfl : z = y := eq_of_heq
        (Sigma.mk.inj (hz.eq_of_fst_eq (Subsingleton.elim (α := Fin 1) _ _))).2
      exact ⟨hs, hR⟩
    refine h t t.2 x r hr (key x (mem_ball_self (g t) x hr.1) _ ?_).1.1 fun y hy s hs =>
      (key y hy s hs).2
    exact left_mem_Icc.2 (sub_le_self _ (sq_nonneg r))

/-- **No local collapsing:** a Ricci flow without surgery is noncollapsed on the scales up to any
given one. -/
theorem exists_of_isRicciFlowOn {T : ℝ} (hg : IsRicciFlowOn g (Ico 0 T))
    (hg' : IsRicciFlowOn g (Icc 0 b)) (hb : b < T) (ρ : ℝ) :
    ∃ κ, (ofFlow hg').IsNoncollapsed κ ρ := by
  obtain ⟨C, hC⟩ := Global.exists_le_entropy (g 0) (by norm_num) (T + (ρ + 1) ^ 2)
  obtain ⟨κ, hκ, h⟩ := exists_kappa_of_entropy_bounds g hC
    (fun t ht τ hτ φ hφ hpos h1 =>
      Global.exists_entropy_le hg (Icc_subset_Ico_right ht.2) ht.1 hτ hφ hpos h1)
    fun t _ x r hr hRm => Global.exists_entropy_le_log (g t) x r hr hRm
  refine ⟨κ, (ofFlow_iff hg').2 ⟨hκ, fun t ht x r hr _ H => h t ⟨ht.1, ht.2.trans_lt hb⟩ x r hr.1
    (hr.2.trans_lt (lt_add_one ρ)) fun y hy => H y hy t ?_⟩⟩
  exact right_mem_Icc.2 (sub_le_self _ (sq_nonneg r))

/-- If a flat metric does not change for the time `ρ²`, then the balls of radius `ρ` must have at
least the volume `κ ρ³`. -/
theorem le_volumeMeasure {g : RiemannianMetric 3 M} (hg : HasConstantCurvature g 0) (hab : a < b)
    (h : (ofFlow (isRicciFlowOn_of_flat hg hab)).IsNoncollapsed κ ρ) (hρ : 0 < ρ)
    (hρ' : ρ ^ 2 ≤ b - a) (x : M) :
    ENNReal.ofReal (κ * ρ ^ 3) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x ρ) :=
  ((ofFlow_iff _).1 h).2 b (right_mem_Icc.2 hab.le) x ρ ⟨hρ, le_rfl⟩ (by linarith) fun y _ s _ => by
    rw [hg.curvatureNorm_eq, abs_zero, mul_zero]
    positivity

/-- The time before a surgery counts too, for the points that it does not meet: here nothing is cut
at the time `b`, and the flat metric has not changed since the time `a`. -/
theorem le_volumeMeasure_cons {g : RiemannianMetric 3 M} (hg : HasConstantCurvature g 0) {c : ℝ}
    (hab : a < b) (hbc : b < c)
    (h : (cons (isRicciFlowOn_of_flat hg hab) (ofFlow (isRicciFlowOn_of_flat hg hbc)) rfl
      (IsClosing.top M) fun _ _ _ => rfl).IsNoncollapsed κ ρ) (hρ : 0 < ρ) (hρ' : ρ ^ 2 ≤ c - a)
    (x : M) : ENNReal.ofReal (κ * ρ ^ 3) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x ρ) := by
  obtain rfl := BorelSpace.measurable_eq (α := M)
  have hR (y : M) : curvatureNorm g y ≤ (ρ ^ 2)⁻¹ := by
    rw [hg.curvatureNorm_eq, abs_zero, mul_zero]
    positivity
  refine h.2 (Fin.succ (0 : Fin 1)) ⟨c, hbc.le, le_rfl⟩ x ρ ⟨hρ, le_rfl⟩ fun y _ s hs => ?_
  rcases le_total b s with hb | hb
  · exact ⟨Fin.succ (0 : Fin 1), y, ⟨hb, hs.2⟩, .refl _, hR y⟩
  · exact ⟨Fin.castSucc (0 : Fin 1), y, ⟨le_trans (by linarith : a ≤ c - ρ ^ 2) hs.1, hb⟩,
      IsAncestor.next (F := cons (isRicciFlowOn_of_flat hg hab)
        (ofFlow (isRicciFlowOn_of_flat hg hbc)) rfl (IsClosing.top M) fun _ _ _ => rfl)
        (i := (0 : Fin 1)) (x := (⟨y, trivial⟩ : (⊤ : TopologicalSpace.Opens M))) (.refl _), hR y⟩

/-- For every constant `κ` there is a small flat torus that is collapsed. -/
theorem exists_not_isNoncollapsed (κ : ℝ) (hρ : 0 < ρ) :
    ∃ F : SurgeryFlow.{0}, ¬ F.IsNoncollapsed κ ρ := by
  rcases le_or_gt κ 0 with hκ | hκ
  · exact ⟨ofFlow (isRicciFlowOn_of_flat (hasConstantCurvature_flatTorus 3) one_pos),
      fun h => hκ.not_gt h.1⟩
  have := isFiniteMeasure_volumeMeasure (Manifold.FlatTorus.metric 3)
  set V := (Riemannian.volumeMeasure (Manifold.FlatTorus.metric 3) univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hc : 0 < min 1 (κ * ρ ^ 3 / (V + 1)) := lt_min one_pos (by positivity)
  set c := min 1 (κ * ρ ^ 3 / (V + 1))
  have hf : HasConstantCurvature (scaleMetric (Manifold.FlatTorus.metric 3) c) 0 := by
    simpa using (hasConstantCurvature_flatTorus 3).scaleMetric hc
  refine ⟨ofFlow (isRicciFlowOn_of_flat hf (pow_pos hρ 2)), fun h => ?_⟩
  have h1 := (le_volumeMeasure hf (pow_pos hρ 2) h hρ (by simp) 0).trans
    (measure_mono (subset_univ _))
  rw [volumeMeasure_scaleMetric hc, Measure.smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_toReal (measure_ne_top (Riemannian.volumeMeasure _) univ),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : √c ^ 3 ≤ κ * ρ ^ 3 / (V + 1) := calc
    √c ^ 3 ≤ √c ^ 2 := pow_le_pow_of_le_one (Real.sqrt_nonneg c)
      (Real.sqrt_le_one.2 (min_le_left _ _)) (by norm_num)
    _ ≤ _ := (Real.sq_sqrt hc.le).trans_le (min_le_right _ _)
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 hV)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
  linarith [mul_pos hκ (pow_pos hρ 3)]

/-- **A ball with new points does not count.** A flat torus does not change, except that at some
time a ball is cut out of it and filled in again. Later the volume of a ball is too small, but some
of its points have met the surgery, and the flow is noncollapsed. -/
theorem exists_volumeMeasure_lt : ∃ (F : SurgeryFlow.{0}) (κ ρ : ℝ), F.IsNoncollapsed κ ρ ∧
    ∃ (j : Fin (F.card + 1)) (t : Icc (F.start j) (F.finish j)) (x : F.carrier j), ∃ r ∈ Ioc 0 ρ,
      F.start 0 ≤ t - r ^ 2 ∧ (∀ i s z, curvatureNorm (F.metric i s) z ≤ (r ^ 2)⁻¹) ∧
        Riemannian.volumeMeasure (F.metric j t) (Riemannian.ball (F.metric j t) x r) <
          ENNReal.ofReal (κ * r ^ 3) :=
  have : ConnectedSpace (Manifold.FlatTorus 3) :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  exists_isNoncollapsed_refilled (hasConstantCurvature_flatTorus 3)

/-- The Ricci flows of round spheres are noncollapsed on all scales, with the same constant. -/
theorem exists_forall_sphere : ∃ κ, ∀ {g : ℝ → RiemannianMetric 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)} {a b : ℝ}
      (hg : IsRicciFlowOn g (Icc a b)),
    (∀ t ∈ Icc a b, ∃ c > 0, g t = scaleMetric (sphereRoundMetric 3) c) →
      ∀ ρ, (ofFlow hg).IsNoncollapsed κ ρ := by
  obtain ⟨κ, hκ, h⟩ := exists_mul_pow_le_volume (sphereRoundMetric 3) one_pos
  refine ⟨κ, fun {g a b} hg hc ρ => (ofFlow_iff hg).2 ⟨hκ, fun t ht x r hr _ H => ?_⟩⟩
  obtain ⟨c, hc0, hc⟩ := hc t ht
  have hs : 0 < √c := Real.sqrt_pos.2 hc0
  have h1 := H x (mem_ball_self _ x hr.1) t (right_mem_Icc.2 (sub_le_self _ (sq_nonneg r)))
  rw [hc, ((hasConstantCurvature_sphereRoundMetric 3).scaleMetric hc0).curvatureNorm_eq,
    abs_of_pos (one_div_pos.2 hc0)] at h1
  have h2 : r / √c ≤ 1 := by
    rw [div_le_one hs]
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : 1 ≤ √(2 * (3 : ℕ) * ((3 : ℕ) - 1)) := Real.one_le_sqrt.2 (by norm_num)
    have h4 := (mul_le_mul_of_nonneg_right h3 (one_div_pos.2 hc0).le).trans h1
    rwa [one_mul, one_div, inv_le_inv₀ hc0 (pow_pos hr.1 2)] at h4
  have h3 := ball_scaleMetric (g := sphereRoundMetric 3) hc0 x (r / √c)
  rw [mul_div_cancel₀ _ hs.ne'] at h3
  rw [hc, h3, volumeMeasure_scaleMetric hc0, Measure.smul_apply, smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_right (h x _ ⟨div_pos hr.1 hs, h2⟩) _)
  rw [← ENNReal.ofReal_mul (by positivity), div_pow, mul_left_comm,
    mul_div_cancel₀ _ (pow_pos hs 3).ne']

end Published5.RicciSurgery.SurgeryFlow.IsNoncollapsed
