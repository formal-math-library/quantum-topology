/-
Tests of strong necks.
-/
import Canon.Lemmas.Published5.NeckFlow
import Canon.Lemmas.Published5.NeckPast
import Canon.Lemmas.Published5.RoundNeck
import Canon.Published5.RicciSurgery.Ancestor.Sanity
import Canon.Published5.RicciSurgery.Neck.Sanity
import Canon.Published5.RicciSurgery.StrongNeck

/-!
# Tests for `Published5.RicciSurgery.SurgeryFlow.IsStrongNeck`
-/

namespace Published5.RicciSurgery.SurgeryFlow.IsStrongNeck

universe u

open scoped Manifold ContDiff
open Riemannian Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- In a Ricci flow without surgery a neck of scalar curvature one is strong if it has shrunk like
the cylinder since the time `-1`. -/
theorem ofFlow {ε : ℝ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : ℝ → RiemannianMetric 3 M} (hg : IsRicciFlowOn g (Icc (-1) 0)) {x : M}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (hn : IsNeck ε (g 0) x e)
    (hR : scalarCurvature (g 0) x = 1)
    (h : ∀ s ∈ Icc (-1) 0, IsCloseOn ε (shrinkingCylinder s) (chartMetric (g s).inner e) e.target) :
    (ofFlow hg).IsStrongNeck ε 0 ⟨0, neg_one_lt_zero.le, le_rfl⟩ x e := by
  refine ⟨hn, fun s hs => ?_⟩
  have hs' : 0 + s / scalarCurvature (g 0) x = s := by rw [hR, div_one, zero_add]
  refine ⟨0, hs'.symm ▸ hs, e, hn.mem_maximalAtlas, rfl, fun y _ => .refl _, ?_⟩
  change IsCloseOn _ _ (fun y => scalarCurvature (g 0) x •
    chartMetric (g (0 + s / scalarCurvature (g 0) x)).inner e y) _
  simpa only [hR, one_smul, div_one, zero_add] using h s hs

/-- In a Ricci flow without surgery the strong necks are those of Morgan and Tian: necks that have
shrunk like the cylinder for the time `1 / R`. -/
theorem ofFlow_iff {ε a b : ℝ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : ℝ → RiemannianMetric 3 M} (hg : IsRicciFlowOn g (Icc a b)) {t : Icc a b} {x : M}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} :
    (SurgeryFlow.ofFlow hg).IsStrongNeck ε 0 t x e ↔ IsNeck ε (g t) x e ∧
      a ≤ t - 1 / scalarCurvature (g t) x ∧ ∀ s ∈ Icc (-1) 0, IsCloseOn ε (shrinkingCylinder s)
        (fun y => scalarCurvature (g t) x •
          chartMetric (g (t + s / scalarCurvature (g t) x)).inner e y) e.target := by
  refine ⟨fun h => ⟨h.isNeck, ?_, fun s hs => ?_⟩, fun ⟨hn, ha, h⟩ => ⟨hn, fun s hs => ?_⟩⟩
  · obtain ⟨i, hi, -⟩ := h.exists_isCloseOn (-1) ⟨le_rfl, by norm_num⟩
    rw [neg_div, ← sub_eq_add_neg] at hi
    exact hi.1
  · obtain ⟨i, -, f, -, -, hf, h1⟩ := h.exists_isCloseOn s hs
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hn : IsNeck ε (g t) x e := h.isNeck
    refine isCloseOn_of_eqOn_right (isMetricOn_shrinkingCylinder_target hn hs.2) ?_ h1
    exact fun y hy => congrArg _ (chartMetric_eq_of_eqOn_symm e.open_target (fun z hz =>
      eq_of_heq (Sigma.mk.inj ((hf z hz).eq_of_fst_eq rfl)).2) hy)
  · have hR := hn.scalarCurvature_pos
    have h1 : -1 / scalarCurvature (g t) x ≤ s / scalarCurvature (g t) x :=
      div_le_div_of_nonneg_right hs.1 hR.le
    have h2 := div_nonpos_of_nonpos_of_nonneg hs.2 hR.le
    rw [neg_div] at h1
    have h3 : t + s / scalarCurvature (g t) x ∈ Icc a b := ⟨by linarith, by linarith [t.2.2]⟩
    exact ⟨0, h3, e, hn.mem_maximalAtlas, rfl, fun y _ => .refl _, h s hs⟩

/-- There are strong necks of all precisions in closed manifolds. -/
theorem exists_isStrongNeck {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : SurgeryFlow.{0}) (t : Icc (F.start 0) (F.finish 0)) (x : F.carrier 0)
      (e : OpenPartialHomeomorph (F.carrier 0) (EuclideanSpace ℝ (Fin 3))),
        F.IsStrongNeck ε 0 t x e := by
  obtain ⟨M, _, _, _, _, _, g, x, e, hg, hn, hR, h⟩ := exists_isNeck_isCloseOn hε
  exact ⟨.ofFlow hg, ⟨0, neg_one_lt_zero.le, le_rfl⟩, x, e, .ofFlow hg hn hR h⟩

/-- A neck need not be strong, however long the flow has lasted: the points near an equator of a
shrinking round three-sphere form a neck of low precision, but the sphere shrinks in all directions,
unlike the cylinder. -/
theorem exists_isNeck_not :
    ∃ (F : SurgeryFlow.{0}) (t : Icc (F.start 0) (F.finish 0)) (x : F.carrier 0)
      (e : OpenPartialHomeomorph (F.carrier 0) (EuclideanSpace ℝ (Fin 3))),
        IsNeck (7 / 2) (F.metric 0 t) x e ∧
          F.start 0 ≤ t - 1 / scalarCurvature (F.metric 0 t) x ∧
            ¬ F.IsStrongNeck (7 / 2) 0 t x e := by
  obtain ⟨x, e, hn, hx⟩ := exists_isNeck_roundSphere
  have h0 : (6 : ℝ) - 4 * 0 = 6 := by norm_num
  have hR : scalarCurvature (scaleMetric (sphereRoundMetric 3) 6) x = 1 := by
    rw [scalarCurvature_roundSphere x (by norm_num), div_self (by norm_num)]
  have hg := isRicciFlowOn_roundSphere (a := -1) (b := 0) (c := 6) (by norm_num) (by norm_num)
  have hn' : IsNeck (7 / 2) (scaleMetric (sphereRoundMetric 3) (6 - 4 * 0)) x e := by rwa [h0]
  refine ⟨.ofFlow hg, ⟨0, neg_one_lt_zero.le, le_rfl⟩, x, e, hn', ?_, fun h => ?_⟩
  · show (-1 : ℝ) ≤ 0 - 1 / scalarCurvature (scaleMetric (sphereRoundMetric 3) (6 - 4 * 0)) x
    rw [h0, hR]
    norm_num
  · have h1 := ((ofFlow_iff hg).1 h).2.2 (-1) ⟨le_rfl, by norm_num⟩
    have h2 := sq_sub_le_of_isCloseOn
      (isMetricOn_shrinkingCylinder_target hn (neg_one_lt_zero.le : (-1 : ℝ) ≤ 0)) h1
        (e.map_source hn.mem_source) (e x) (e x)
    have h3 : (6 : ℝ) - 4 * (0 + -1 / 1) = 10 := by norm_num
    simp only [h0, hR, h3] at h2
    rw [one_smul, chartMetric_scaleMetric (by norm_num), hx] at h2
    norm_num [cylinder, shrinkingCylinder_apply, innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq,
      hn.norm_eq_one] at h2

variable {F : SurgeryFlow.{u}} {ε : ℝ} {j : Fin (F.card + 1)} {t : Icc (F.start j) (F.finish j)}
  {x : F.carrier j} {e : OpenPartialHomeomorph (F.carrier j) (EuclideanSpace ℝ (Fin 3))}

/-- A metric of constant curvature at most zero, such as that of a flat torus, contains no strong
necks. -/
theorem not_of_hasConstantCurvature {κ : ℝ} (hg : HasConstantCurvature (F.metric j t) κ)
    (hκ : κ ≤ 0) : ¬ F.IsStrongNeck ε j t x e := fun h =>
  IsNeck.not_of_hasConstantCurvature hg hκ h.isNeck

/-- If there is a strong neck with scalar curvature `R` at its centre, then the flow started at
least the time `1 / R` before. -/
theorem start_zero_le (h : F.IsStrongNeck ε j t x e) :
    F.start 0 ≤ t - 1 / scalarCurvature (F.metric j t) x := by
  obtain ⟨i, hi, -⟩ := h.exists_isCloseOn (-1) ⟨le_rfl, by norm_num⟩
  rw [neg_div, ← sub_eq_add_neg] at hi
  exact (F.strictMono_start.monotone (Fin.zero_le i)).trans hi.1

/-- The points of a strong neck have ancestors at all times since `t - 1 / R`. -/
theorem exists_isAncestor (h : F.IsStrongNeck ε j t x e) {s : ℝ}
    (hs : s ∈ Icc (t - 1 / scalarCurvature (F.metric j t) x) (t : ℝ)) {p : F.carrier j}
    (hp : p ∈ e.source) :
    ∃ i, s ∈ Icc (F.start i) (F.finish i) ∧ ∃ q, F.IsAncestor ⟨i, q⟩ ⟨j, p⟩ := by
  have hR := h.isNeck.scalarCurvature_pos
  set R := scalarCurvature (F.metric j t) x
  have h1 : (t - 1 / R) * R ≤ s * R := mul_le_mul_of_nonneg_right hs.1 hR.le
  rw [sub_mul, one_div_mul_cancel hR.ne'] at h1
  obtain ⟨i, hi, f, -, -, hf, -⟩ := h.exists_isCloseOn ((s - t) * R)
    ⟨by linarith, by nlinarith [hs.2]⟩
  rw [mul_div_cancel_right₀ _ hR.ne', add_sub_cancel] at hi
  exact ⟨i, hi, _, e.left_inv hp ▸ hf (e p) (e.map_source hp)⟩

end Published5.RicciSurgery.SurgeryFlow.IsStrongNeck
