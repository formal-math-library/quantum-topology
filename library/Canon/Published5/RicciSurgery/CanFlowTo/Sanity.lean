/-
Tests of surgical solutions of the Ricci flow.
-/
import Canon.Lemmas.Published5.CutBall
import Canon.Lemmas.Published5.ScalarLowerBound
import Canon.Published5.RicciSurgery.CanFlowTo
import Canon.Published5.RicciSurgery.Removable.Sanity
import Canon.Published5.RicciSurgery.SurgeryFlow.Sanity

/-!
# Tests for `Published5.RicciSurgery.CanFlowTo`
-/

namespace Published5.RicciSurgery

universe u

open scoped Manifold ContDiff
open Metric Riemannian Set TopologicalSpace

namespace SurgeryFlow.IsSurgicalSolution

/-- Every closed three-manifold has a surgical solution with a surgery: a ball is cut out and glued
back. -/
theorem exists_card_pos {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
    (g : RiemannianMetric 3 M) (a : ℝ) :
    ∃ F : SurgeryFlow.{0}, F.IsSurgicalSolution ∧ 0 < F.card ∧ (∀ i, Nonempty (F.carrier i)) ∧
      F.start 0 = a ∧ ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ F.carrier 0, IsIsometry g (F.metric 0 a) f := by
  obtain ⟨b, hb, h, hh, h0⟩ := exists_isRicciFlowOn_Icc g a
  obtain ⟨ρ, K, e, c, hK⟩ := exists_isCapped_of_nonempty M (Fin 1)
  have h1 : a < (a + b) / 2 := by linarith
  have h2 : (a + b) / 2 < b := by linarith
  have hh1 : IsRicciFlowOn h (Icc a ((a + b) / 2)) :=
    hh.mono (Icc_subset_Icc_right h2.le) ordConnected_Icc
      ⟨a, left_mem_Icc.2 h1.le, _, right_mem_Icc.2 h1.le, h1.ne⟩
  have hh2 : IsRicciFlowOn h (Icc ((a + b) / 2) b) :=
    hh.mono (Icc_subset_Icc_left h1.le) ordConnected_Icc
      ⟨_, left_mem_Icc.2 h2.le, b, right_mem_Icc.2 h2.le, h2.ne⟩
  refine ⟨cons hh1 (ofFlow hh2) rfl (φ := (Subtype.val : K → M)) ⟨1, ρ, _, _, hK⟩ fun p v w => rfl,
    ⟨Fin.cases (isRemovable_of_isCapped hK) fun i => i.elim0,
      Fin.cases (fun m hm => hm) fun i => i.elim0⟩,
    zero_lt_one, Fin.cases ‹_› fun _ => ‹Nonempty M›, rfl, Diffeomorph.refl _ _ _, fun x v w => ?_⟩
  change (h a).inner x (mfderiv (𝓡 3) (𝓡 3) id x v) (mfderiv (𝓡 3) (𝓡 3) id x w) = _
  rw [mfderiv_id, h0]
  rfl

variable {F : SurgeryFlow.{u}} {m : ℝ}

/-- If the scalar curvature is at least `m` at the beginning of a surgical solution, then it is at
least `m / (1 - 2 m t / 3)` after the time `t`, and `1 - 2 m t / 3` is positive as long as there is
something left. -/
theorem div_le_scalarCurvature (hF : F.IsSurgicalSolution)
    (hm : ∀ x, m ≤ scalarCurvature (F.metric 0 (F.start 0)) x) (i : Fin (F.card + 1)) {t : ℝ}
    (ht : t ∈ Icc (F.start i) (F.finish i)) (x : F.carrier i) :
    2 / 3 * m * (t - F.start 0) < 1 ∧
      m / (1 - 2 / 3 * m * (t - F.start 0)) ≤ scalarCurvature (F.metric i t) x := by
  -- the bound passes from the beginning of a flow to its other times
  have key (i : Fin (F.card + 1)) (h1 : 2 / 3 * m * (F.start i - F.start 0) < 1)
      (h2 : ∀ x, m / (1 - 2 / 3 * m * (F.start i - F.start 0)) ≤
        scalarCurvature (F.metric i (F.start i)) x) {t : ℝ} (ht : t ∈ Icc (F.start i) (F.finish i))
      (x : F.carrier i) : 2 / 3 * m * (t - F.start 0) < 1 ∧
        m / (1 - 2 / 3 * m * (t - F.start 0)) ≤ scalarCurvature (F.metric i t) x := by
    have : Nonempty (F.carrier i) := ⟨x⟩
    simp only [scalarCurvature.eq_scal] at h2 ⊢
    set D := 1 - 2 / 3 * m * (F.start i - F.start 0) with hD
    have hD0 : 0 < D := sub_pos.2 h1
    have h3 := mul_sub_lt_one (F.isRicciFlowOn i) h2
    have h4 : 2 / 3 * m * (t - F.start i) < D := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_one hD0] at h3
      rcases le_or_gt m 0 with h | h
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    have h5 : 2 / 3 * (m / D) * (t - F.start i) < 1 := by
      rwa [mul_div_assoc', div_mul_eq_mul_div, div_lt_one hD0]
    refine ⟨by linarith, le_of_eq_of_le ?_ (div_le_scal (F.isRicciFlowOn i) h2 ht h5 x)⟩
    have h6 : 1 - 2 / 3 * m * (t - F.start 0) = D - 2 / 3 * m * (t - F.start i) := by ring
    have h7 := (sub_pos.2 h4).ne'
    rw [h6, div_div, mul_one_sub]
    congr 2
    field_simp
  induction i using Fin.induction generalizing t with
  | zero => exact key 0 (by simp) (by simpa using hm) ht x
  | succ i ih =>
    have hy : Nonempty (F.carrier i.castSucc) := by
      by_contra hy
      rw [not_nonempty_iff] at hy
      exact (lt_add_one _).not_ge (hF.le_scalarCurvature i _ isEmptyElim x)
    obtain ⟨y⟩ := hy
    have hs : F.finish i.castSucc ∈ Icc (F.start i.castSucc) (F.finish i.castSucc) := by
      obtain ⟨s, hs, -⟩ := (F.isRicciFlowOn i.castSucc).nontrivial
      exact right_mem_Icc.2 (hs.1.trans hs.2)
    refine key i.succ (F.start_succ i ▸ (ih hs y).1) (hF.le_scalarCurvature i _ fun z => ?_) ht x
    exact F.start_succ i ▸ (ih hs z).2

/-- Lower bounds of the scalar curvature persist. -/
theorem le_scalarCurvature_of_le (hF : F.IsSurgicalSolution)
    (hm : ∀ x, m ≤ scalarCurvature (F.metric 0 (F.start 0)) x) (i : Fin (F.card + 1)) {t : ℝ}
    (ht : t ∈ Icc (F.start i) (F.finish i)) (x : F.carrier i) :
    m ≤ scalarCurvature (F.metric i t) x := by
  obtain ⟨h1, h2⟩ := hF.div_le_scalarCurvature hm i ht x
  refine le_trans ?_ h2
  have h3 : F.start 0 ≤ t := (F.strictMono_start.monotone (Fin.zero_le i)).trans ht.1
  rw [le_div_iff₀ (sub_pos.2 h1)]
  nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.2 h3)]

/-- If the scalar curvature is at least `m > 0` at the beginning, then nothing is left after the
time `3 / (2 m)`. -/
theorem isEmpty_of_le (hF : F.IsSurgicalSolution) (hm0 : 0 < m)
    (hm : ∀ x, m ≤ scalarCurvature (F.metric 0 (F.start 0)) x)
    (h : F.start 0 + 3 / (2 * m) ≤ F.finish (Fin.last F.card)) : IsEmpty
      (F.carrier (Fin.last _)) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, -⟩ := (F.isRicciFlowOn (Fin.last F.card)).nontrivial
  refine (hF.div_le_scalarCurvature hm _ (right_mem_Icc.2 (hs.1.trans hs.2)) x).1.not_ge ?_
  calc 1 = 2 / 3 * m * (3 / (2 * m)) := by field_simp
    _ ≤ _ := by gcongr; linarith

/-- The flat three-torus cannot be thrown away. -/
theorem kept_ne_bot (hF : F.IsSurgicalSolution) {i : Fin F.card}
    (f : Manifold.FlatTorus 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ F.carrier i.castSucc) : F.kept i ≠ ⊥ := by
  intro h
  have hr := hF.isRemovable i
  have h1 : Opens.interior ((⊥ : Opens (F.carrier i.castSucc)) : Set (F.carrier i.castSucc))ᶜ = ⊤ :=
    Opens.ext (by simp)
  rw [h, h1] at hr
  exact IsRemovable.not_top f hr

end SurgeryFlow.IsSurgicalSolution

namespace CanFlowTo

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
  {a T : ℝ}

/-- Every closed Riemannian three-manifold flows for some time. -/
theorem exists_canFlowTo (g : RiemannianMetric 3 M) (a : ℝ) : ∃ T > a, CanFlowTo T g a := by
  obtain ⟨b, hb, h, hh, h0⟩ := exists_isRicciFlowOn_Icc g a
  refine ⟨b, hb, .ofFlow hh, ⟨fun i => i.elim0, fun i => i.elim0⟩, rfl, rfl,
    Diffeomorph.refl _ _ _, fun x v w => ?_⟩
  change (h a).inner x (mfderiv (𝓡 3) (𝓡 3) id x v) (mfderiv (𝓡 3) (𝓡 3) id x w) = _
  rw [mfderiv_id, h0]
  rfl

/-- A flow takes some time. -/
theorem lt (h : CanFlowTo T g a) : a < T := by
  obtain ⟨F, -, rfl, rfl, -⟩ := h
  exact (F.strictMono_start.monotone (Fin.zero_le _)).trans_lt (F.start_lt_finish _)

/-- The round three-sphere flows to every later time: before it shrinks to a point, it is thrown
away. -/
theorem roundSphere (hT : 0 < T) : CanFlowTo T (sphereRoundMetric 3) 0 := by
  let N : Opens (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := ⊥
  have hN : IsEmpty N := isEmpty_coe_sort.2 rfl
  obtain ⟨g', -⟩ := exists_metric_restrict (sphereRoundMetric 3) N
  have h0 : 0 < min (T / 2) (1 / 8) := lt_min (half_pos hT) (by norm_num)
  have h1 : min (T / 2) (1 / 8) < T := (min_le_left _ _).trans_lt (half_lt_self hT)
  have hg : IsRicciFlowOn (homotheticFlow (sphereRoundMetric 3) 1) (Icc 0 (min (T / 2) (1 / 8))) :=
    isRicciFlowOn_homotheticFlow (hasConstantCurvature_sphereRoundMetric 3) ordConnected_Icc
      ⟨0, left_mem_Icc.2 h0.le, _, right_mem_Icc.2 h0.le, h0.ne⟩ fun t ht => by
        norm_num
        linarith [ht.2.trans (min_le_right _ _)]
  have hg' : IsRicciFlowOn (fun _ => g') (Icc (min (T / 2) (1 / 8)) T) := isRicciFlowOn_of_isEmpty _
    ordConnected_Icc ⟨_, left_mem_Icc.2 h1.le, T, right_mem_Icc.2 h1.le, h1.ne⟩
  have hr : IsRemovable
    (Opens.interior (N : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1))ᶜ) := by
    rw [show Opens.interior
      (N : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1))ᶜ = ⊤ from
      Opens.ext (by simp [N])]
    exact isRemovable_top_iff.2 fun C hC hC' =>
      .inl (isSphericalSpaceForm_of_isClosed hC hC'.nonempty)
  refine ⟨.cons hg (.ofFlow hg') rfl (K := N) (φ := id)
    (.of_isClosed isClosed_empty (fun p => p.2.elim) Function.bijective_id) fun p => p.2.elim,
    ⟨Fin.cases hr fun i => i.elim0, Fin.cases (fun m _ x => x.2.elim) fun i => i.elim0⟩, rfl, rfl,
    Diffeomorph.refl _ _ _, fun x v w => ?_⟩
  change (homotheticFlow (sphereRoundMetric 3) 1 0).inner x (mfderiv (𝓡 3) (𝓡 3) id x v)
    (mfderiv (𝓡 3) (𝓡 3) id x w) = _
  rw [mfderiv_id, homotheticFlow, scaleMetric_inner (by norm_num)]
  norm_num

end CanFlowTo

end Published5.RicciSurgery
