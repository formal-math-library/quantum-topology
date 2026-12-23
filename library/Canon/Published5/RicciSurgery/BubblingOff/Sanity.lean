/-
Tests of Ricci flows with bubbling-off.
-/
import Canon.Lemmas.Published5.CutBall
import Canon.Lemmas.Published5.FlatFlow
import Canon.Lemmas.Published5.Normalised
import Canon.Lemmas.Published5.PinchedConstant
import Canon.Lemmas.Published5.RoundFlow
import Canon.Lemmas.Published5.ScaledVolume
import Canon.Published5.RicciSurgery.BubblingOff
import Canon.Published5.RicciSurgery.CanFlowTo.Sanity
import Canon.Published5.RicciSurgery.CanonicalNeighbourhood.Sanity
import Canon.Published5.RicciSurgery.Noncollapsed.Sanity
import Canon.Published5.RicciSurgery.Surgery.Sanity

/-!
# Tests for `Published5.RicciSurgery.SurgeryFlow.IsBubblingOff`
-/

namespace Published5.RicciSurgery.SurgeryFlow.IsBubblingOff

universe u

open scoped Manifold ContDiff
open Metric Riemannian Set TopologicalSpace

/-- A large round three-sphere with a normalised metric shrinks until its scalar curvature reaches a
threshold, and then it is thrown away. -/
theorem exists_sphere {ε δ δ' : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδ' : 0 < δ') :
    ∃ (F : SurgeryFlow.{0}) (C r h Θ κ : ℝ) (k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))),
      F.IsBubblingOff ε C r δ δ' h Θ κ k ∧ F.card = 1 ∧ IsEmpty (F.carrier (Fin.last _)) ∧
        F.start 0 = 0 ∧ IsNormalised (F.metric 0 0) ∧
          Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ F.carrier 0) := by
  have := connectedSpace_sphere
  let _ : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := borel _
  have : BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := ⟨rfl⟩
  obtain ⟨c₀, -, hn⟩ := exists_forall_isNormalised (sphereRoundMetric 3)
  obtain ⟨D, hD, hball⟩ := exists_ball_eq_univ (sphereRoundMetric 3)
  obtain ⟨k, hk, -⟩ := exists_isStandardCap 1
  set c := max c₀ 1
  have hc1 : 1 ≤ c := le_max_right _ _
  set Θ := 100 / δ ^ 2 with hΘ
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hΘ1 : 100 ≤ Θ := (le_div_iff₀ (by positivity)).2 (by nlinarith)
  set b := (c - 6 / Θ) / 4 with hb
  have h6 : 0 < 6 / Θ := by positivity
  have h6' : 6 / Θ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hb0 : 0 < b := by linarith
  have hbc : c - 4 * b = 6 / Θ := by linarith
  obtain ⟨κ, hκ, hvol⟩ := exists_forall_scaleMetric_le_volume (sphereRoundMetric 3) h6 one_pos
  have hg := isRicciFlowOn_roundSphere hb0 (c := c) (by linarith)
  let N : Opens (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := ⊥
  have hN : IsEmpty N := isEmpty_coe_sort.2 rfl
  obtain ⟨g', -⟩ := exists_metric_restrict (sphereRoundMetric 3) N
  have hg' : IsRicciFlowOn (fun _ => g') (Icc b (b + 1)) := isRicciFlowOn_of_isEmpty _
    ordConnected_Icc ⟨b, by simp, b + 1, by simp, by simp⟩
  have hcl : IsClosing (K := N) (id : N → N) :=
    .of_isClosed isClosed_empty (fun p => p.2.elim) Function.bijective_id
  let F : SurgeryFlow.{0} := .cons hg (.ofFlow hg') rfl (K := N) (φ := id) hcl fun p => p.2.elim
  have hr : IsRemovable
      (Opens.interior (N : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1))ᶜ) := by
    rw [show Opens.interior
      (N : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1))ᶜ = ⊤ from
      Opens.ext (by simp [N])]
    exact isRemovable_top_iff.2 fun C hC hC' =>
      .inl (isSphericalSpaceForm_of_isClosed hC hC'.nonempty)
  have hs (t : Icc 0 b) : 6 / Θ ≤ c - 4 * t := by linarith [t.2.2]
  have hs0 (t : Icc 0 b) : 0 < c - 4 * t := h6.trans_le (hs t)
  have hcurv (t : Icc 0 b) : HasConstantCurvature (scaleMetric (sphereRoundMetric 3) (c - 4 * t))
      (1 / (c - 4 * t)) := (hasConstantCurvature_sphereRoundMetric 3).scaleMetric (hs0 t)
  have hR (t : Icc 0 b) (x) :
      scalarCurvature (scaleMetric (sphereRoundMetric 3) (c - 4 * t)) x = 6 / (c - 4 * t) :=
    scalarCurvature_roundSphere x (hs0 t)
  have hRΘ (t : Icc 0 b) : 6 / (c - 4 * t) ≤ Θ := by
    rw [div_le_comm₀ (hs0 t) (by positivity)]
    exact hs t
  have hC : 2 ≤ D * √6 + 2 := le_add_of_nonneg_left (by positivity)
  have hsurg : IsSurgery 1 δ δ' (δ / 2) Θ k (scaleMetric (sphereRoundMetric 3) (c - 4 * b)) g'
      (fun i : Fin 0 => i.elim0) (K := N) (id : N → N) (fun i : Fin 0 => i.elim0) := by
    have hb' : b ∈ Icc 0 b := right_mem_Icc.2 hb0.le
    have hRb (x) : scalarCurvature (scaleMetric (sphereRoundMetric 3) (c - 4 * b)) x = Θ := by
      rw [hR ⟨b, hb'⟩, hbc, div_div_cancel₀ (by norm_num)]
    obtain ⟨x⟩ := connectedSpace_sphere.toNonempty
    refine ⟨⟨one_pos, hδ', half_pos hδ, by positivity⟩, ⟨by linarith, ?_⟩, ⟨⟨x, hRb x⟩, ?_⟩,
      inferInstance, fun i => i.elim0, isCapped_of_isClopen ?_ _ (K := N) isClosed_empty
        (fun p => p.2.elim) Function.bijective_id _, fun x _ => ?_, hr, fun p => p.2.elim, hk,
      fun i => i.elim0, fun q => q.2.elim⟩
    · rw [hΘ, div_pow, inv_div, mul_div_assoc', div_lt_div_iff_of_pos_right (by positivity)]
      norm_num
    · rintro _ ⟨x, rfl⟩
      exact (hRb x).le
    · exact Real.one_lt_exp_iff.2 (by positivity)
    · rw [hRb]
      norm_num
      linarith
  refine ⟨F, D * √6 + 2, 1, δ / 2, Θ, κ, k, ⟨⟨Fin.cases hr fun i => i.elim0, Fin.cases
    (fun m _ x => x.2.elim) fun i => i.elim0⟩, Fin.cases (fun t => ?_) fun _ t => ?_,
      Fin.cases (fun t x => ?_) fun _ _ x => x.2.elim,
      Fin.cases ⟨0, _, _, hsurg, fun _ _ i => i.elim0⟩ fun i => i.elim0,
      Fin.cases (fun t x _ => ?_) fun _ _ x => x.2.elim,
      hκ, Fin.cases (fun t x r hr' _ => ?_) fun _ _ x => x.2.elim⟩, rfl, hN, rfl, ?_,
        ⟨Diffeomorph.refl _ _ _⟩⟩
  · change IsNormalised (scaleMetric (sphereRoundMetric 3) (c - 4 * 0))
    rw [mul_zero, sub_zero]
    exact hn c (le_max_left _ _)
  · exact isPinchedTowardPositive_of_hasConstantCurvature (hcurv t) (one_div_pos.2 (hs0 t)).le t.2.1
  · exact ⟨fun x => x.2.elim, fun x => x.2.elim⟩
  · exact (hR t x).trans_le (hRΘ t)
  · have : ConnectedSpace (F.carrier 0) := connectedSpace_sphere
    have h1 := ball_scaleMetric (g := sphereRoundMetric 3) (hs0 t) x D
    refine ⟨univ, .of_hasConstantCurvature (hcurv t) (one_div_pos.2 (hs0 t))
      (mul_pos (Real.sqrt_pos.2 (hs0 t)) hD) (h1.trans (hball x)) (by linarith) ?_ hε⟩
    rw [← div_eq_mul_one_div, Real.sqrt_div (by norm_num), mul_comm (√_) D, mul_assoc,
      mul_div_cancel₀ _ (Real.sqrt_pos.2 (hs0 t)).ne']
    linarith
  · exact hvol _ (hs t) x r hr'

/-- A round three-sphere shrinks without surgery as long as its scalar curvature does not exceed the
threshold, and no longer. -/
theorem exists_forall_sphere {ε c T : ℝ} (hε : 0 < ε) (hT : 0 < T) (hc : 4 * T < c) : ∃ C κ : ℝ,
    ∀ (r δ δ' h Θ : ℝ) (k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))),
      (ofFlow (isRicciFlowOn_roundSphere hT hc)).IsBubblingOff ε C r δ δ' h Θ κ k ↔
        6 / (c - 4 * T) ≤ Θ := by
  have := connectedSpace_sphere
  let _ : MeasurableSpace (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := borel _
  have : BorelSpace (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := ⟨rfl⟩
  obtain ⟨D, hD, hball⟩ := exists_ball_eq_univ (sphereRoundMetric 3)
  obtain ⟨κ, hκ, hvol⟩ :=
    exists_forall_scaleMetric_le_volume (sphereRoundMetric 3) (sub_pos.2 hc) one_pos
  have hs (t : Icc 0 T) : c - 4 * T ≤ c - 4 * t := by linarith [t.2.2]
  have hs0 (t : Icc 0 T) : 0 < c - 4 * t := (sub_pos.2 hc).trans_le (hs t)
  have hcurv (t : Icc 0 T) : HasConstantCurvature (scaleMetric (sphereRoundMetric 3) (c - 4 * t))
      (1 / (c - 4 * t)) := (hasConstantCurvature_sphereRoundMetric 3).scaleMetric (hs0 t)
  have hR (t : Icc 0 T) (x) :
      scalarCurvature (scaleMetric (sphereRoundMetric 3) (c - 4 * t)) x = 6 / (c - 4 * t) :=
    scalarCurvature_roundSphere x (hs0 t)
  refine ⟨D * √6 + 2, κ, fun r δ δ' h Θ k => ⟨fun hF => ?_, fun hΘ => ⟨⟨fun i => i.elim0,
    fun i => i.elim0⟩, fun _ t => ?_, fun _ t x => ?_, fun i => i.elim0, fun _ t x _ => ?_, hκ,
      fun _ t x s hs' _ => hvol _ (hs t) x s hs'⟩⟩⟩
  · obtain ⟨x⟩ := connectedSpace_sphere.toNonempty
    exact (hR ⟨T, right_mem_Icc.2 hT.le⟩ x).ge.trans
      (hF.scalarCurvature_le 0 ⟨T, right_mem_Icc.2 hT.le⟩ x)
  · exact isPinchedTowardPositive_of_hasConstantCurvature (hcurv t) (one_div_pos.2 (hs0 t)).le t.2.1
  · exact (hR t x).trans_le
      ((div_le_div_of_nonneg_left (by norm_num) (sub_pos.2 hc) (hs t)).trans hΘ)
  · have hS (j) : ConnectedSpace ((ofFlow (isRicciFlowOn_roundSphere hT hc)).carrier j) :=
      connectedSpace_sphere
    have hC : 2 ≤ D * √6 + 2 := le_add_of_nonneg_left (by positivity)
    have h1 := ball_scaleMetric (g := sphereRoundMetric 3) (hs0 t) x D
    refine ⟨univ, .of_hasConstantCurvature (hcurv t) (one_div_pos.2 (hs0 t))
      (mul_pos (Real.sqrt_pos.2 (hs0 t)) hD) (h1.trans (hball x)) (by linarith) ?_ hε⟩
    rw [← div_eq_mul_one_div, Real.sqrt_div (by norm_num), mul_comm (√_) D, mul_assoc,
      mul_div_cancel₀ _ (Real.sqrt_pos.2 (hs0 t)).ne']
    linarith

variable {F : SurgeryFlow.{u}} {ε C r δ δ' h Θ κ T : ℝ}
  {k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))}

/-- A Ricci flow with bubbling-off from the time `0` on is a surgical solution. -/
theorem canFlowTo (hF : F.IsBubblingOff ε C r δ δ' h Θ κ k) (h0 : F.start 0 = 0) :
    CanFlowTo (F.finish (Fin.last F.card)) (F.metric 0 0) 0 := by
  refine ⟨F, hF.toIsSurgicalSolution, h0, rfl, Diffeomorph.refl _ _ _, fun x v w => ?_⟩
  change (F.metric 0 0).inner x (mfderiv (𝓡 3) (𝓡 3) id x v) (mfderiv (𝓡 3) (𝓡 3) id x w) = _
  rw [mfderiv_id]
  rfl

/-- If there are points of high curvature, then the constant `C` is more than one. -/
theorem one_lt (hF : F.IsBubblingOff ε C r δ δ' h Θ κ k) {j : Fin (F.card + 1)}
    {t : Icc (F.start j) (F.finish j)} {x : F.carrier j}
    (hx : (r ^ 2)⁻¹ ≤ scalarCurvature (F.metric j t) x) : 1 < C :=
  let ⟨_, hU⟩ := hF.exists_isCanonicalNeighbourhood j t x hx
  hU.one_lt

/-- Just before a surgery the scalar curvature reaches the threshold somewhere. -/
theorem exists_scalarCurvature_eq (hF : F.IsBubblingOff ε C r δ δ' h Θ κ k) (i : Fin F.card) :
    ∃ x, scalarCurvature (F.metric i.castSucc (F.finish i.castSucc)) x = Θ :=
  let ⟨_, _, _, hs, _⟩ := hF.exists_isSurgery i
  hs.isGreatest.1

/-- If the scalar curvature is at most `Θ / 2`, then it takes at least the time `1 / (2 C Θ)` until
the next surgery. -/
theorem one_le_mul (hF : F.IsBubblingOff ε C r δ δ' h Θ κ k) (hr : (r ^ 2)⁻¹ ≤ Θ / 2)
    (i : Fin F.card)
    (hi : ∀ x, scalarCurvature (F.metric i.castSucc (F.start i.castSucc)) x ≤ Θ / 2) :
    1 ≤ 2 * C * Θ * (F.finish i.castSucc - F.start i.castSucc) := by
  obtain ⟨x, hx⟩ := hF.exists_scalarCurvature_eq i
  set a := F.start i.castSucc
  set b := F.finish i.castSucc
  set f : ℝ → ℝ := fun s => scalarCurvature (F.metric i.castSucc s) x
  have hab : a < b := F.start_lt_finish _
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hΘ : 0 < Θ := by
    obtain ⟨_, _, _, hs, _⟩ := hF.exists_isSurgery i
    exact hs.pos.2.2.2
  have hC : 1 < C := hF.one_lt (t := ⟨b, hb⟩) (x := x) (hr.trans ((half_le_self hΘ.le).trans hx.ge))
  have hf (s) (hs : s ∈ Icc a b) : HasDerivWithinAt f (derivWithin f (Icc a b) s) (Icc a b) s := by
    have h1 := (F.isRicciFlowOn i.castSucc).hasDerivWithinAt_scal hs x
    have h2 : f = fun s => Global.scal (F.metric i.castSucc s) x :=
      funext fun s => scalarCurvature.eq_scal _ x
    exact h2 ▸ h1.differentiableWithinAt.hasDerivWithinAt
  have key (K : ℝ) (hK : C * Θ ^ 2 < K) : Θ / 2 ≤ K * (b - a) := by
    have hK0 : 0 ≤ K := (mul_nonneg (one_pos.trans hC).le (sq_nonneg Θ)).trans hK.le
    have h1 := image_le_of_deriv_right_lt_deriv_boundary (f := f) (f' := derivWithin f (Icc a b))
      (a := a) (b := b) (fun s hs => (hf s hs).continuousWithinAt) (fun s hs =>
        (hf s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (B := fun s => Θ / 2 + K * (s - a)) (B' := fun _ => K) (by simpa using hi x)
      (fun s => by simpa using (((hasDerivAt_id s).sub_const a).const_mul K).const_add (Θ / 2))
      (fun s hs hfs => ?_) hb
    · have h2 : f b = Θ := hx
      rw [h2] at h1
      linarith
    · have h2 : Θ / 2 ≤ f s := by
        rw [hfs]
        exact le_add_of_nonneg_right (mul_nonneg hK0 (sub_nonneg.2 hs.1))
      obtain ⟨_, hU⟩ :=
        hF.exists_isCanonicalNeighbourhood i.castSucc ⟨s, hs.1, hs.2.le⟩ x (hr.trans h2)
      have h4 := hF.scalarCurvature_le i.castSucc ⟨s, hs.1, hs.2.le⟩ x
      refine ((le_abs_self _).trans hU.abs_derivWithin_le).trans_lt (lt_of_le_of_lt ?_ hK)
      have h5 : 0 ≤ f s := (half_pos hΘ).le.trans h2
      gcongr
  have h1 : Θ / 2 ≤ C * Θ ^ 2 * (b - a) := by
    refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
    have h2 := key (y / (b - a)) ((lt_div_iff₀ (sub_pos.2 hab)).2 hy)
    rwa [div_mul_cancel₀ _ (sub_pos.2 hab).ne'] at h2
  refine le_of_mul_le_mul_right ?_ (half_pos hΘ)
  linarith

/-- The surgeries do not accumulate: in the time `T` there are at most `2 C Θ T`. -/
theorem card_le (hF : F.IsBubblingOff ε C r δ δ' h Θ κ k) (hC : 0 ≤ C) (hΘ : 0 ≤ Θ)
    (hr : (r ^ 2)⁻¹ ≤ Θ / 2) (hi : ∀ x, scalarCurvature (F.metric 0 (F.start 0)) x ≤ Θ / 2) :
    F.card ≤ 2 * C * Θ * (F.finish (Fin.last F.card) - F.start 0) := by
  have key (j : Fin (F.card + 1)) : (∀ x, scalarCurvature (F.metric j (F.start j)) x ≤ Θ / 2) ∧
      (j : ℝ) ≤ 2 * C * Θ * (F.start j - F.start 0) := by
    induction j using Fin.induction with
    | zero => exact ⟨hi, by simp⟩
    | succ i ih =>
      obtain ⟨_, _, _, hs, _⟩ := hF.exists_isSurgery i
      refine ⟨hs.scalarCurvature_le, ?_⟩
      have h1 := hF.one_le_mul hr i ih.1
      rw [F.start_succ, Fin.val_succ, Nat.cast_succ]
      have h2 := ih.2
      rw [Fin.val_castSucc] at h2
      linarith
  refine (key (Fin.last F.card)).2.trans ?_
  gcongr
  exact (F.start_lt_finish _).le

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {g : RiemannianMetric 3 M}

/-- The static flow of a flat metric is a Ricci flow with bubbling-off, without surgeries. -/
theorem exists_of_flat (hg : HasConstantCurvature g 0) (hT : 0 < T) (hr : r ≠ 0) (hΘ : 0 ≤ Θ) : ∃ κ,
      (ofFlow (isRicciFlowOn_of_flat hg hT)).IsBubblingOff ε C r δ δ' h Θ κ k := by
  obtain ⟨κ, hκ, hvol⟩ := exists_mul_pow_le_volume g one_pos
  obtain rfl := BorelSpace.measurable_eq (α := M)
  have hR (x) : scalarCurvature g x = 0 := by
    rw [scalarCurvature.eq_scal, scal_of_hasConstantCurvature hg, mul_zero]
  have hr' (x) : ¬ (r ^ 2)⁻¹ ≤ scalarCurvature g x := by
    rw [hR, not_le]
    positivity
  exact ⟨κ, ⟨fun i => i.elim0, fun i => i.elim0⟩,
    fun _ t => isPinchedTowardPositive_of_hasConstantCurvature hg le_rfl t.2.1,
    fun _ _ x => (hR x).trans_le hΘ, fun i => i.elim0, fun _ _ x hx => (hr' x hx).elim, hκ,
    fun _ _ x s hs _ => hvol x s hs⟩

/-- If the static flow of a flat metric is a Ricci flow with bubbling-off and lasts for a unit of
time, then the unit balls have at least the volume `κ`. -/
theorem le_volumeMeasure (hg : HasConstantCurvature g 0) (hT : 0 < T) (hT1 : 1 ≤ T)
    (hF : (ofFlow (isRicciFlowOn_of_flat hg hT)).IsBubblingOff ε C r δ δ' h Θ κ k) (x : M) :
    ENNReal.ofReal κ ≤ Riemannian.volumeMeasure g (Riemannian.ball g x 1) := by
  have h1 := IsNoncollapsed.le_volumeMeasure hg hT hF.isNoncollapsed one_pos
    (by rwa [one_pow, sub_zero]) x
  rwa [one_pow, mul_one] at h1

/-- So for a large number `κ` the static flow of a flat metric is not a Ricci flow with
bubbling-off. -/
theorem exists_not_of_flat [Nonempty M] (hg : HasConstantCurvature g 0) (hT : 0 < T) (hT1 : 1 ≤ T) :
    ∃ κ, ¬ (ofFlow (isRicciFlowOn_of_flat hg hT)).IsBubblingOff ε C r δ δ' h Θ κ k := by
  have := isFiniteMeasure_volumeMeasure g
  refine ⟨(Riemannian.volumeMeasure g univ).toReal + 1, fun hF => ?_⟩
  have h1 := (le_volumeMeasure hg hT hT1 hF (Classical.arbitrary M)).trans
    (MeasureTheory.measure_mono (subset_univ _))
  exact (lt_add_one _).not_ge
    ((ENNReal.ofReal_le_iff_le_toReal (MeasureTheory.measure_ne_top _ univ)).1 h1)

end Published5.RicciSurgery.SurgeryFlow.IsBubblingOff
