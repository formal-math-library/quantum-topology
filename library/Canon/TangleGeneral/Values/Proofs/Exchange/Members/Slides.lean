import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Exchange

/-!
# Slides between parts of the members of the exchange

Intervals between those of two choices of vertices lie in their hull.  When on that hull the
sheared function of a fixed parameter avoids the span of the last time over the cuts and at its
critical values over the rows, the slide from one choice to the other is a model of tangles.

## Main definitions

* `TangleGeneral.Values.SolidGrid.mix`: intervals between two families.

## Main results

* `TangleGeneral.Values.isSolidModel_exchangeHeight`: the criterion for the sheared function.
* `TangleGeneral.Values.isSolidModel_slide`: **slides with signs on the hull.**
-/

open CategoryTheory Set CobordismGeneral.Generation
open CobordismGeneral.Sites.ExchangePlane (sheared time slope abs_sheared_le)
open Canon.Bordism (fibreDeriv)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : E → ℝ}
  {K K' : Fin 3 → SimplexCategory}

/-- **Intervals between two families**, with a weight in `[0, 1]` on the second. -/
def SolidGrid.mix (G G' : SolidGrid E K) (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφ₁ : ∀ p, φ p ∈ Icc (0 : ℝ) 1) : SolidGrid E K where
  lo r y p := (1 - φ p) * G.lo r y p + φ p * G'.lo r y p
  hi r y p := (1 - φ p) * G.hi r y p + φ p * G'.hi r y p
  contDiff_lo r y :=
    ((contDiff_const.sub hφ).mul (G.contDiff_lo r y)).add (hφ.mul (G'.contDiff_lo r y))
  contDiff_hi r y :=
    ((contDiff_const.sub hφ).mul (G.contDiff_hi r y)).add (hφ.mul (G'.contDiff_hi r y))
  lo_lt_hi r y p := by
    obtain ⟨h₀, h₁⟩ := hφ₁ p
    have := G.lo_lt_hi r y p
    have := G'.lo_lt_hi r y p
    rcases h₁.eq_or_lt with h | h
    · simp only [h]
      linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (by assumption) (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) h₀)
  monotone_lo r p _ _ h := add_le_add
    (mul_le_mul_of_nonneg_left (G.monotone_lo r p h) (sub_nonneg.2 (hφ₁ p).2))
    (mul_le_mul_of_nonneg_left (G'.monotone_lo r p h) (hφ₁ p).1)
  monotone_hi r p _ _ h := add_le_add
    (mul_le_mul_of_nonneg_left (G.monotone_hi r p h) (sub_nonneg.2 (hφ₁ p).2))
    (mul_le_mul_of_nonneg_left (G'.monotone_hi r p h) (hφ₁ p).1)

/-- **The criterion for the sheared function**: within the bounds it gives tangles when it avoids
the span of the last time on the cuts and at its critical values on the rows, and zero avoids the
intervals of the last time where the origin is in the plane. -/
theorem isSolidModel_exchangeHeight {G : SolidGrid E K} (hσ : ContDiff ℝ ∞ σ)
    (hσ₁ : ∀ p, |σ p| ≤ 1) (hspan : ∀ p, ∀ z ∈ G.box p, |z 0| ≤ 9 / 2 ∧ |z 1| ≤ 2)
    (hwindow : ∀ p, -(1 / 10000) ≤ G.lo 2 0 p ∧ G.hi 2 (Fin.last _) p ≤ 1 / 10000)
    (hfirst : ∀ y p, ∀ z ∈ G.box p, z 0 ∈ G.interval 0 y p →
      sheared (σ p) (z 0) (z 1) ∉ G.span 2 p)
    (hsecond : ∀ y p, ∀ z ∈ G.box p, z 1 ∈ G.interval 1 y p →
      slope (σ p) (z 0 - 3 / 16 * σ p * z 1) (z 1) = 0 → sheared (σ p) (z 0) (z 1) ∉ G.span 2 p)
    (hzero : ∀ y p, (0 : Fin 2 → ℝ) ∈ G.box p → (0 : ℝ) ∉ G.interval 2 y p) :
    IsSolidModel G (exchangeHeight σ) := by
  let σc : C(E, ℝ) := ⟨σ, hσ.continuous⟩
  have hq : ContDiff ℝ ∞ (exchangeHeight σ) := by
    unfold exchangeHeight sheared time
    fun_prop
  have hd : ∀ (z : Fin 2 → ℝ) (p : E) (v : Fin 2 → ℝ),
      fibreDeriv (exchangeProfile σc) (z, p) v = fderiv ℝ (exchangeHeight σ) (z, p) (v, 0) :=
    fun z p v ↦ by
      have e : HasFDerivAt (fun w ↦ exchangeHeight σ (w, p)) _ z :=
        HasFDerivAt.comp (g := exchangeHeight σ) z (hq.differentiable (by simp) (z, p)).hasFDerivAt
          (hasFDerivAt_prodMk_left z p)
      exact congrArg (· v) e.fderiv
  exact
    { smooth := hq
      bound := fun p z hz ↦
        (abs_sheared_le (hσ₁ p) (hspan p z hz).1 (hspan p z hz).2).trans (by norm_num)
      window := fun p ↦ ⟨le_trans (by norm_num) (hwindow p).1,
        (hwindow p).2.trans (by norm_num)⟩
      first_plane := hfirst
      second_plane := fun y p z hz hy e ↦ hsecond y p z hz hy (by
        have := (hd z p _).trans e
        simpa [fibreDeriv_exchangeProfile, σc] using this)
      critical := fun y p z hz e ↦ by
        obtain rfl : z = 0 := exchangeProfile_eq_zero_of_critical (σ := σc)
          (ContinuousLinearMap.coe_injective
            (LinearMap.pi_ext' fun r ↦ LinearMap.ext_ring (((hd z p _).trans (e r)).trans rfl)))
        have e0 : exchangeHeight σ ((0 : Fin 2 → ℝ), p) = 0 := by
          simp [exchangeHeight, sheared, time]
        rw [e0]
        exact hzero y p hz }

/-- The intervals of the exchange within their bounds: the second and third directions stay. -/
theorem exchangeSolid_bounds (hσ : ContDiff ℝ ∞ σ) (hσ₁ : ∀ p, |σ p| ≤ 1) (p : E) :
    (∀ y, -(9 / 2) ≤ (exchangeSolid σ hσ hσ₁ K).lo 0 y p ∧
      (exchangeSolid σ hσ hσ₁ K).hi 0 y p ≤ 9 / 2) ∧
    (∀ y, (exchangeSolid σ hσ hσ₁ K).lo 1 y p = exchangeRows.lo y ∧
      (exchangeSolid σ hσ hσ₁ K).hi 1 y p = exchangeRows.hi y) ∧
    ∀ y, (exchangeSolid σ hσ hσ₁ K).lo 2 y p = lastStrips.lo y ∧
      (exchangeSolid σ hσ hσ₁ K).hi 2 y p = lastStrips.hi y := by
  refine ⟨fun y ↦ exchangeGrid_first_bounds (k := fun r ↦ (K r).len) (j := 0)
    (σ := ⟨σ, hσ.continuous⟩) (hσ := hσ₁) y p, fun y ↦ ⟨?_, ?_⟩, fun y ↦ ⟨?_, ?_⟩⟩ <;>
    simp [exchangeSolid, directionStrips] <;> ring

variable {ε : ℝ} (hε : |ε| ≤ 1) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
  (hφ₁ : ∀ p, φ p ∈ Icc (0 : ℝ) 1) (θ θ' : K' ⟶ K)

/-- **Slides with signs on the hull.** The intervals move from those of one choice of vertices to
those of another; on the hull the values over the cuts and the critical values over the rows
avoid the span of the last time, and the origin is off the plane unless the last time stays. -/
theorem isSolidModel_slide (X₀ X₁ : Fin ((K' 0).len + 1) → ℝ) (Y₀ Y₁ : Fin ((K' 1).len + 1) → ℝ)
    (T₀ T₁ : ℝ)
    (hX : ∀ i (p : E) v, v = (θ 0).toOrderHom i ∨ v = (θ' 0).toOrderHom i →
      X₀ i ≤ (exchangeSolid (fun _ ↦ ε) contDiff_const (fun _ : E ↦ hε) K).lo 0 v p ∧
        (exchangeSolid (fun _ ↦ ε) contDiff_const (fun _ : E ↦ hε) K).hi 0 v p ≤ X₁ i)
    (hY : ∀ i v, v = (θ 1).toOrderHom i ∨ v = (θ' 1).toOrderHom i →
      Y₀ i ≤ exchangeRows.lo v ∧ exchangeRows.hi v ≤ Y₁ i)
    (hT : ∀ i v, v = (θ 2).toOrderHom i ∨ v = (θ' 2).toOrderHom i →
      T₀ ≤ lastStrips.lo v ∧ lastStrips.hi v ≤ T₁)
    (hside : ∀ i x y, X₀ i ≤ x → x ≤ X₁ i → Y₀ 0 ≤ y → y ≤ Y₁ (Fin.last _) → |y| ≤ 2 →
      sheared ε x y ∉ Ioo T₀ T₁)
    (hsecond : ∀ i x y, X₀ 0 ≤ x → x ≤ X₁ (Fin.last _) → Y₀ i ≤ y → y ≤ Y₁ i →
      slope ε (x - 3 / 16 * ε * y) y = 0 → sheared ε x y ∉ Ioo T₀ T₁)
    (hzero : 0 ≤ X₀ 0 ∨ X₁ (Fin.last _) ≤ 0 ∨ 0 ≤ Y₀ 0 ∨ Y₁ (Fin.last _) ≤ 0 ∨ θ 2 = θ' 2) :
    IsSolidModel
      (((exchangeSolid (fun _ ↦ ε) contDiff_const (fun _ : E ↦ hε) K).reindex θ).mix
        ((exchangeSolid (fun _ ↦ ε) contDiff_const (fun _ : E ↦ hε) K).reindex θ') φ hφ hφ₁)
      (exchangeHeight fun _ ↦ ε) := by
  set S := exchangeSolid (fun _ ↦ ε) contDiff_const (fun _ : E ↦ hε) K with hS
  set M := (S.reindex θ).mix (S.reindex θ') φ hφ hφ₁ with hM
  have hull : ∀ {L l l' : ℝ} (p : E), (L ≤ l → L ≤ l' → L ≤ (1 - φ p) * l + φ p * l') ∧
      (l ≤ L → l' ≤ L → (1 - φ p) * l + φ p * l' ≤ L) := fun p ↦
    ⟨fun h h' ↦ by nlinarith [(hφ₁ p).1, (hφ₁ p).2],
      fun h h' ↦ by nlinarith [(hφ₁ p).1, (hφ₁ p).2]⟩
  have bX : ∀ i p, max (X₀ i) (-(9 / 2)) ≤ M.lo 0 i p ∧ M.hi 0 i p ≤ min (X₁ i) (9 / 2) :=
    fun i p ↦ by
      obtain ⟨b, -, -⟩ := exchangeSolid_bounds (K := K) contDiff_const (fun _ : E ↦ hε) p
      exact ⟨(hull p).1 (max_le (hX i p _ (Or.inl rfl)).1 (b _).1)
          (max_le (hX i p _ (Or.inr rfl)).1 (b _).1),
        (hull p).2 (le_min (hX i p _ (Or.inl rfl)).2 (b _).2)
          (le_min (hX i p _ (Or.inr rfl)).2 (b _).2)⟩
  have bY : ∀ i p, max (Y₀ i) (-2) ≤ M.lo 1 i p ∧ M.hi 1 i p ≤ min (Y₁ i) 2 := fun i p ↦ by
    obtain ⟨-, b, -⟩ := exchangeSolid_bounds (K := K) contDiff_const (fun _ : E ↦ hε) p
    have e : ∀ v, v = (θ 1).toOrderHom i ∨ v = (θ' 1).toOrderHom i →
        max (Y₀ i) (-2) ≤ S.lo 1 v p ∧ S.hi 1 v p ≤ min (Y₁ i) 2 := fun v hv ↦ by
      rw [hS, (b v).1, (b v).2]
      exact ⟨max_le (hY i v hv).1 (exchangeRows_bounds _).1,
        le_min (hY i v hv).2 (exchangeRows_bounds _).2.1⟩
    exact ⟨(hull p).1 (e _ (Or.inl rfl)).1 (e _ (Or.inr rfl)).1,
      (hull p).2 (e _ (Or.inl rfl)).2 (e _ (Or.inr rfl)).2⟩
  have bT : ∀ i p, max T₀ (-(1 / 10000)) ≤ M.lo 2 i p ∧ M.hi 2 i p ≤ min T₁ (1 / 10000) :=
    fun i p ↦ by
      obtain ⟨-, -, b⟩ := exchangeSolid_bounds (K := K) contDiff_const (fun _ : E ↦ hε) p
      have e : ∀ v, v = (θ 2).toOrderHom i ∨ v = (θ' 2).toOrderHom i →
          max T₀ (-(1 / 10000)) ≤ S.lo 2 v p ∧ S.hi 2 v p ≤ min T₁ (1 / 10000) := fun v hv ↦ by
        rw [hS, (b v).1, (b v).2]
        exact ⟨max_le (hT i v hv).1 (lastStrips_bounds _).1,
          le_min (hT i v hv).2 (lastStrips_bounds _).2.1⟩
      exact ⟨(hull p).1 (e _ (Or.inl rfl)).1 (e _ (Or.inr rfl)).1,
        (hull p).2 (e _ (Or.inl rfl)).2 (e _ (Or.inr rfl)).2⟩
  have spanT : ∀ p x, x ∈ M.span 2 p → x ∈ Ioo T₀ T₁ := fun p x h ↦
    ⟨((le_max_left _ _).trans (bT 0 p).1).trans_lt h.1,
      h.2.trans_le ((bT _ p).2.trans (min_le_left _ _))⟩
  have boxX : ∀ p, ∀ z ∈ M.box p, max (X₀ 0) (-(9 / 2)) < z 0 ∧
      z 0 < min (X₁ (Fin.last _)) (9 / 2) := fun p z hz ↦
    ⟨(bX 0 p).1.trans_lt (hz 0).1, (hz 0).2.trans_le (bX _ p).2⟩
  have boxY : ∀ p, ∀ z ∈ M.box p, max (Y₀ 0) (-2) < z 1 ∧ z 1 < min (Y₁ (Fin.last _)) 2 :=
    fun p z hz ↦ ⟨(bY 0 p).1.trans_lt (hz 1).1, (hz 1).2.trans_le (bY _ p).2⟩
  refine isSolidModel_exchangeHeight contDiff_const (fun _ ↦ hε) (fun p z hz ↦ ?_) (fun p ↦ ?_)
    (fun i p z hz hx hq ↦ ?_) (fun i p z hz hy hs hq ↦ ?_) fun i p hz h0 ↦ ?_
  · obtain ⟨a, a'⟩ := boxX p z hz
    obtain ⟨b, b'⟩ := boxY p z hz
    exact ⟨abs_le.2 ⟨(le_max_right _ _).trans a.le, a'.le.trans (min_le_right _ _)⟩,
      abs_le.2 ⟨(le_max_right _ _).trans b.le, b'.le.trans (min_le_right _ _)⟩⟩
  · exact ⟨(le_max_right _ _).trans (bT 0 p).1, (bT _ p).2.trans (min_le_right _ _)⟩
  · obtain ⟨b, b'⟩ := boxY p z hz
    exact hside i _ _ (((le_max_left _ _).trans (bX i p).1).trans hx.1)
      (hx.2.trans ((bX i p).2.trans (min_le_left _ _))) ((le_max_left _ _).trans b.le)
      (b'.le.trans (min_le_left _ _))
      (abs_le.2 ⟨(le_max_right _ _).trans b.le, b'.le.trans (min_le_right _ _)⟩) (spanT p _ hq)
  · obtain ⟨a, a'⟩ := boxX p z hz
    exact hsecond i _ _ ((le_max_left _ _).trans a.le) (a'.le.trans (min_le_left _ _))
      (((le_max_left _ _).trans (bY i p).1).trans hy.1)
      (hy.2.trans ((bY i p).2.trans (min_le_left _ _))) hs (spanT p _ hq)
  · obtain ⟨a, a'⟩ := boxX p _ hz
    obtain ⟨b, b'⟩ := boxY p _ hz
    simp only [Pi.zero_apply, max_lt_iff, lt_min_iff] at a a' b b'
    rcases hzero with h | h | h | h | h
    · linarith [a.1]
    · linarith [a'.1]
    · linarith [b.1]
    · linarith [b'.1]
    · obtain ⟨-, -, c⟩ := exchangeSolid_bounds (K := K) contDiff_const (fun _ : E ↦ hε) p
      apply (lastStrips_bounds ((θ 2).toOrderHom i : ℕ)).2.2.1
      simp only [hM, hS, SolidGrid.interval, SolidGrid.mix, SolidGrid.reindex, ← h, (c _).1,
        (c _).2, mem_Icc] at h0
      exact ⟨by linarith [h0.1], by linarith [h0.2]⟩

end TangleGeneral.Values

end
