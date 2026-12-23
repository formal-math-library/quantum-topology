/-
The discs of orbits that meet the cap in a box with slightly shifted coordinates.
-/
import Canon.Trisection.Proofs.ChainMail.CapFilling

/-!
# The cap in a box with shifted coordinates

A point of a box is read as a pair in the two planes less a small shift.  The cap is where a size
of the first part is one.  For each angle and orbit there is one such point, and the sublevel of
a gauge of the second part, moved by a function of the first, is filled by a disc of orbits.

## Main definitions

* `HandleCalculus.ChainMail.capReading`, `capValue`: the pair and the moved second part;
* `HandleCalculus.ChainMail.IsSmallShift`: the shifts.

## Main results

* `HandleCalculus.ChainMail.exists_capRoot`.
-/

open Set Metric Filter Function Topology

noncomputable section

namespace HandleCalculus.ChainMail

/-- The point at the distance `ρ` of the orbit of `(θ, q)`, in the scales `α` and `b`, less the
shift. -/
def capReading (α b : ℝ) (f : Circle → ℝ → ℂ → ℂ × ℂ) (θ : Circle) (ρ : ℝ) (q : ℂ) : ℂ × ℂ :=
  ((α * ρ) • (θ : ℂ), (b / ρ) • q) - f θ ρ q

/-- The second part moved by `σ` of the first, in the scale `K`. -/
def capValue (σ : ℂ → ℂ) (α β K : ℝ) (f : Circle → ℝ → ℂ → ℂ × ℂ) (θ : Circle) (ρ : ℝ) (q : ℂ) :
    ℂ :=
  K⁻¹ • (σ (capReading α (β * K) f θ ρ q).1 + (capReading α (β * K) f θ ρ q).2)

/-- A shift of size and Lipschitz constant at most `ε` on the distances from `lo` to one and the
orbits up to `lo`. -/
structure IsSmallShift (lo ε : ℝ) (f : Circle → ℝ → ℂ → ℂ × ℂ) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn (fun z : (Circle × ℂ) × ℝ => f z.1.1 z.2 z.1.2)
    ({x | ‖x.2‖ ≤ lo} ×ˢ Icc lo 1)
  /-- It is small. -/
  norm_le : ∀ θ, ∀ ρ ∈ Icc lo 1, ∀ q : ℂ, ‖q‖ ≤ lo → ‖f θ ρ q‖ ≤ ε
  /-- Over each angle it has a small Lipschitz constant. -/
  lipschitz : ∀ θ, ∀ ρ ∈ Icc lo 1, ∀ ρ' ∈ Icc lo 1, ∀ q q' : ℂ, ‖q‖ ≤ lo → ‖q'‖ ≤ lo →
    ‖f θ ρ q - f θ ρ' q'‖ ≤ ε * (|ρ - ρ'| + ‖q - q'‖)

variable {τ : ℂ → ℝ} {σ : ℂ → ℂ} {H : ℂ → ℝ} {m C : ℝ}

/-- **The distances.** For each angle and orbit the size of the first part is one at one
distance, nearly inversely proportional to the size at the angle and nearly constant over the
orbits. -/
theorem exists_capDistance {α b lo ε : ℝ} {f : Circle → ℝ → ℂ → ℂ × ℂ}
    (hτh : ∀ (t : ℝ) v, 0 ≤ t → τ (t • v) = t * τ v)
    (hτC : ∀ v w, |τ v - τ w| ≤ C * ‖v - w‖) (hC : 0 < C) (hαp : 0 < α)
    (hατ : ∀ θ : Circle, 2 ≤ α * τ θ) (hlo2 : ∀ θ : Circle, lo * (α * τ θ) ≤ 1 / 2)
    (hlop : 0 < lo) (hlo4 : lo ≤ 1 / 4) (hε : 0 < ε) (hεC : C * ε * (2 / lo + 1) ≤ 1)
    (hCε : C * ε * 9 ≤ 1) (hf : IsSmallShift lo ε f) :
    (∀ θ, 1 < τ (capReading α b f θ 1 0).1) ∧
      ∃ ρ₁ : Circle × ℂ → ℝ, ContinuousOn ρ₁ {x | ‖x.2‖ ≤ lo} ∧
        (∀ x : Circle × ℂ, ‖x.2‖ ≤ lo → ρ₁ x ∈ Icc lo 1 ∧
          τ (capReading α b f x.1 (ρ₁ x) x.2).1 = 1 ∧
          ∀ ρ ∈ Icc lo 1, τ (capReading α b f x.1 ρ x.2).1 = 1 → ρ = ρ₁ x) ∧
        (∀ θ q, ‖q‖ ≤ lo → |(ρ₁ (θ, q))⁻¹ - α * τ θ| ≤ C * ε / lo) ∧
        ∀ θ q q', ‖q‖ ≤ lo → ‖q'‖ ≤ lo → |ρ₁ (θ, q) - ρ₁ (θ, q')| ≤ C * ε * ‖q - q'‖ := by
  set P := capReading α b f with hP
  set g : Circle → ℝ → ℂ → ℝ := fun θ ρ q => τ (P θ ρ q).1 with hg
  have hP1 : ∀ θ ρ q, (P θ ρ q).1 = (α * ρ) • (θ : ℂ) - (f θ ρ q).1 := fun θ ρ q => rfl
  have hnear : ∀ θ, ∀ ρ ∈ Icc lo 1, ∀ q : ℂ, ‖q‖ ≤ lo → |g θ ρ q - ρ * (α * τ θ)| ≤ C * ε :=
    fun θ ρ hρ q hq => by
    have hαρ : 0 ≤ α * ρ := mul_nonneg hαp.le (hlop.le.trans hρ.1)
    have h := hτC (P θ ρ q).1 ((α * ρ) • (θ : ℂ))
    rw [hτh _ _ hαρ, hP1, sub_sub_cancel_left, norm_neg] at h
    rw [show ρ * (α * τ θ) = α * ρ * τ θ by ring]
    exact h.trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hf.norm_le θ ρ hρ q hq)) hC.le)
  -- the size increases along the orbits
  have hup : ∀ θ, ∀ ρ ∈ Icc lo 1, ∀ ρ' ∈ Icc lo 1, ρ ≤ ρ' → ∀ q : ℂ, ‖q‖ ≤ lo →
      ρ' - ρ ≤ g θ ρ' q - g θ ρ q := fun θ ρ hρ ρ' hρ' hle q hq => by
    have hρp : 0 < ρ := hlop.trans_le hρ.1
    set l := ρ' / ρ
    have hl : 1 ≤ l := (one_le_div hρp).2 hle
    have hlρ : (l - 1) * ρ = ρ' - ρ := by rw [sub_mul, div_mul_cancel₀ _ hρp.ne', one_mul]
    have hkey := hτC (l • (P θ ρ q).1) (P θ ρ' q).1
    have e : l • (P θ ρ q).1 - (P θ ρ' q).1 =
        ((f θ ρ' q).1 - (f θ ρ q).1) - (l - 1) • (f θ ρ q).1 := by
      rw [hP1, hP1, smul_sub, smul_smul, show l * (α * ρ) = α * ρ' by
        simp only [l]; field_simp]
      module
    have hn : ‖l • (P θ ρ q).1 - (P θ ρ' q).1‖ ≤ ε * (ρ' - ρ) + (l - 1) * ε := by
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · have h := hf.lipschitz θ ρ' hρ' ρ hρ q q hq hq
        rw [sub_self, norm_zero, add_zero, abs_of_nonneg (sub_nonneg.2 hle)] at h
        exact (norm_fst_le (f θ ρ' q - f θ ρ q)).trans h
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hl)]
        exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hf.norm_le θ ρ hρ q hq))
          (sub_nonneg.2 hl)
    rw [hτh _ _ (zero_le_one.trans hl)] at hkey
    have h1 := (le_abs_self _).trans (hkey.trans (mul_le_mul_of_nonneg_left hn hC.le))
    have h2 := (abs_le.1 (hnear θ ρ hρ q hq)).1
    have h3 : (l - 1) * C * ε * 2 ≤ (ρ' - ρ) * (2 * C * ε / lo) := by
      rw [← hlρ, show (l - 1) * ρ * (2 * C * ε / lo) = (l - 1) * C * ε * 2 * (ρ / lo) by ring]
      exact le_mul_of_one_le_right (by have := sub_nonneg.2 hl; positivity)
        ((one_le_div hlop).2 hρ.1)
    have h4 : (l - 1) * (2 * ρ - C * ε) ≤ (l - 1) * g θ ρ q :=
      mul_le_mul_of_nonneg_left (by
        linarith [mul_le_mul_of_nonneg_left (hατ θ) hρp.le]) (sub_nonneg.2 hl)
    have h5 := mul_le_mul_of_nonneg_right hεC (sub_nonneg.2 hle)
    rw [show C * ε * (2 / lo + 1) * (ρ' - ρ) =
      (ρ' - ρ) * (2 * C * ε / lo) + C * (ε * (ρ' - ρ)) by ring, one_mul] at h5
    simp only [g] at h4 h1 ⊢
    linarith
  have habs : ∀ θ, ∀ ρ ∈ Icc lo 1, ∀ ρ' ∈ Icc lo 1, ∀ q : ℂ, ‖q‖ ≤ lo →
      |ρ - ρ'| ≤ |g θ ρ q - g θ ρ' q| := fun θ ρ hρ ρ' hρ' q hq => by
    rcases le_total ρ ρ' with h | h
    · rw [abs_sub_comm, abs_sub_comm (g θ ρ q), abs_of_nonneg (sub_nonneg.2 h)]
      exact (hup θ ρ hρ ρ' hρ' h q hq).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact (hup θ ρ' hρ' ρ hρ h q hq).trans (le_abs_self _)
  have hτc : Continuous τ := (LipschitzWith.of_dist_le' (K := C) fun v w => by
    rw [Real.dist_eq, dist_eq_norm]; exact hτC v w).continuous
  have hPc : ContinuousOn (fun z : (Circle × ℂ) × ℝ => P z.1.1 z.2 z.1.2)
      ({x | ‖x.2‖ ≤ lo} ×ˢ Icc lo 1) := by
    refine ContinuousOn.sub (ContinuousOn.prodMk (by fun_prop) ?_) hf.continuousOn
    exact (continuousOn_const.div continuousOn_snd fun z hz => (hlop.trans_le hz.2.1).ne').smul
      (by fun_prop)
  have hgc : ContinuousOn (fun z : (Circle × ℂ) × ℝ => g z.1.1 z.2 z.1.2)
      ({x | ‖x.2‖ ≤ lo} ×ˢ Icc lo 1) := hτc.comp_continuousOn (continuous_fst.comp_continuousOn hPc)
  clear_value g
  have hone : (1 : ℝ) ∈ Icc lo 1 := ⟨by linarith, le_rfl⟩
  have hroot : ∀ x : Circle × ℂ, ‖x.2‖ ≤ lo → ∃ ρ ∈ Icc lo 1, g x.1 ρ x.2 = 1 := fun x hx => by
    refine intermediate_value_Icc hone.1 (f := fun ρ => g x.1 ρ x.2) ?_ ⟨?_, ?_⟩
    · exact hgc.comp (continuous_const.prodMk continuous_id).continuousOn fun ρ hρ => ⟨hx, hρ⟩
    · have h := (abs_le.1 (hnear x.1 lo ⟨le_rfl, hone.1⟩ x.2 hx)).2
      have h2 := hlo2 x.1
      linarith
    · have h := (abs_le.1 (hnear x.1 1 hone x.2 hx)).1
      linarith [hατ x.1]
  choose! ρ₁ hρ₁ hρ₁g using hroot
  have huniq : ∀ x : Circle × ℂ, ‖x.2‖ ≤ lo → ∀ ρ ∈ Icc lo 1, g x.1 ρ x.2 = 1 → ρ = ρ₁ x :=
    fun x hx ρ hρ h => by
      have := habs x.1 ρ hρ (ρ₁ x) (hρ₁ x hx) x.2 hx
      rw [h, hρ₁g x hx, sub_self, abs_zero] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hρc : ContinuousOn ρ₁ {x | ‖x.2‖ ≤ lo} := fun x₀ hx₀ => by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun x : Circle × ℂ => |g x.1 (ρ₁ x₀) x.2 - 1|)
        (𝓝[{x | ‖x.2‖ ≤ lo}] x₀) (𝓝 0) := by
      have hc : ContinuousOn (fun x : Circle × ℂ => g x.1 (ρ₁ x₀) x.2) {x | ‖x.2‖ ≤ lo} := by
        have h : ContinuousOn (fun x : Circle × ℂ => (x, ρ₁ x₀)) {x | ‖x.2‖ ≤ lo} := by fun_prop
        exact ContinuousOn.comp (f := fun x : Circle × ℂ => (x, ρ₁ x₀))
          (g := fun z : (Circle × ℂ) × ℝ => g z.1.1 z.2 z.1.2) hgc h
          fun x hx => ⟨hx, hρ₁ x₀ hx₀⟩
      have h := ((hc x₀ hx₀).sub (continuousWithinAt_const (b := (1 : ℝ)))).abs
      simp only [ContinuousWithinAt, Pi.sub_apply, hρ₁g x₀ hx₀, sub_self, abs_zero] at h
      exact h
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_eq_abs, abs_sub_comm, ← hρ₁g x hx]
    exact habs x.1 _ (hρ₁ x₀ hx₀) _ (hρ₁ x hx) x.2 hx
  subst hg
  refine ⟨fun θ => ?_, ρ₁, hρc, fun x hx => ⟨hρ₁ x hx, hρ₁g x hx, huniq x hx⟩,
    fun θ q hq => ?_, fun θ q q' hq hq' => ?_⟩
  · have h := (abs_le.1 (hnear θ 1 hone 0 (by simpa using hlop.le))).1
    show 1 < τ (P θ 1 0).1
    linarith [hατ θ]
  · have hr : ρ₁ (θ, q) ∈ Icc lo 1 := hρ₁ (θ, q) hq
    have hr0 : 0 < ρ₁ (θ, q) := hlop.trans_le hr.1
    have h := hnear θ _ hr q hq
    simp only at h hρ₁g
    rw [hρ₁g (θ, q) hq,
      show 1 - ρ₁ (θ, q) * (α * τ θ) = ρ₁ (θ, q) * ((ρ₁ (θ, q))⁻¹ - α * τ θ) by field_simp,
      abs_mul, abs_of_pos hr0] at h
    rw [le_div_iff₀ hlop, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right hr.1 (abs_nonneg _)) h
  · have hr : ρ₁ (θ, q) ∈ Icc lo 1 := hρ₁ (θ, q) hq
    have hr' : ρ₁ (θ, q') ∈ Icc lo 1 := hρ₁ (θ, q') hq'
    refine (habs θ _ hr _ hr' q hq).trans ?_
    simp only at hρ₁g ⊢
    rw [hρ₁g (θ, q) hq, ← hρ₁g (θ, q') hq', mul_assoc]
    refine (hτC _ _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [hP1, hP1, sub_sub_sub_cancel_left, norm_sub_rev, ← norm_neg, neg_sub]
    refine (norm_fst_le (f θ (ρ₁ (θ, q')) q - f θ (ρ₁ (θ, q')) q')).trans
      ((hf.lipschitz θ _ hr' _ hr' q q' hq hq').trans_eq ?_)
    simp

/-- Over each angle the moved second part is close to a multiple of the orbit. -/
theorem norm_capValue_sub_le {α β K lo ε : ℝ} {f : Circle → ℝ → ℂ → ℂ × ℂ} {A : ℝ}
    (hσC : ∀ v w, ‖σ v - σ w‖ ≤ C * ‖v - w‖) (hC : 0 < C) (hαp : 0 < α) (hβp : 0 < β)
    (hlop : 0 < lo) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK1 : 1 ≤ K) (hf : IsSmallShift lo ε f)
    {θ : Circle} {r r' : ℝ} {q q' : ℂ} (hq : ‖q‖ ≤ lo) (hq' : ‖q'‖ ≤ lo) (hr : r ∈ Icc lo 1)
    (hr' : r' ∈ Icc lo 1) (h2 : |r⁻¹ - A| ≤ C * ε / lo)
    (hρd : |r - r'| ≤ C * ε * ‖q - q'‖) :
    ‖capValue σ α β K f θ r q - capValue σ α β K f θ r' q' - (β * A) • (q - q')‖ ≤
      ε * (C * (α * C + C + 1) + (C + 1) + 2 * β * C / lo) * ‖q - q'‖ := by
  set b := β * K
  set P := capReading α b f with hP
  have hP1 : ∀ θ ρ q, (P θ ρ q).1 = (α * ρ) • (θ : ℂ) - (f θ ρ q).1 := fun θ ρ q => rfl
  have hP2 : ∀ θ ρ q, (P θ ρ q).2 = (b / ρ) • q - (f θ ρ q).2 := fun θ ρ q => rfl
  have hKp : 0 < K := by linarith
  have hr0 : 0 < r := hlop.trans_le hr.1
  have hr0' : 0 < r' := hlop.trans_le hr'.1
  set d := ‖q - q'‖
  have hfd : ‖f θ r q - f θ r' q'‖ ≤ ε * ((C + 1) * d) := by
    refine (hf.lipschitz θ r hr r' hr' q q' hq hq').trans
      (mul_le_mul_of_nonneg_left ?_ hε.le)
    have : C * ε * d ≤ C * d :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hε1) (norm_nonneg _)
    linarith
  have h1 : ‖σ (P θ r q).1 - σ (P θ r' q').1‖ ≤ ε * (C * (α * C + C + 1) * d) := by
    refine (hσC _ _).trans ?_
    rw [hP1, hP1, show (α * r) • (θ : ℂ) - (f θ r q).1 - ((α * r') • (θ : ℂ) - (f θ r' q').1) =
      (α * (r - r')) • (θ : ℂ) - (f θ r q - f θ r' q').1 by simp only [Prod.fst_sub]; module,
      show ε * (C * (α * C + C + 1) * d) = C * (α * (C * ε * d) + ε * ((C + 1) * d)) by ring]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_
      ((norm_fst_le _).trans hfd))) hC.le
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hαp]
    exact mul_le_mul_of_nonneg_left hρd hαp.le
  have h3 : |r⁻¹ - r'⁻¹| * ‖q'‖ ≤ C * ε / lo * d := by
    rw [inv_sub_inv hr0.ne' hr0'.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hr0 hr0'),
      div_mul_eq_mul_div, div_le_iff₀ (mul_pos hr0 hr0')]
    calc |r - r'| * ‖q'‖ ≤ C * ε * d * lo := mul_le_mul hρd hq' (norm_nonneg _) (by positivity)
      _ = C * ε / lo * d * (lo * lo) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hr.1 hr'.1 hlop.le hr0.le) (by positivity)
  have e : capValue σ α β K f θ r q - capValue σ α β K f θ r' q' - (β * A) • (q - q') =
      K⁻¹ • (σ (P θ r q).1 - σ (P θ r' q').1 - (f θ r q - f θ r' q').2) +
        β • ((r⁻¹ - A) • (q - q') + (r⁻¹ - r'⁻¹) • q') := by
    have eb : ∀ (ρ : ℝ) (z : ℂ), K⁻¹ • (b / ρ) • z = (β * ρ⁻¹) • z := fun ρ z => by
      rw [smul_smul]
      congr 1
      simp only [b]
      field_simp
    show K⁻¹ • (σ (P θ r q).1 + (P θ r q).2) - K⁻¹ • (σ (P θ r' q').1 + (P θ r' q').2) - _ = _
    simp only [hP2, smul_add, smul_sub, eb, Prod.snd_sub]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h4 : ‖K⁻¹ • (σ (P θ r q).1 - σ (P θ r' q').1 - (f θ r q - f θ r' q').2)‖ ≤
      ε * (C * (α * C + C + 1) * d) + ε * ((C + 1) * d) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hKp.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hK1)).trans
      ((norm_sub_le _ _).trans (add_le_add h1 ((norm_snd_le _).trans hfd)))
  have h5 : ‖β • ((r⁻¹ - A) • (q - q') + (r⁻¹ - r'⁻¹) • q')‖ ≤
      β * (C * ε / lo * d + C * ε / lo * d) := by
    rw [norm_smul, Real.norm_of_nonneg hβp.le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hβp.le
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact h3
  exact (add_le_add h4 h5).trans_eq (by ring)

/-- **The cap in a box with shifted coordinates.** -/
theorem exists_capRoot (hm : 0 < m) (hτh : ∀ (t : ℝ) v, 0 ≤ t → τ (t • v) = t * τ v)
    (hτm : ∀ v, m * ‖v‖ ≤ τ v) (hτC : ∀ v w, |τ v - τ w| ≤ C * ‖v - w‖) (hσ0 : σ 0 = 0)
    (hσC : ∀ v w, ‖σ v - σ w‖ ≤ C * ‖v - w‖) (hHc : Continuous H)
    (hHh : ∀ (t : ℝ) (z : ℂ), 0 ≤ t → H (t • z) = t * H z)
    (hH : ∀ z, ‖z‖ ≤ H z ∧ H z ≤ 2 * ‖z‖) :
    ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ lo ∈ Ioc (0 : ℝ) (1 / 4), ∃ ε > (0 : ℝ), ∃ K₀ ≥ (1 : ℝ),
      β * lo = 4 ∧ (∀ v v' : ℂ, τ (v - v') = 1 → ‖v'‖ ≤ ε → ‖v‖ / α ∈ Icc lo 1) ∧
      ∀ K ≥ K₀, ∀ f, IsSmallShift lo ε f →
        (∀ θ, 1 < τ (capReading α (β * K) f θ 1 0).1 ∧ H (capValue σ α β K f θ 1 0) < 1) ∧
        ∃ ρ₁ : Circle × ℂ → ℝ, ContinuousOn ρ₁ {x | ‖x.2‖ ≤ lo} ∧
          (∀ x : Circle × ℂ, ‖x.2‖ ≤ lo → ρ₁ x ∈ Icc lo 1 ∧
            τ (capReading α (β * K) f x.1 (ρ₁ x) x.2).1 = 1 ∧
            ∀ ρ ∈ Icc lo 1, τ (capReading α (β * K) f x.1 ρ x.2).1 = 1 → ρ = ρ₁ x) ∧
          ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ F : Circle × ℂ → ℂ,
            ContinuousOn F {z | ‖z.2‖ ≤ 1} ∧
            (∀ θ, InjOn (fun w => F (θ, w)) (closedBall 0 1)) ∧
            (∃ r > (0 : ℝ), ∀ θ w, ‖w‖ < r → F (θ, w) = κ • w) ∧
            (∀ θ, (fun w => F (θ, w)) '' closedBall 0 1 =
              {q ∈ closedBall 0 lo | H (capValue σ α β K f θ (ρ₁ (θ, q)) q) ≤ 1}) ∧
            (∀ θ w, ‖w‖ = 1 →
              capValue σ α β K f θ (ρ₁ (θ, F (θ, w))) (F (θ, w)) = (H w)⁻¹ • w) ∧
            ∀ θ w, ‖w‖ < 1 → H (capValue σ α β K f θ (ρ₁ (θ, F (θ, w))) (F (θ, w))) < 1 := by
  have hτ0 : τ 0 = 0 := by simpa using hτh 0 1 le_rfl
  have hmC : m ≤ C := by
    have h1 := hτm 1
    have h2 := (le_abs_self _).trans (hτC 1 0)
    simp [hτ0] at h1 h2
    linarith
  have hC : 0 < C := hm.trans_le hmC
  set α := 2 / m with hα
  set lo := m / (4 * C) with hlo
  set β := 4 / lo with hβ
  have hαp : 0 < α := by positivity
  have hlop : 0 < lo := by positivity
  have hlo4 : lo ≤ 1 / 4 := by
    rw [hlo, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hβp : 0 < β := by positivity
  set L := C * (α * C + C + 1) + (C + 1) + 2 * β * C / lo with hL
  have hLp : 0 < L := by positivity
  obtain ⟨ε, hε, hε1, hεC, hεL⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 ∧ C * ε * (2 / lo + 1) ≤ 1 ∧
      ε * L ≤ 1 / 38 * (2 * β) := by
    refine ⟨min 1 (min (1 / (C * (2 / lo + 1))) (1 / 38 * (2 * β) / L)), by positivity,
      min_le_left _ _, ?_, ?_⟩
    · calc C * _ * (2 / lo + 1)
          ≤ C * (1 / (C * (2 / lo + 1))) * (2 / lo + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((min_le_right _ _).trans (min_le_left _ _)) hC.le) (by positivity)
        _ = 1 := by field_simp
    · calc _ * L ≤ 1 / 38 * (2 * β) / L * L :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hLp.le
        _ = 1 / 38 * (2 * β) := by field_simp
  have hCε : C * ε * 9 ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hεC
    rw [div_add_one hlop.ne', le_div_iff₀ hlop]
    linarith
  refine ⟨α, hαp, β, hβp, lo, ⟨hlop, hlo4⟩, ε, hε, 1 + 38 * (C * (α + 1) + 1), by
    have : 0 ≤ C * (α + 1) := by positivity
    linarith, by rw [hβ, div_mul_cancel₀ _ hlop.ne'],
    fun v v' hv hv' => ?_, fun K hK f hf => ?_⟩
  · have h1 := hτm (v - v')
    have h2 := (le_abs_self _).trans (hτC (v - v') 0)
    rw [hv] at h1
    rw [hv, hτ0, sub_zero, sub_zero] at h2
    have h3 := norm_sub_norm_le v v'
    have h4 := norm_sub_le v v'
    constructor
    · rw [le_div_iff₀ hαp, hlo, hα, show m / (4 * C) * (2 / m) = 1 / (2 * C) by field_simp; ring,
        div_le_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_one hαp, hα, le_div_iff₀ hm]
      nlinarith
  have hK1 : 1 ≤ K := le_trans (by
    have : 0 ≤ C * (α + 1) := by positivity
    linarith) hK
  have hKp : 0 < K := by linarith
  have hτθ : ∀ θ : Circle, m ≤ τ θ ∧ τ θ ≤ C := fun θ => by
    have h1 := hτm θ
    have h2 := (le_abs_self _).trans (hτC θ 0)
    rw [Circle.norm_coe, mul_one] at h1
    rw [hτ0, sub_zero, sub_zero, Circle.norm_coe, mul_one] at h2
    exact ⟨h1, h2⟩
  have hατ : ∀ θ : Circle, 2 ≤ α * τ θ := fun θ => by
    rw [hα, div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith [(hτθ θ).1]
  have hlo2 : ∀ θ : Circle, lo * (α * τ θ) ≤ 1 / 2 := fun θ => by
    rw [show (1 : ℝ) / 2 = lo * (α * C) by rw [hlo, hα]; field_simp; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hτθ θ).2 hαp.le) hlop.le
  obtain ⟨hone, ρ₁, hρc, hρ, hinv, hdiff⟩ := exists_capDistance (b := β * K) hτh hτC hC hαp hατ
    hlo2 hlop hlo4 hε hεC hCε hf
  have hσc : Continuous σ := (LipschitzWith.of_dist_le' (K := C) fun v w => by
    rw [dist_eq_norm, dist_eq_norm]; exact hσC v w).continuous
  have hτc : Continuous τ := (LipschitzWith.of_dist_le' (K := C) fun v w => by
    rw [Real.dist_eq, dist_eq_norm]; exact hτC v w).continuous
  have hC3 : ∀ θ, ∀ ρ ∈ Icc lo 1, ‖capValue σ α β K f θ ρ 0‖ ≤ 1 / 38 := fun θ ρ hρ => by
    have hf0 := hf.norm_le θ ρ hρ 0 (by simpa using hlop.le)
    set v := capReading α (β * K) f θ ρ 0 with hv
    have h1 : ‖v.1‖ ≤ α + 1 := by
      rw [hv, capReading, Prod.fst_sub]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_fst_le _).trans (hf0.trans hε1)))
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg
        (mul_nonneg hαp.le (hlop.le.trans hρ.1))]
      exact mul_le_of_le_one_right hαp.le hρ.2
    have h2 : ‖v.2‖ ≤ 1 := by
      rw [hv, capReading, Prod.snd_sub, smul_zero, zero_sub, norm_neg]
      exact (norm_snd_le _).trans (hf0.trans hε1)
    have h3 := hσC v.1 0
    rw [hσ0, sub_zero, sub_zero] at h3
    rw [capValue, ← hv, norm_smul, norm_inv, Real.norm_of_nonneg hKp.le, inv_mul_le_iff₀ hKp]
    have := norm_add_le (σ v.1) v.2
    have := h3.trans (mul_le_mul_of_nonneg_left h1 hC.le)
    linarith
  refine ⟨fun θ => ⟨hone θ, ?_⟩, ρ₁, hρc, hρ, ?_⟩
  · linarith [(hH (capValue σ α β K f θ 1 0)).2, hC3 θ 1 ⟨by linarith, le_rfl⟩]
  -- the discs
  have hG : ContinuousOn (fun x : Circle × ℂ => capValue σ α β K f x.1 (ρ₁ x) x.2)
      {x | ‖x.2‖ ≤ lo} := by
    have hf' := hf.continuousOn.comp (continuous_id.continuousOn.prodMk hρc)
      fun x hx => ⟨hx, (hρ x hx).1⟩
    have h : ContinuousOn (fun x : Circle × ℂ => capReading α (β * K) f x.1 (ρ₁ x) x.2)
        {x | ‖x.2‖ ≤ lo} := by
      refine ContinuousOn.sub (ContinuousOn.prodMk ?_ ?_) hf'
      · exact (continuousOn_const.mul hρc).smul (by fun_prop)
      · exact (continuousOn_const.div hρc fun x hx =>
          (hlop.trans_le (hρ x hx).1.1).ne').smul (by fun_prop)
    exact ((hσc.comp_continuousOn (continuous_fst.comp_continuousOn h)).add
      (continuous_snd.comp_continuousOn h)).const_smul K⁻¹
  obtain ⟨κ₀, hκ₀, hF⟩ := exists_capFilling hHc hHh one_pos
    (fun z => by simpa using hH z) (a := fun θ : Circle => β * (α * τ θ))
    (continuous_const.mul (continuous_const.mul (hτc.comp continuous_subtype_val)))
    (fun θ => mul_pos hβp (two_pos.trans_le (hατ θ))) hlop
    (fun θ => by
      rw [show lo * (β * (α * τ θ)) = 4 * (α * τ θ) by rw [hβ]; field_simp]
      linarith [hατ θ])
    (by norm_num : (0 : ℝ) ≤ 1 / 38) (by norm_num) hG
    (fun θ => hC3 θ _ (hρ (θ, 0) (by simpa using hlop.le)).1)
    fun θ q hq q' hq' => by
      rw [mem_closedBall_zero_iff] at hq hq'
      refine (norm_capValue_sub_le (A := α * τ θ) hσC hC hαp hβp hlop hε hε1 hK1 hf hq hq'
        (hρ (θ, q) hq).1 (hρ (θ, q') hq').1 (hinv θ q hq) (hdiff θ q q' hq hq')).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← hL]
      refine hεL.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [mul_comm 2 β]
      exact mul_le_mul_of_nonneg_left (hατ θ) hβp.le
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  obtain ⟨F, hFc, hFi, hFim, hFb, hFl, -, hFr⟩ := hF κ hκ
  exact ⟨F, hFc, hFi, hFr, hFim, hFb, hFl⟩

end HandleCalculus.ChainMail

end
