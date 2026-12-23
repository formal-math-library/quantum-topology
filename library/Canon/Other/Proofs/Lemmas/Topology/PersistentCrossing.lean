import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Crossings that cannot be undone

A family of maps of the unit square into space minus the origin, none of which meets the vertical
axis over the boundary, keeps a point over which it meets the upper half of the axis, if at the
first time it has exactly one and meets it transversally there.

Outside the closed upper half-axis the segment to a point below the origin avoids the origin, so
a map of the sphere made from one of the square by such segments is null-homotopic when the
half-axis is missed, and is homotopic to an invertible linear map when it is met once.

## Main results

* `Canon.exists_fst_eq_zero_of_pos`.
-/

noncomputable section

open Set Metric Function
open scoped unitInterval Topology

namespace Canon

/-- Space as plane and height. -/
private abbrev E : Type := (ℝ × ℝ) × ℝ

/-- The sphere in which maps of the square are capped. -/
private abbrev S : Set E := Metric.sphere 0 1

/-- Space minus the origin. -/
private abbrev E₀ : Type := {v : E // v ≠ 0}

/-- The point below the origin. -/
private def south : E := (0, -1)

/-- A point off the closed upper half of the vertical axis. -/
private def OffUpperAxis (v : E) : Prop := v.1 ≠ 0 ∨ v.2 < 0

private theorem OffUpperAxis.ne_zero {v : E} (h : OffUpperAxis v) : v ≠ 0 := by
  rintro rfl
  simp [OffUpperAxis] at h

private theorem OffUpperAxis.segment {v : E} (h : OffUpperAxis v) {t : ℝ} (ht : t ∈ Icc 0 1) :
    OffUpperAxis ((1 - t) • v + t • south) := by
  rcases ht.2.eq_or_lt with rfl | ht1
  · exact .inr (by simp [south])
  rcases h with h | h
  · exact .inl (by simpa [south, sub_eq_zero] using And.intro ht1.ne' h)
  · refine .inr ?_
    have := mul_neg_of_pos_of_neg (sub_pos.2 ht1) h
    simpa [south] using by linarith [ht.1]

/-- How far a point of the sphere is pushed down: not at all above the height `1 / 2`, all the way
below the equator. -/
private def dip (u : E) : ℝ := (projIcc 0 1 zero_le_one (1 - 2 * u.2) : ℝ)

private theorem continuous_dip : Continuous dip :=
  continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))

/-- The map of the sphere made from a map of the plane by pushing down. -/
private def capped (g : ℝ × ℝ → E) (u : E) : E := (1 - dip u) • g u.1 + dip u • south

private theorem one_le_norm_fst {u : E} (hu : ‖u‖ = 1) (h0 : 0 < dip u) (h1 : dip u < 1) :
    1 ≤ ‖u.1‖ := by
  have hlo : 0 < 1 - 2 * u.2 := by
    by_contra! hle
    exact h0.ne' (by simp [dip, projIcc_of_le_left _ hle])
  have hhi : 1 - 2 * u.2 < 1 := by
    by_contra! hle
    exact h1.ne (by simp [dip, projIcc_of_right_le _ hle])
  have h : max ‖u.1‖ ‖u.2‖ = 1 := hu
  have h2 : ‖u.2‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  exact ((max_eq_iff.1 h).resolve_right fun e => h2.ne e.1).1.ge

private theorem capped_ne_zero {g : ℝ × ℝ → E} (hne : ∀ p, g p ≠ 0)
    (hedge : ∀ p, 1 ≤ ‖p‖ → OffUpperAxis (g p)) {u : E} (hu : ‖u‖ = 1) : capped g u ≠ 0 := by
  have hd : dip u ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one (1 - 2 * u.2)).2
  rcases hd.1.eq_or_lt with h | h
  · simp [capped, ← h, hne]
  rcases hd.2.eq_or_lt with h' | h'
  · simp [capped, h', south]
  exact ((hedge _ (one_le_norm_fst hu h h')).segment hd).ne_zero

/-- Families of maps of the plane, off the upper half-axis far from the origin, give homotopic
maps of the sphere. -/
private theorem homotopic_capped {G : ℝ → ℝ × ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hG : ContinuousOn (uncurry G) (Icc a b ×ˢ univ)) (hne : ∀ t ∈ Icc a b, ∀ p, G t p ≠ 0)
    (hedge : ∀ t ∈ Icc a b, ∀ p, 1 ≤ ‖p‖ → OffUpperAxis (G t p)) (F₀ F₁ : C(S, E₀))
    (h₀ : ∀ u, (F₀ u : E) = capped (G a) u) (h₁ : ∀ u, (F₁ u : E) = capped (G b) u) :
    F₀.Homotopic F₁ := by
  set τ : I → ℝ := fun s => a + (s : ℝ) * (b - a)
  have hτ : ∀ s, τ s ∈ Icc a b := fun s =>
    ⟨le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.2 hab)),
      by simp only [τ]; nlinarith [mul_le_of_le_one_left (sub_nonneg.2 hab) s.2.2]⟩
  have hc : Continuous fun x : I × S => G (τ x.1) (x.2 : E).1 :=
    hG.comp_continuous (f := fun x : I × S => (τ x.1, (x.2 : E).1)) (by fun_prop)
      fun x => ⟨hτ _, mem_univ _⟩
  exact ⟨{
    toFun := fun x => ⟨capped (G (τ x.1)) x.2,
      capped_ne_zero (hne _ (hτ _)) (hedge _ (hτ _)) (mem_sphere_zero_iff_norm.1 x.2.2)⟩
    continuous_toFun := Continuous.subtype_mk (by
      have hd : Continuous fun x : I × S => dip (x.2 : E) := continuous_dip.comp (by fun_prop)
      exact ((continuous_const.sub hd).smul hc).add (hd.smul continuous_const)) _
    map_zero_left := fun u => Subtype.ext (by simp [τ, h₀])
    map_one_left := fun u => Subtype.ext (by simp [τ, h₁]) }⟩

/-- A map of the square moved into the box between `lo` and `hi`. -/
private def boxed (x₀ lo hi p : ℝ × ℝ) : ℝ × ℝ :=
  (max lo.1 (min hi.1 (x₀.1 + p.1)), max lo.2 (min hi.2 (x₀.2 + p.2)))

/-- Clamping to an interval round zero keeps the direction. -/
private theorem clamp_mul_self {δ : ℝ} (hδ : 0 ≤ δ) (p : ℝ) :
    max (-δ) (min δ p) * p = min δ |p| * |p| ∧ |max (-δ) (min δ p)| = min δ |p| := by
  rcases le_total 0 p with hp | hp
  · rw [abs_of_nonneg hp, max_eq_right ((neg_nonpos.2 hδ).trans (le_min hδ hp)),
      abs_of_nonneg (le_min hδ hp)]
    exact ⟨rfl, rfl⟩
  · rw [abs_of_nonpos hp, min_eq_right (hp.trans hδ)]
    rcases le_total p (-δ) with h | h
    · rw [max_eq_left h, min_eq_left (le_neg.2 h), abs_neg, abs_of_nonneg hδ]
      exact ⟨(neg_mul_comm δ p), rfl⟩
    · rw [max_eq_right h, min_eq_right (neg_le.1 h), abs_of_nonpos hp]
      exact ⟨(neg_mul_neg p p).symm, rfl⟩

/-- A point close to a clamped one is on the same side as the point that was clamped. -/
private theorem pairing_pos {ε : ℝ} (hε : 0 < ε) {p d w : ℝ × ℝ} (hp : p ≠ 0)
    (hd : d = (max (-ε) (min ε p.1), max (-ε) (min ε p.2))) (hw : ‖w - d‖ ≤ 1 / 4 * ‖d‖) :
    0 < w.1 * p.1 + w.2 * p.2 := by
  obtain ⟨m₁, n₁⟩ := clamp_mul_self hε.le p.1
  obtain ⟨m₂, n₂⟩ := clamp_mul_self hε.le p.2
  have hN : ‖p‖ = max |p.1| |p.2| := rfl
  obtain ⟨k, hk⟩ : ∃ k, k = min ε ‖p‖ := ⟨_, rfl⟩
  have hk0 : 0 < k := hk ▸ lt_min hε (norm_pos_iff.2 hp)
  have hdot : k * ‖p‖ ≤ d.1 * p.1 + d.2 * p.2 := by
    rw [hd, hk, hN]
    dsimp only
    rw [m₁, m₂]
    rcases le_total |p.1| |p.2| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (mul_nonneg (le_min hε.le (abs_nonneg _)) (abs_nonneg _))
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (mul_nonneg (le_min hε.le (abs_nonneg _)) (abs_nonneg _))
  have hdk : ‖d‖ ≤ k := by
    rw [hd, hk, hN]
    exact max_le (n₁.trans_le (min_le_min le_rfl (le_max_left _ _)))
      (n₂.trans_le (min_le_min le_rfl (le_max_right _ _)))
  have ho₁ : |w.1 - d.1| ≤ 1 / 4 * k := (norm_fst_le (w - d)).trans (hw.trans (by linarith))
  have ho₂ : |w.2 - d.2| ≤ 1 / 4 * k := (norm_snd_le (w - d)).trans (hw.trans (by linarith))
  have e₁ := abs_mul (w.1 - d.1) p.1 ▸ neg_abs_le ((w.1 - d.1) * p.1)
  have e₂ := abs_mul (w.2 - d.2) p.2 ▸ neg_abs_le ((w.2 - d.2) * p.2)
  have f₁ := mul_le_mul ho₁ (show |p.1| ≤ ‖p‖ from norm_fst_le p) (abs_nonneg _) (by positivity)
  have f₂ := mul_le_mul ho₂ (show |p.2| ≤ ‖p‖ from norm_snd_le p) (abs_nonneg _) (by positivity)
  linarith [mul_pos hk0 (norm_pos_iff.2 hp)]

/-- A capped map that points the way of an invertible linear map is nowhere opposite to it. -/
private theorem segment_capped_linear_ne_zero (A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) {g : ℝ × ℝ → E}
    (hpos : 0 < (g 0).2)
    (hdir : ∀ p, p ≠ 0 → 0 < (A.symm (g p).1).1 * p.1 + (A.symm (g p).1).2 * p.2)
    {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1 - t) • capped g u + t • A.prodCongr (.refl ℝ ℝ) u ≠ 0 := by
  intro hzero
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hzero
  obtain ⟨l, hl, hlu⟩ : ∃ l ∈ Icc (0 : ℝ) 1, dip u = l := ⟨_, (projIcc 0 1 zero_le_one _).2, rfl⟩
  simp only [capped, south, hlu, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_zero, add_zero, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at h1 h2
  by_cases hp : u.1 = 0
  · -- the poles
    rw [hp] at h2
    replace hu : max ‖u.1‖ ‖u.2‖ = 1 := hu
    rw [hp, norm_zero, max_eq_right (norm_nonneg _)] at hu
    rcases abs_eq (zero_le_one' ℝ) |>.1 hu with e | e
    · rw [show l = 0 by rw [← hlu]; simp [dip, e], e] at h2
      rcases ht.1.eq_or_lt with ht₀ | ht₀
      · rw [← ht₀] at h2; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hpos.le]
    · rw [show l = 1 by rw [← hlu]; simp [dip, e, projIcc_of_right_le], e] at h2
      linarith
  -- elsewhere the planar parts point the same way
  have h1' := congrArg A.symm h1
  simp only [map_add, map_smul, map_zero, A.symm_apply_apply] at h1'
  have hpp : 0 < u.1.1 * u.1.1 + u.1.2 * u.1.2 := by
    rcases not_and_or.1 (fun e : u.1.1 = 0 ∧ u.1.2 = 0 => hp (Prod.ext e.1 e.2)) with e | e <;>
      nlinarith [mul_self_pos.2 e, mul_self_nonneg u.1.1, mul_self_nonneg u.1.2]
  obtain ⟨g₁, g₂⟩ := Prod.ext_iff.1 h1'
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at g₁ g₂
  have hsum : (1 - t) * (1 - l) * ((A.symm (g u.1).1).1 * u.1.1 +
      (A.symm (g u.1).1).2 * u.1.2) + t * (u.1.1 * u.1.1 + u.1.2 * u.1.2) = 0 := by
    linear_combination u.1.1 * g₁ + u.1.2 * g₂
  rcases ht.1.eq_or_lt with ht₀ | ht₀
  · rw [← ht₀] at hsum h2
    simp only [sub_zero, one_mul, zero_mul, add_zero, mul_eq_zero, (hdir _ hp).ne', or_false,
      sub_eq_zero] at hsum
    rw [← hsum] at h2
    norm_num at h2
  · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hl.2)) (hdir _ hp).le,
      mul_pos ht₀ hpp]

variable {Φ : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ} {a b : ℝ}

/-- **A crossing that persists.** In a family of maps of the closed square into space minus the
origin that send the boundary off the vertical axis, if the first map meets the upper half-axis at
one point only, inside and transversally, then the last one meets it inside too. -/
theorem exists_fst_eq_zero_of_pos (hab : a ≤ b)
    (hΦ : ContinuousOn Φ (Icc a b ×ˢ (Icc 0 1 ×ˢ Icc 0 1)))
    (hne : ∀ τ ∈ Icc a b, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Φ (τ, x) ≠ 0)
    (hedge : ∀ τ ∈ Icc a b, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      x ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → (Φ (τ, x)).1 ≠ 0)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (h₀ : (Φ (a, x₀)).1 = 0)
    (hpos : 0 < (Φ (a, x₀)).2)
    (huniq : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (Φ (a, x)).1 = 0 → 0 < (Φ (a, x)).2 → x = x₀)
    {A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ}
    (hA : HasFDerivAt (fun x => (Φ (a, x)).1) (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) x₀) :
    ∃ x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, (Φ (b, x)).1 = 0 ∧ 0 < (Φ (b, x)).2 := by
  by_contra! hnone
  obtain ⟨⟨hs0, hs1⟩, ht0, ht1⟩ := hx₀
  have hoff : ∀ τ ∈ Icc a b, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ((Φ (τ, x)).1 = 0 → ¬ 0 < (Φ (τ, x)).2) → OffUpperAxis (Φ (τ, x)) := fun τ hτ x hx h => by
    by_cases h1 : (Φ (τ, x)).1 = 0
    · exact .inr ((not_lt.1 (h h1)).lt_of_ne fun h2 => hne τ hτ x hx (Prod.ext h1 h2))
    · exact .inl h1
  -- a small box round the point, where the first map is nearly linear
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε > 0, ε ≤ x₀.1 ∧ ε ≤ 1 - x₀.1 ∧ ε ≤ x₀.2 ∧ ε ≤ 1 - x₀.2 ∧
      ∀ d : ℝ × ℝ, ‖d‖ ≤ ε → ‖A.symm ((Φ (a, x₀ + d)).1) - d‖ ≤ 1 / 4 * ‖d‖ := by
    have h' : HasFDerivAt (fun x => A.symm ((Φ (a, x)).1))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x₀ :=
      (A.symm.hasFDerivAt.comp x₀ hA).congr_fderiv A.coe_symm_comp_coe
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      ((hasFDerivAt_iff_isLittleO_nhds_zero.1 h').def (show (0 : ℝ) < 1 / 4 by norm_num))
    refine ⟨min (r / 2) (min (min x₀.1 (1 - x₀.1)) (min x₀.2 (1 - x₀.2))),
      lt_min (by positivity) (lt_min (lt_min hs0 (by linarith)) (lt_min ht0 (by linarith))),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), fun d hd => ?_⟩
    have := hball (y := d) (by
      rw [dist_zero_right]
      linarith [hd.trans (min_le_left _ _), hr])
    simpa [h₀] using this
  obtain ⟨he₁, he₂, he₃, he₄, hlin⟩ := hsmall
  -- the boxes between the small one and the square
  set lo : ℝ → ℝ × ℝ := fun θ => (θ * (x₀.1 - ε), θ * (x₀.2 - ε))
  set hi : ℝ → ℝ × ℝ := fun θ => (1 - θ * (1 - x₀.1 - ε), 1 - θ * (1 - x₀.2 - ε))
  have hbox : ∀ θ ∈ Icc (0 : ℝ) 1, (lo θ).1 ∈ Ico 0 x₀.1 ∧ (lo θ).2 ∈ Ico 0 x₀.2 ∧
      (hi θ).1 ∈ Ioc x₀.1 1 ∧ (hi θ).2 ∈ Ioc x₀.2 1 := fun θ hθ => by
    refine ⟨⟨mul_nonneg hθ.1 (by linarith), ?_⟩, ⟨mul_nonneg hθ.1 (by linarith), ?_⟩,
      ⟨?_, sub_le_self _ (mul_nonneg hθ.1 (by linarith))⟩,
      ⟨?_, sub_le_self _ (mul_nonneg hθ.1 (by linarith))⟩⟩ <;> simp only [lo, hi] <;>
      nlinarith [mul_le_of_le_one_left (show 0 ≤ x₀.1 - ε by linarith) hθ.2,
        mul_le_of_le_one_left (show 0 ≤ x₀.2 - ε by linarith) hθ.2,
        mul_le_of_le_one_left (show 0 ≤ 1 - x₀.1 - ε by linarith) hθ.2,
        mul_le_of_le_one_left (show 0 ≤ 1 - x₀.2 - ε by linarith) hθ.2]
  set q : ℝ → ℝ × ℝ → ℝ × ℝ := fun θ p => boxed x₀ (lo θ) (hi θ) p
  have hqc : Continuous (uncurry q) := by
    simp only [q, boxed, lo, hi]; fun_prop
  have hq : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p, q θ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun θ hθ p => by
    obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, ⟨c₁, d₁⟩, c₂, d₂⟩ := hbox θ hθ
    exact ⟨⟨le_max_of_le_left a₁, max_le (by linarith) ((min_le_left _ _).trans d₁)⟩,
      ⟨le_max_of_le_left a₂, max_le (by linarith) ((min_le_left _ _).trans d₂)⟩⟩
  -- far out the box map reaches the boundary of the box
  have hfar : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, 1 ≤ ‖p‖ →
      (q θ p).1 = (lo θ).1 ∨ (q θ p).1 = (hi θ).1 ∨ (q θ p).2 = (lo θ).2 ∨
        (q θ p).2 = (hi θ).2 := fun θ hθ p hp => by
    obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, ⟨c₁, d₁⟩, c₂, d₂⟩ := hbox θ hθ
    rcases le_max_iff.1 hp with h | h <;> rcases le_abs.1 h with h | h
    · exact .inr (.inl (by
        simp only [q, boxed]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]))
    · exact .inl (by
        simp only [q, boxed]; rw [max_eq_left ((min_le_right _ _).trans (by linarith))])
    · exact .inr (.inr (.inr (by
        simp only [q, boxed]; rw [min_eq_left (by linarith), max_eq_right (by linarith)])))
    · exact .inr (.inr (.inl (by
        simp only [q, boxed]; rw [max_eq_left ((min_le_right _ _).trans (by linarith))])))
  have ha := left_mem_Icc.2 hab
  have hshrunk : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, 1 ≤ ‖p‖ → OffUpperAxis (Φ (a, q θ p)) :=
    fun θ hθ p hp => hoff a ha _ (hq θ hθ p) fun h1 h2 => by
      have he := huniq _ (hq θ hθ p) h1 h2
      obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, ⟨c₁, d₁⟩, c₂, d₂⟩ := hbox θ hθ
      rcases hfar θ hθ p hp with e | e | e | e <;> rw [he] at e <;> linarith
  have hedge₀ : ∀ τ ∈ Icc a b, ∀ p : ℝ × ℝ, 1 ≤ ‖p‖ → OffUpperAxis (Φ (τ, q 0 p)) :=
    fun τ hτ p hp => .inl (hedge τ hτ _ (hq 0 (left_mem_Icc.2 zero_le_one) p) fun hmem => by
      obtain ⟨⟨a₁, b₁⟩, a₂, b₂⟩ := hmem
      rcases hfar 0 (left_mem_Icc.2 zero_le_one) p hp with e | e | e | e <;>
        simp [lo, hi] at e <;> linarith)
  -- the maps of the sphere at the two times
  have mk : ∀ {τ θ : ℝ}, τ ∈ Icc a b → θ ∈ Icc (0 : ℝ) 1 →
      (∀ p : ℝ × ℝ, 1 ≤ ‖p‖ → OffUpperAxis (Φ (τ, q θ p))) →
      ∃ F : C(S, E₀), ∀ u, (F u : E) = capped (fun p => Φ (τ, q θ p)) u := fun {τ θ} hτ hθ h => by
    have hc : Continuous fun u : S => Φ (τ, q θ (u : E).1) :=
      hΦ.comp_continuous (f := fun u : S => (τ, q θ (u : E).1))
        (continuous_const.prodMk (hqc.comp (continuous_const.prodMk (by fun_prop))))
        fun u => ⟨hτ, hq θ hθ _⟩
    have hd : Continuous fun u : S => dip (u : E) := continuous_dip.comp continuous_subtype_val
    exact ⟨⟨fun u => ⟨capped (fun p => Φ (τ, q θ p)) u,
      capped_ne_zero (fun p => hne τ hτ _ (hq θ hθ p)) h (mem_sphere_zero_iff_norm.1 u.2)⟩,
      (((continuous_const.sub hd).smul hc).add (hd.smul continuous_const)).subtype_mk _⟩,
      fun u => rfl⟩
  obtain ⟨F₁, hF₁⟩ := mk ha (right_mem_Icc.2 zero_le_one) (hshrunk 1 (right_mem_Icc.2 zero_le_one))
  obtain ⟨F₀, hF₀⟩ := mk ha (left_mem_Icc.2 zero_le_one) (hedge₀ a ha)
  have hb := right_mem_Icc.2 hab
  obtain ⟨Fb, hFb⟩ := mk hb (left_mem_Icc.2 zero_le_one) (hedge₀ b hb)
  have h10 : F₀.Homotopic F₁ := by
    refine homotopic_capped (G := fun θ p => Φ (a, q θ p)) zero_le_one ?_
      (fun θ hθ p => hne a ha _ (hq θ hθ p)) hshrunk F₀ F₁ hF₀ hF₁
    exact hΦ.comp (continuous_const.prodMk hqc).continuousOn fun x hx => ⟨ha, hq _ hx.1 _⟩
  have h0b : F₀.Homotopic Fb := by
    refine homotopic_capped (G := fun τ p => Φ (τ, q 0 p)) hab ?_
      (fun τ hτ p => hne τ hτ _ (hq 0 (left_mem_Icc.2 zero_le_one) p)) hedge₀ F₀ Fb hF₀ hFb
    exact hΦ.comp (continuous_fst.prodMk
        (hqc.comp (continuous_const.prodMk continuous_snd))).continuousOn
      fun x hx => ⟨hx.1, hq 0 (left_mem_Icc.2 zero_le_one) _⟩
  -- the last map is null-homotopic
  let N : C(S, E₀) := ContinuousMap.const _ ⟨south, by simp [south]⟩
  have hbN : Fb.Homotopic N := homotopic_of_forall_segment _ _ fun u t => by
    refine (OffUpperAxis.segment ?_ t.2).ne_zero
    rw [hFb]
    refine OffUpperAxis.segment ?_ (projIcc 0 1 zero_le_one _).2
    refine hoff b hb _ (hq 0 (left_mem_Icc.2 zero_le_one) _) fun h1 h2 => ?_
    exact (hnone _ (not_not.1 fun hmem =>
      hedge b hb _ (hq 0 (left_mem_Icc.2 zero_le_one) _) hmem h1) h1).not_gt h2
  -- the first is linear
  let lin : E ≃L[ℝ] E := A.prodCongr (.refl ℝ ℝ)
  let J : C(S, E₀) := ⟨fun u => ⟨lin (u : E), fun h => ne_of_mem_sphere u.2 one_ne_zero
    (lin.injective (by simpa using h))⟩, (lin.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hq₁ : q 1 0 = x₀ := by
    simp only [q, boxed, lo, hi, one_mul, Prod.fst_zero, Prod.snd_zero, add_zero]
    rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith)]
  have h1J : F₁.Homotopic J := homotopic_of_forall_segment _ _ fun u t => by
    rw [hF₁]
    refine segment_capped_linear_ne_zero A (g := fun p => Φ (a, q 1 p)) ?_ (fun p hp => ?_)
      (mem_sphere_zero_iff_norm.1 u.2) t.2
    · simpa [hq₁] using hpos
    set d : ℝ × ℝ := q 1 p - x₀ with hdd
    have hd : d = (max (-ε) (min ε p.1), max (-ε) (min ε p.2)) := by
      simp only [hdd, q, boxed, lo, hi]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, one_mul] <;>
        rw [← max_sub_sub_right, ← min_sub_sub_right] <;> ring_nf
    have hlin' := hlin d (by
      rw [hd]
      exact max_le ((clamp_mul_self hε.le p.1).2.trans_le (min_le_left _ _))
        ((clamp_mul_self hε.le p.2).2.trans_le (min_le_left _ _)))
    rw [hdd, add_sub_cancel, ← hdd] at hlin'
    exact pairing_pos hε hp hd hlin'
  -- so the inclusion of the sphere would be null-homotopic
  let M : C(E₀, E₀) := ⟨fun v => ⟨lin.symm (v : E), fun h => v.2
    (lin.symm.injective (by simpa using h))⟩,
    (lin.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hJN : J.Homotopic N := h1J.symm.trans (h10.symm.trans (h0b.trans hbN))
  refine not_homotopic_const_of_coe_eq (M.comp J) (fun u => by simp [M, J])
    (M ⟨south, by simp [south]⟩) ?_
  exact (ContinuousMap.Homotopic.refl M).comp hJN

end Canon

end
