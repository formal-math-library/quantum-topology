/-
Tests for plat closures of diffeomorphisms of the plane.
-/
import Canon.Diagram.RationalTangle
import Canon.Published3.Knot.DiffeomorphismPlat
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Tests for `Published3.platClosure`, `Published3.rationalTwist` and `Published3.rationalTangle`

* Examples: the plat closure of the identity consists of `n` round circles; twists about the
  midpoint of a cup do not change a plat closure.
* Properties: the plat closure for the continued fraction of `p / q` is connected, a knot, exactly
  when `p` is odd; the two kinds of half twists turn in opposite senses.
* The rational tangle: the two trivial tangles, the ends and which of them are joined, and innermost
  twists that do not entangle the arcs.  A knot with the denominator closure of the diagram
  `Diagram.rationalTangle` as a diagram is the denominator closure of the tangle: this is
  `Published3.Links.RationalTangle.ambientIsotopic_carrier`.
-/

namespace Published3

namespace DiffeomorphismPlatSanity

open scoped ContDiff Manifold

/-! ### The identity -/

/-- The plat closure of the identity is the union of `n` round circles of radius `1 / 2`, which
stand on the real axis in a row. -/
theorem platClosure_refl (n : ℕ) : platClosure n (Diffeomorph.refl _ ℂ ∞) =
    {x | x 1 = 0 ∧ ∃ i : ℕ, i < n ∧
      (x 0 - (2 * (i : ℝ) + 1 / 2)) ^ 2 + (x 2 : ℝ) ^ 2 = (1 / 2) ^ 2} := by
  ext x
  constructor
  · rintro ⟨i, hi, ⟨w, h⟩, ⟨h₁, h₂, h₃⟩, rfl | rfl⟩
    · exact ⟨h₁, i, hi, h₃⟩
    · refine ⟨h₁, i, hi, ?_⟩
      show (w.re - (2 * i + 1 / 2)) ^ 2 + (-h) ^ 2 = (1 / 2) ^ 2
      rw [neg_sq]
      exact h₃
  · rintro ⟨h₁, i, hi, h₂⟩
    refine ⟨i, hi, (⟨x 0, 0⟩, |x 2|), ⟨rfl, abs_nonneg _, ?_⟩, ?_⟩
    · show (x 0 - (2 * i + 1 / 2)) ^ 2 + |x 2| ^ 2 = (1 / 2) ^ 2
      rwa [sq_abs]
    · rcases le_total 0 (x 2) with h | h
      · left
        ext j
        fin_cases j
        · rfl
        · exact h₁
        · exact (abs_of_nonneg h).symm
      · right
        ext j
        fin_cases j
        · rfl
        · exact h₁
        · show x 2 = -|x 2|
          rw [abs_of_nonpos h, neg_neg]

/-- Above the plane a plat closure does not depend on the diffeomorphism. -/
theorem mem_platClosure_of_pos (n : ℕ) (φ : ℂ ≃ₘ[ℝ] ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : 0 < x 2) : x ∈ platClosure n φ ↔ x ∈ platClosure n (Diffeomorph.refl _ ℂ ∞) := by
  have key : ∀ ψ : ℂ ≃ₘ[ℝ] ℂ, x ∈ platClosure n ψ → ∀ χ : ℂ ≃ₘ[ℝ] ℂ, x ∈ platClosure n χ := by
    rintro ψ ⟨i, hi, p, hp, rfl | rfl⟩ χ
    · exact ⟨i, hi, p, hp, Or.inl rfl⟩
    · exact absurd hx (not_lt.2 (neg_nonpos.2 hp.2.1))
  exact ⟨fun h => key _ h _, fun h => key _ h _⟩

/-! ### Twists of a cup -/

/-- On its inner disc the power `k` of a half twist is the multiplication by `(-1) ^ k`. -/
theorem smoothHalfTwist_apply_of_le (ρ : TwistProfile) (c z : ℂ) (k : ℤ) (h : ‖z - c‖ ≤ ρ.inner) :
    smoothHalfTwist ρ c k z = c + (-1) ^ k * (z - c) := by
  show c + Complex.exp ((k * Real.pi * ρ ‖z - c‖ : ℝ) * Complex.I) * (z - c) = _
  rw [ρ.eq_one _ h, mul_one, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Outside its outer disc a half twist moves nothing. -/
theorem smoothHalfTwist_apply_of_ge (ρ : TwistProfile) (c z : ℂ) (k : ℤ) (h : ρ.outer ≤ ‖z - c‖) :
    smoothHalfTwist ρ c k z = z := by
  show c + Complex.exp ((k * Real.pi * ρ ‖z - c‖ : ℝ) * Complex.I) * (z - c) = z
  simp [ρ.eq_zero _ h]

/-- The power zero of a half twist moves nothing. -/
theorem smoothHalfTwist_zero (ρ : TwistProfile) (c z : ℂ) : smoothHalfTwist ρ c 0 z = z := by
  show ρ.rotate c ((0 : ℤ) * Real.pi) z = z
  rw [Int.cast_zero, zero_mul, ρ.rotate_zero]

/-- The points under a cap lie on the segment between its ends. -/
theorem abs_re_sub_le {i : ℕ} {p : ℂ × ℝ} (hp : p ∈ cap i) :
    |p.1.re - (2 * i + 1 / 2)| ≤ 1 / 2 :=
  abs_le_of_sq_le_sq (by nlinarith [hp.2.2, sq_nonneg p.2]) (by norm_num)

/-- The distance of a point under a cap to a point of the real axis. -/
theorem norm_sub_eq {i : ℕ} {p : ℂ × ℝ} (hp : p ∈ cap i) (r : ℝ) : ‖p.1 - r‖ = |p.1.re - r| := by
  rw [show p.1 - r = ((p.1.re - r : ℝ) : ℂ) from Complex.ext (by simp) (by simp [hp.1]),
    Complex.norm_real, Real.norm_eq_abs]

/-- The points under another cap are far from the midpoint of a cap. -/
theorem le_norm_sub {i j : ℕ} (hij : i ≠ j) {p : ℂ × ℝ} (hp : p ∈ cap j) :
    3 / 2 ≤ ‖p.1 - ((2 * i + 1 / 2 : ℝ) : ℂ)‖ := by
  rw [norm_sub_eq hp]
  have h := abs_le.1 (abs_re_sub_le hp)
  rcases lt_or_gt_of_ne hij with h' | h'
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
    exact (by linarith : (3 / 2 : ℝ) ≤ p.1.re - (2 * i + 1 / 2)).trans (le_abs_self _)
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
    exact (by linarith : (3 / 2 : ℝ) ≤ -(p.1.re - (2 * i + 1 / 2))).trans (neg_le_abs _)

/-- A half twist about the midpoint of a cap maps the cap to itself, and fixes the other caps. -/
theorem twist_mem_cap (ρ : TwistProfile) (h₁ : 1 / 2 ≤ ρ.inner) (h₂ : ρ.outer ≤ 3 / 2) (i j : ℕ)
    (k : ℤ) {p : ℂ × ℝ} (hp : p ∈ cap j) :
    (smoothHalfTwist ρ ((2 * i + 1 / 2 : ℝ) : ℂ) k p.1, p.2) ∈ cap j := by
  by_cases hij : i = j
  · subst hij
    have h : ‖p.1 - ((2 * i + 1 / 2 : ℝ) : ℂ)‖ ≤ ρ.inner := by
      rw [norm_sub_eq hp]
      exact (abs_re_sub_le hp).trans h₁
    rw [smoothHalfTwist_apply_of_le _ _ _ _ h]
    rcases Int.even_or_odd k with hk | hk
    · rw [hk.neg_one_zpow, one_mul, add_sub_cancel]
      exact hp
    · rw [hk.neg_one_zpow]
      refine ⟨?_, hp.2.1, ?_⟩
      · simp [hp.1]
      · have := hp.2.2
        simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.neg_im,
          Complex.one_im, Complex.sub_re, Complex.ofReal_re]
        linarith
  · rw [smoothHalfTwist_apply_of_ge _ _ _ _ (h₂.trans (le_norm_sub hij hp))]
    exact hp

/-- Half twists about the midpoint of a cup do not change a plat closure, when they act first: the
two ends of the cup change places. -/
theorem platClosure_twist_trans (ρ : TwistProfile) (h₁ : 1 / 2 ≤ ρ.inner) (h₂ : ρ.outer ≤ 3 / 2)
    (n i : ℕ) (k : ℤ) (φ : ℂ ≃ₘ[ℝ] ℂ) :
    platClosure n ((smoothHalfTwist ρ ((2 * i + 1 / 2 : ℝ) : ℂ) k).trans φ) = platClosure n φ := by
  ext x
  constructor
  · rintro ⟨j, hj, p, hp, h | h⟩
    · exact ⟨j, hj, p, hp, Or.inl h⟩
    · exact ⟨j, hj, _, twist_mem_cap ρ h₁ h₂ i j k hp, Or.inr h⟩
  · rintro ⟨j, hj, p, hp, h | h⟩
    · exact ⟨j, hj, p, hp, Or.inl h⟩
    · refine ⟨j, hj, _, twist_mem_cap ρ h₁ h₂ i j (-k) hp, Or.inr ?_⟩
      have h₃ : smoothHalfTwist ρ ((2 * i + 1 / 2 : ℝ) : ℂ) k
          (smoothHalfTwist ρ ((2 * i + 1 / 2 : ℝ) : ℂ) (-k) p.1) = p.1 := by
        have := ρ.rotate_rotate ((2 * i + 1 / 2 : ℝ) : ℂ) (k * Real.pi) ((-k : ℤ) * Real.pi) p.1
        rw [Int.cast_neg, neg_mul, add_neg_cancel, ρ.rotate_zero, ← neg_mul, ← Int.cast_neg] at this
        exact this
      show x = !₂[(φ (smoothHalfTwist ρ _ k (smoothHalfTwist ρ _ (-k) p.1))).re,
        (φ (smoothHalfTwist ρ _ k (smoothHalfTwist ρ _ (-k) p.1))).im, -p.2]
      rw [h₃]
      exact h

/-! ### Components of a plat with four pegs -/

/-- The part of a plat closure above the plane that comes from one cap. -/
def upperArc (i : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun p : ℂ × ℝ => !₂[p.1.re, p.1.im, p.2]) '' cap i

/-- The part of a plat closure below the plane that comes from one cap. -/
def lowerArc (φ : ℂ ≃ₘ[ℝ] ℂ) (i : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun p : ℂ × ℝ => !₂[(φ p.1).re, (φ p.1).im, -p.2]) '' cap i

theorem platClosure_two (φ : ℂ ≃ₘ[ℝ] ℂ) :
    platClosure 2 φ = upperArc 0 ∪ upperArc 1 ∪ (lowerArc φ 0 ∪ lowerArc φ 1) := by
  ext x
  constructor
  · rintro ⟨i, hi, p, hp, rfl | rfl⟩
    · interval_cases i
      exacts [Or.inl (Or.inl ⟨p, hp, rfl⟩), Or.inl (Or.inr ⟨p, hp, rfl⟩)]
    · interval_cases i
      exacts [Or.inr (Or.inl ⟨p, hp, rfl⟩), Or.inr (Or.inr ⟨p, hp, rfl⟩)]
  · rintro ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩))
    exacts [⟨0, by norm_num, p, hp, Or.inl rfl⟩, ⟨1, by norm_num, p, hp, Or.inl rfl⟩,
      ⟨0, by norm_num, p, hp, Or.inr rfl⟩, ⟨1, by norm_num, p, hp, Or.inr rfl⟩]

/-- A cap is the image of an interval. -/
theorem image_Icc_eq_cap (i : ℕ) :
    (fun t : ℝ => (((2 * i + 1 / 2 + Real.cos t / 2 : ℝ) : ℂ), Real.sin t / 2)) ''
      Set.Icc 0 Real.pi = cap i := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Complex.ofReal_im _, div_nonneg (Real.sin_nonneg_of_mem_Icc ht) two_pos.le, ?_⟩
    show (2 * (i : ℝ) + 1 / 2 + Real.cos t / 2 - (2 * i + 1 / 2)) ^ 2 + (Real.sin t / 2) ^ 2 = _
    linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq t
  · intro hp
    have h := abs_le.1 (abs_re_sub_le hp)
    set u := 2 * (p.1.re - (2 * i + 1 / 2)) with hu
    have h₁ : Real.cos (Real.arccos u) = u :=
      Real.cos_arccos (by linarith [h.1]) (by linarith [h.2])
    refine ⟨Real.arccos u, ⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩, Prod.ext ?_ ?_⟩
    · refine Complex.ext ?_ ?_
      · show 2 * (i : ℝ) + 1 / 2 + Real.cos (Real.arccos u) / 2 = p.1.re
        rw [h₁]
        linarith
      · exact hp.1.symm
    · show Real.sin (Real.arccos u) / 2 = p.2
      rw [Real.sin_arccos, div_eq_iff two_ne_zero, Real.sqrt_eq_iff_eq_sq ?_ (by linarith [hp.2.1])]
      · linear_combination -4 * hp.2.2
      · nlinarith [h.1, h.2]

theorem isCompact_cap (i : ℕ) : IsCompact (cap i) := by
  rw [← image_Icc_eq_cap]
  exact isCompact_Icc.image (by fun_prop)

theorem isConnected_cap (i : ℕ) : IsConnected (cap i) := by
  rw [← image_Icc_eq_cap]
  exact (isConnected_Icc Real.pi_pos.le).image _ (by fun_prop)

theorem continuous_point {f : ℂ × ℝ → ℂ} {g : ℂ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => (!₂[(f p).re, (f p).im, g p] : EuclideanSpace ℝ (Fin 3)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [Complex.continuous_re.comp hf, Complex.continuous_im.comp hf, hg]

theorem isConnected_upperArc (i : ℕ) : IsConnected (upperArc i) :=
  (isConnected_cap i).image _ (continuous_point continuous_fst continuous_snd).continuousOn

theorem isConnected_lowerArc (φ : ℂ ≃ₘ[ℝ] ℂ) (i : ℕ) : IsConnected (lowerArc φ i) :=
  (isConnected_cap i).image _
    (continuous_point (φ.continuous.comp continuous_fst) continuous_snd.neg).continuousOn

theorem isClosed_upperArc (i : ℕ) : IsClosed (upperArc i) :=
  ((isCompact_cap i).image (continuous_point continuous_fst continuous_snd)).isClosed

theorem isClosed_lowerArc (φ : ℂ ≃ₘ[ℝ] ℂ) (i : ℕ) : IsClosed (lowerArc φ i) :=
  ((isCompact_cap i).image
    (continuous_point (φ.continuous.comp continuous_fst) continuous_snd.neg)).isClosed

/-- The two ends of a cap. -/
theorem mem_cap_zero {i : ℕ} {w : ℂ} :
    (w, (0 : ℝ)) ∈ cap i ↔ w = ((2 * i : ℕ) : ℂ) ∨ w = ((2 * i + 1 : ℕ) : ℂ) := by
  constructor
  · rintro ⟨h₁, -, h₂⟩
    have h₃ : (w.re - 2 * i) * (w.re - (2 * i + 1)) = 0 := by linear_combination h₂
    rcases mul_eq_zero.1 h₃ with h | h
    · exact Or.inl (Complex.ext (by push_cast; simp; linarith) (by push_cast; simpa using h₁))
    · exact Or.inr (Complex.ext (by push_cast; simp; linarith) (by push_cast; simpa using h₁))
  · rintro (rfl | rfl)
    · exact ⟨by push_cast; simp, le_rfl, by push_cast; simp⟩
    · exact ⟨by push_cast; simp, le_rfl, by push_cast; simp; norm_num⟩

/-- Two points of space with equal coordinates. -/
theorem point_eq {w z : ℂ} {h k : ℝ}
    (H : (!₂[w.re, w.im, h] : EuclideanSpace ℝ (Fin 3)) = !₂[z.re, z.im, k]) : w = z ∧ h = k :=
  ⟨Complex.ext (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) H)
    (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) H),
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) H⟩

theorem disjoint_cap {i j : ℕ} (hij : i ≠ j) {p q : ℂ × ℝ} (hp : p ∈ cap i) (hq : q ∈ cap j)
    (h : p.1 = q.1) : False := by
  have h₁ := le_norm_sub hij hq
  rw [← h, norm_sub_eq hp] at h₁
  linarith [abs_re_sub_le hp]

theorem disjoint_upperArc {i j : ℕ} (hij : i ≠ j) : Disjoint (upperArc i) (upperArc j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  exact disjoint_cap hij hp hq (point_eq h).1.symm

theorem disjoint_lowerArc (φ : ℂ ≃ₘ[ℝ] ℂ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (lowerArc φ i) (lowerArc φ j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  exact disjoint_cap hij hp hq (φ.injective (point_eq h).1.symm)

/-- An upper and a lower arc meet in the pegs where both end. -/
theorem upperArc_inter_lowerArc {φ : ℂ ≃ₘ[ℝ] ℂ} {i j a b : ℕ} (ha : φ ((2 * j : ℕ) : ℂ) = (a : ℂ))
    (hb : φ ((2 * j + 1 : ℕ) : ℂ) = (b : ℂ)) : (upperArc i ∩ lowerArc φ j).Nonempty ↔
      (a = 2 * i ∨ a = 2 * i + 1) ∨ b = 2 * i ∨ b = 2 * i + 1 := by
  constructor
  · rintro ⟨_, ⟨⟨w, h⟩, hp, rfl⟩, ⟨z, k⟩, hq, H⟩
    obtain ⟨H₁, H₂⟩ := point_eq H
    have hh : h = 0 := le_antisymm (by linarith [hq.2.1, H₂]) hp.2.1
    have hk : k = 0 := by rw [hh] at H₂; exact neg_eq_zero.1 H₂
    subst hh hk
    change φ z = w at H₁
    rcases mem_cap_zero.1 hq with rfl | rfl
    · rw [ha] at H₁
      rcases mem_cap_zero.1 hp with rfl | rfl
      exacts [Or.inl (Or.inl (Nat.cast_injective H₁)), Or.inl (Or.inr (Nat.cast_injective H₁))]
    · rw [hb] at H₁
      rcases mem_cap_zero.1 hp with rfl | rfl
      exacts [Or.inr (Or.inl (Nat.cast_injective H₁)), Or.inr (Or.inr (Nat.cast_injective H₁))]
  · have key : ∀ m n : ℕ, (((m : ℕ) : ℂ), (0 : ℝ)) ∈ cap i → (((n : ℕ) : ℂ), (0 : ℝ)) ∈ cap j →
        φ (n : ℂ) = m → (upperArc i ∩ lowerArc φ j).Nonempty := by
      intro m n hm hn h
      refine ⟨_, ⟨_, hm, rfl⟩, _, hn, ?_⟩
      show (!₂[(φ (n : ℂ)).re, (φ (n : ℂ)).im, -0] : EuclideanSpace ℝ (Fin 3)) = _
      rw [h, neg_zero]
    rintro ((rfl | rfl) | (rfl | rfl))
    exacts [key _ _ (mem_cap_zero.2 (Or.inl rfl)) (mem_cap_zero.2 (Or.inl rfl)) ha,
      key _ _ (mem_cap_zero.2 (Or.inr rfl)) (mem_cap_zero.2 (Or.inl rfl)) ha,
      key _ _ (mem_cap_zero.2 (Or.inl rfl)) (mem_cap_zero.2 (Or.inr rfl)) hb,
      key _ _ (mem_cap_zero.2 (Or.inr rfl)) (mem_cap_zero.2 (Or.inr rfl)) hb]

/-- The union of two disjoint closed sets is not connected. -/
theorem not_isConnected {X : Type*} [TopologicalSpace X] {s t : Set X} (hs : IsClosed s)
    (ht : IsClosed t) (hs' : s.Nonempty) (ht' : t.Nonempty) (h : Disjoint s t) :
    ¬ IsConnected (s ∪ t) := by
  rintro ⟨-, hc⟩
  obtain ⟨x, -, hx⟩ := isPreconnected_closed_iff.1 hc s t hs ht subset_rfl
    (hs'.mono fun x hx => ⟨Or.inl hx, hx⟩) (ht'.mono fun x hx => ⟨Or.inr hx, hx⟩)
  exact Set.disjoint_left.1 h hx.1 hx.2

/-- A plat with four pegs is connected, a knot, exactly when the first cup ends under both caps. -/
theorem isConnected_platClosure_two (φ : ℂ ≃ₘ[ℝ] ℂ) (σ : Equiv.Perm (Fin 4))
    (hσ : ∀ j : Fin 4, φ ((j : ℕ) : ℂ) = ((σ j : ℕ) : ℂ)) :
    IsConnected (platClosure 2 φ) ↔ ((σ 0).val < 2 ↔ ¬ (σ 1).val < 2) := by
  have h₀ (i : ℕ) := upperArc_inter_lowerArc (i := i) (j := 0) (hσ 0) (hσ 1)
  have h₁ (i : ℕ) := upperArc_inter_lowerArc (i := i) (j := 1) (hσ 2) (hσ 3)
  have hne (j k : Fin 4) (h : j ≠ k) : (σ j).val ≠ (σ k).val := fun e => h (σ.injective (Fin.ext e))
  have := hne 0 1 (by decide)
  have := hne 0 2 (by decide)
  have := hne 0 3 (by decide)
  have := hne 1 2 (by decide)
  have := hne 1 3 (by decide)
  have := hne 2 3 (by decide)
  have hA := isConnected_upperArc
  have hB := isConnected_lowerArc φ
  have hA' := isClosed_upperArc
  have hB' := isClosed_lowerArc φ
  rw [platClosure_two]
  by_cases h : (σ 0).val < 2 ↔ ¬ (σ 1).val < 2
  · refine iff_of_true ?_ h
    rw [← Set.union_assoc]
    refine IsConnected.union (((h₁ 0).2 (by omega)).mono ?_) ?_ (hB 1)
    · exact Set.inter_subset_inter_left _ (Set.subset_union_left.trans Set.subset_union_left)
    · rw [Set.union_right_comm]
      refine IsConnected.union (((h₀ 1).2 (by omega)).mono ?_) ?_ (hA 1)
      · rw [Set.inter_comm]
        exact Set.inter_subset_inter_left _ Set.subset_union_right
      · exact IsConnected.union ((h₀ 0).2 (by omega)) (hA 0) (hB 0)
  · refine iff_of_false ?_ h
    have hd (i j : ℕ) (h : ¬ (upperArc i ∩ lowerArc φ j).Nonempty) :
        Disjoint (upperArc i) (lowerArc φ j) :=
      Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 h)
    by_cases h' : (σ 0).val < 2
    · rw [Set.union_union_union_comm]
      refine not_isConnected ((hA' 0).union (hB' 0)) ((hA' 1).union (hB' 1))
        (hA 0).nonempty.inl (hA 1).nonempty.inl ?_
      rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨disjoint_upperArc zero_ne_one, hd 0 1 fun e => by have := (h₁ 0).1 e; omega⟩,
        (hd 1 0 fun e => by have := (h₀ 1).1 e; omega).symm, disjoint_lowerArc φ zero_ne_one⟩
    · rw [Set.union_comm (upperArc 0), Set.union_union_union_comm]
      refine not_isConnected ((hA' 1).union (hB' 0)) ((hA' 0).union (hB' 1))
        (hA 1).nonempty.inl (hA 0).nonempty.inl ?_
      rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨disjoint_upperArc one_ne_zero, hd 1 1 fun e => by have := (h₁ 1).1 e; omega⟩,
        (hd 0 0 fun e => by have := (h₀ 0).1 e; omega).symm, disjoint_lowerArc φ zero_ne_one⟩

/-! ### Continued fractions -/

open Equiv

/-- The powers of a transposition. -/
theorem swap_zpow {α : Type*} [DecidableEq α] (x y : α) (k : ℤ) :
    swap x y ^ k = if Even k then 1 else swap x y := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · rw [if_pos (even_two_mul m), zpow_mul, zpow_two, swap_mul_self, one_zpow]
  · rw [if_neg (Int.not_even_iff_odd.2 (odd_two_mul_add_one m)), zpow_add_one, zpow_mul, zpow_two,
      swap_mul_self, one_zpow, one_mul]

/-- The powers of the half twist about the midpoint of the pegs `m` and `m + 1` exchange these pegs
or not, and they fix the other pegs. -/
theorem smoothHalfTwist_peg (ρ : TwistProfile) (h₁ : 1 / 2 ≤ ρ.inner) (h₂ : ρ.outer ≤ 3 / 2)
    (m j : ℕ) (k : ℤ) : smoothHalfTwist ρ (m + 1 / 2) k (j : ℂ) = ((swap m (m + 1) ^ k) j : ℕ) := by
  have hn : ‖(j : ℂ) - (m + 1 / 2)‖ = |(j : ℝ) - (m + 1 / 2)| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  by_cases hj : j = m ∨ j = m + 1
  · have h : ‖(j : ℂ) - (m + 1 / 2)‖ ≤ ρ.inner := by
      rw [hn]
      refine le_trans ?_ h₁
      rcases hj with rfl | rfl
      · rw [abs_le]
        constructor <;> linarith
      · rw [abs_le]
        push_cast
        constructor <;> linarith
    rw [smoothHalfTwist_apply_of_le _ _ _ _ h, swap_zpow]
    split_ifs with hk
    · rw [hk.neg_one_zpow, one_mul, add_sub_cancel, Perm.one_apply]
    · rw [(Int.not_even_iff_odd.1 hk).neg_one_zpow]
      rcases hj with rfl | rfl
      · rw [swap_apply_left]
        push_cast
        ring
      · rw [swap_apply_right]
        push_cast
        ring
  · rw [not_or] at hj
    have h : ρ.outer ≤ ‖(j : ℂ) - (m + 1 / 2)‖ := by
      rw [hn]
      refine h₂.trans ?_
      rcases lt_or_ge j m with h | h
      · have : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
        exact (by linarith : (3 / 2 : ℝ) ≤ -((j : ℝ) - (m + 1 / 2))).trans (neg_le_abs _)
      · have : (m : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : m + 2 ≤ j)
        exact (by linarith : (3 / 2 : ℝ) ≤ (j : ℝ) - (m + 1 / 2)).trans (le_abs_self _)
    rw [smoothHalfTwist_apply_of_ge _ _ _ _ h, swap_zpow]
    split_ifs
    · rfl
    · rw [swap_apply_of_ne_of_ne hj.1 hj.2]

/-- The permutation of the pegs by the diffeomorphism of a continued fraction. -/
def pegPerm : List ℤ → Perm (Fin 4)
  | [] => 1
  | [a] => swap 1 2 ^ (-a)
  | a :: b :: l => swap 1 2 ^ (-a) * (swap 0 1 ^ b * pegPerm l)

theorem rationalTwist_peg (ρ : TwistProfile) (h₁ : 1 / 2 ≤ ρ.inner) (h₂ : ρ.outer ≤ 3 / 2) :
    ∀ (a : List ℤ) (j : Fin 4),
      rationalTwist ρ (3 / 2) (1 / 2) a ((j : ℕ) : ℂ) = ((pegPerm a j : ℕ) : ℂ) := by
  have hr (k : ℤ) (j : Fin 4) :
      smoothHalfTwist ρ (3 / 2) k ((j : ℕ) : ℂ) = (((swap (1 : Fin 4) 2 ^ k) j : ℕ) : ℂ) := by
    have h := smoothHalfTwist_peg ρ h₁ h₂ 1 j k
    rw [show ((1 : ℕ) : ℂ) + 1 / 2 = 3 / 2 by norm_num] at h
    rw [h, swap_zpow, swap_zpow]
    split_ifs
    · rfl
    · congr 1
      clear h
      revert j
      decide
  have hl (k : ℤ) (j : Fin 4) :
      smoothHalfTwist ρ (1 / 2) k ((j : ℕ) : ℂ) = (((swap (0 : Fin 4) 1 ^ k) j : ℕ) : ℂ) := by
    have h := smoothHalfTwist_peg ρ h₁ h₂ 0 j k
    rw [Nat.cast_zero, zero_add] at h
    rw [h, swap_zpow, swap_zpow]
    split_ifs
    · rfl
    · congr 1
      clear h
      revert j
      decide
  intro a
  induction a using rationalTwist.induct with
  | case1 => exact fun j => rfl
  | case2 a => exact fun j => hr (-a) j
  | case3 a b l ih =>
    intro j
    show smoothHalfTwist ρ (3 / 2) (-a)
      (smoothHalfTwist ρ (1 / 2) b (rationalTwist ρ (3 / 2) (1 / 2) l _)) = _
    rw [ih, hl, hr]
    rfl

/-- The three ways to join four pegs in pairs, as permutations that exchange the joined pegs: those
of the arcs of a rational tangle of `x / y`, for `x` and `y` modulo `2`. -/
def pairing (x y : ZMod 2) : Perm (Fin 4) :=
  if x = 0 then if y = 0 then 1 else swap 0 1 * swap 2 3
  else if y = 0 then swap 0 3 * swap 1 2 else swap 0 2 * swap 1 3

/-- The diffeomorphism of a continued fraction moves the two trivial arcs to arcs that join the pegs
like those of the rational tangle. -/
theorem pairing_pegPerm : ∀ a : List ℤ,
    pegPerm a * (if Even a.length then pairing 1 0 else pairing 0 1) * (pegPerm a)⁻¹ =
      pairing (Diagram.fraction a).1 (Diagram.fraction a).2 := by
  have hp (i j : Fin 4) (k : ℤ) : swap i j ^ k = if (k : ZMod 2) = 0 then 1 else swap i j := by
    rw [swap_zpow]
    simp only [ZMod.intCast_eq_zero_iff_even]
  intro a
  induction a using pegPerm.induct with
  | case1 => simp [pegPerm, Diagram.fraction]
  | case2 a =>
    have key : ∀ a : ZMod 2, (if -a = 0 then 1 else swap (1 : Fin 4) 2) * pairing 0 1 *
        (if -a = 0 then 1 else swap (1 : Fin 4) 2)⁻¹ = pairing (a * 1 + 0) 1 := by decide
    have h := key a
    show swap (1 : Fin 4) 2 ^ (-a) * pairing 0 1 * (swap (1 : Fin 4) 2 ^ (-a))⁻¹ =
      pairing ((a * 1 + 0 : ℤ) : ZMod 2) ((1 : ℤ) : ZMod 2)
    rw [hp]
    push_cast
    exact h
  | case3 a b l ih =>
    have hl : Even (a :: b :: l).length ↔ Even l.length := by simp [parity_simps]
    have key : ∀ a b x y : ZMod 2, (if -a = 0 then 1 else swap (1 : Fin 4) 2) *
        ((if b = 0 then 1 else swap (0 : Fin 4) 1) * pairing x y *
          (if b = 0 then 1 else swap (0 : Fin 4) 1)⁻¹) *
            (if -a = 0 then 1 else swap (1 : Fin 4) 2)⁻¹ =
              pairing (a * (b * x + y) + x) (b * x + y) := by decide
    have h := key a b (Diagram.fraction l).1 (Diagram.fraction l).2
    rw [← ih] at h
    simp only [hl]
    show swap (1 : Fin 4) 2 ^ (-a) * (swap 0 1 ^ b * pegPerm l) * _ *
      (swap (1 : Fin 4) 2 ^ (-a) * (swap 0 1 ^ b * pegPerm l))⁻¹ =
        pairing ((a * (b * (Diagram.fraction l).1 + (Diagram.fraction l).2) +
          (Diagram.fraction l).1 : ℤ) : ZMod 2)
            ((b * (Diagram.fraction l).1 + (Diagram.fraction l).2 : ℤ) : ZMod 2)
    rw [hp, hp]
    push_cast
    rw [← h]
    group

/-- The half twists about `c'` act before those about `c`: those of the continued fraction `1 + 1 /
1` take the peg `0` over the peg `1` to the peg `2`. -/
theorem rationalTwist_one_one (ρ : TwistProfile) (h₁ : 1 / 2 ≤ ρ.inner) (h₂ : ρ.outer ≤ 3 / 2) :
    rationalTwist ρ (3 / 2) (1 / 2) [1, 1] 0 = 2 := by
  have h := rationalTwist_peg ρ h₁ h₂ [1, 1] 0
  rw [show pegPerm [1, 1] 0 = 2 by decide] at h
  have h' : rationalTwist ρ (3 / 2) (1 / 2) [1, 1] ((0 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) := h
  rwa [Nat.cast_zero, Nat.cast_ofNat] at h'

/-- The twists about `c` are clockwise: where the twist turns by a right angle, the point on the
right of `c` goes to the point below `c`. -/
theorem rationalTwist_one (ρ : TwistProfile) (c c' : ℂ) {t : ℝ} (ht : 0 < t) (h : ρ t = 1 / 2) :
    rationalTwist ρ c c' [1] (c + t) = c - t * Complex.I := by
  show c + Complex.exp (((-1 : ℤ) * Real.pi * ρ ‖c + t - c‖ : ℝ) * Complex.I) * (c + t - c) = _
  have h₁ : ‖c + (t : ℂ) - c‖ = t := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  rw [h₁, h, add_sub_cancel_left,
    show ((((-1 : ℤ) : ℝ) * Real.pi * (1 / 2) : ℝ) : ℂ) = -(Real.pi / 2) by push_cast; ring,
    neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  ring

/-- The twists about `c'` are counterclockwise. -/
theorem rationalTwist_zero_one (ρ : TwistProfile) (c c' : ℂ) {t : ℝ} (ht : 0 < t)
    (h : ρ t = 1 / 2) : rationalTwist ρ c c' [0, 1] (c' + t) = c' + t * Complex.I := by
  refine (smoothHalfTwist_zero ρ c _).trans ?_
  show c' + Complex.exp (((1 : ℤ) * Real.pi * ρ ‖c' + t - c'‖ : ℝ) * Complex.I) * (c' + t - c') = _
  have h₁ : ‖c' + (t : ℂ) - c'‖ = t := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  rw [h₁, h, add_sub_cancel_left,
    show ((((1 : ℤ) : ℝ) * Real.pi * (1 / 2) : ℝ) : ℂ) = Real.pi / 2 by push_cast; ring,
    Complex.exp_pi_div_two_mul_I, mul_comm]

/-- **The plat of the continued fraction of `p / q` is a knot exactly when `p` is odd.**  Otherwise
it has two components. -/
theorem isConnected_rationalTwist (ρ : TwistProfile) (h₁ : 1 / 2 ≤ ρ.inner) (h₂ : ρ.outer ≤ 3 / 2)
    (a : List ℤ) (ha : Odd a.length) :
    IsConnected (platClosure 2 (rationalTwist ρ (3 / 2) (1 / 2) a)) ↔
      Odd (Diagram.fraction a).1 := by
  rw [isConnected_platClosure_two _ (pegPerm a) (rationalTwist_peg ρ h₁ h₂ a)]
  have key : ∀ (σ : Perm (Fin 4)) (x y : ZMod 2), σ * pairing 0 1 * σ⁻¹ = pairing x y →
      (((σ 0).val < 2 ↔ ¬ (σ 1).val < 2) ↔ x = 1) := by decide +kernel
  have h := pairing_pegPerm a
  rw [if_neg (Nat.not_even_iff_odd.2 ha)] at h
  rw [key _ _ _ h, ZMod.intCast_eq_one_iff_odd]

/-! ### The rational tangle -/

/-- The points of the tangle, by the inverse of the product of half twists. -/
theorem mem_rationalTangle {ρ : TwistProfile} {a : List ℤ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ rationalTangle ρ a ↔
      ((rationalTwist ρ 1 Complex.I a).symm ⟨x 0, x 1⟩, x 2) ∈ trivialArcs (Even a.length) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (congrArg (fun w => (w, p.2) ∈ trivialArcs _)
      ((rationalTwist ρ 1 Complex.I a).symm_apply_apply p.1)).mpr hp
  · intro h
    refine ⟨_, h, ?_⟩
    ext j
    fin_cases j <;> simp

/-- The tangle of the empty continued fraction: vertical half circles. -/
theorem rationalTangle_nil (ρ : TwistProfile) : rationalTangle ρ [] =
    {x | x 2 ≤ 0 ∧ x 0 ^ 2 = 1 ∧ x 1 ^ 2 + x 2 ^ 2 = 1} := by
  ext x
  rw [mem_rationalTangle]
  simp [trivialArcs, rationalTwist]

/-- The tangle of the continued fraction `0`: horizontal half circles. -/
theorem rationalTangle_zero (ρ : TwistProfile) : rationalTangle ρ [0] =
    {x | x 2 ≤ 0 ∧ x 1 ^ 2 = 1 ∧ x 0 ^ 2 + x 2 ^ 2 = 1} := by
  ext x
  have h (z : ℂ) : (rationalTwist ρ 1 Complex.I [0]).symm z = z :=
    (congrArg _ (smoothHalfTwist_zero ρ 1 z)).symm.trans (Diffeomorph.symm_apply_apply _ z)
  rw [mem_rationalTangle, h]
  simp [trivialArcs]

/-- Half twists about the midpoint of a side of the square map the trivial arcs over this side and
the opposite one to themselves. -/
theorem twist_mem_trivialArcs (ρ : TwistProfile) (h₁ : 1 ≤ ρ.inner) (h₂ : ρ.outer ≤ 2) (v : Bool)
    (k : ℤ) {p : ℂ × ℝ} (hp : p ∈ trivialArcs v) :
    (smoothHalfTwist ρ (if v then 1 else Complex.I) k p.1, p.2) ∈ trivialArcs v := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  have hk : (-1 : ℂ) ^ k = 1 ∨ (-1 : ℂ) ^ k = -1 :=
    (Int.even_or_odd k).imp Even.neg_one_zpow Odd.neg_one_zpow
  have near (c : ℂ) (hc : ‖(⟨x, y⟩ : ℂ) - c‖ ^ 2 ≤ 1) :
      smoothHalfTwist ρ c k ⟨x, y⟩ = c + (-1) ^ k * (⟨x, y⟩ - c) :=
    smoothHalfTwist_apply_of_le _ _ _ _ (((sq_le_one_iff₀ (norm_nonneg _)).1 hc).trans h₁)
  have far (c : ℂ) (hc : 2 ^ 2 ≤ ‖(⟨x, y⟩ : ℂ) - c‖ ^ 2) :
      smoothHalfTwist ρ c k ⟨x, y⟩ = ⟨x, y⟩ :=
    smoothHalfTwist_apply_of_ge _ _ _ _ (h₂.trans ((sq_le_sq₀ two_pos.le (norm_nonneg _)).1 hc))
  simp only [Complex.sq_norm, Complex.normSq_apply] at near far
  cases v
  · obtain ⟨hh, hy, hx⟩ : h ≤ 0 ∧ y ^ 2 = 1 ∧ x ^ 2 + h ^ 2 = 1 := by simpa [trivialArcs] using hp
    rcases sq_eq_one_iff.1 hy with rfl | rfl
    · rw [if_neg (by decide), near Complex.I (by simp; nlinarith [sq_nonneg h])]
      rcases hk with hk | hk <;> simp [hk, trivialArcs, hh, hx]
    · rw [if_neg (by decide), far Complex.I (by simp; nlinarith [sq_nonneg x])]
      exact hp
  · obtain ⟨hh, hx, hy⟩ : h ≤ 0 ∧ x ^ 2 = 1 ∧ y ^ 2 + h ^ 2 = 1 := by simpa [trivialArcs] using hp
    rcases sq_eq_one_iff.1 hx with rfl | rfl
    · rw [if_pos rfl, near 1 (by simp; nlinarith [sq_nonneg h])]
      rcases hk with hk | hk <;> simp [hk, trivialArcs, hh, hy]
    · rw [if_pos rfl, far 1 (by simp; nlinarith [sq_nonneg y])]
      exact hp

/-- The products of half twists for the continued fractions `a₁ + 1/(⋯ + 1/(a + 1/0))`. -/
theorem rationalTwist_append (ρ : TwistProfile) (c c' : ℂ) (a : ℤ) (z : ℂ) : ∀ l : List ℤ,
    rationalTwist ρ c c' (l ++ [a, 0]) z = rationalTwist ρ c c' l
      (if Even l.length then smoothHalfTwist ρ c (-a) z else smoothHalfTwist ρ c' a z)
  | [] => congrArg (smoothHalfTwist ρ c (-a)) (smoothHalfTwist_zero ρ c' z)
  | [b] => congrArg (fun w => smoothHalfTwist ρ c (-b) (smoothHalfTwist ρ c' a w))
      (smoothHalfTwist_zero ρ c z)
  | b :: d :: l => by
    have h := rationalTwist_append ρ c c' a z l
    have h2 : Even (b :: d :: l).length ↔ Even l.length := by
      simp [parity_simps]
    simp only [h2]
    exact congrArg (fun w => smoothHalfTwist ρ c (-b) (smoothHalfTwist ρ c' d w)) h

/-- An innermost band of crossings that does not entangle the trivial arcs can be left out, as
`a + 1/0 = 1/0` for the values of continued fractions. -/
theorem rationalTangle_append (ρ : TwistProfile) (h₁ : 1 ≤ ρ.inner) (h₂ : ρ.outer ≤ 2)
    (l : List ℤ) (a : ℤ) : rationalTangle ρ (l ++ [a, 0]) = rationalTangle ρ l := by
  have hl : Even (l ++ [a, 0]).length ↔ Even l.length := by simp [parity_simps]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ z, rationalTwist ρ 1 Complex.I (l ++ [a, 0]) z =
      rationalTwist ρ 1 Complex.I l
        (smoothHalfTwist ρ (if decide (Even l.length) then 1 else Complex.I) k z) := by
    refine ⟨if Even l.length then -a else a, fun z => ?_⟩
    rw [rationalTwist_append]
    simp only [decide_eq_true_eq]
    split_ifs <;> rfl
  have hm {p : ℂ × ℝ} := twist_mem_trivialArcs ρ h₁ h₂ (decide (Even l.length)) (p := p)
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp only [hl] at hp
    exact ⟨_, hm k hp, by rw [hk]⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, by simpa only [hl] using hm (-k) hp, ?_⟩
    have h₃ : ∀ c z, smoothHalfTwist ρ c k (smoothHalfTwist ρ c (-k) z) = z := fun c z => by
      have := ρ.rotate_rotate c (k * Real.pi) ((-k : ℤ) * Real.pi) z
      rwa [Int.cast_neg, neg_mul, add_neg_cancel, ρ.rotate_zero, ← neg_mul, ← Int.cast_neg] at this
    rw [hk, h₃]

/-- The corners NW, NE, SE and SW of the square. -/
def corner : Fin 4 → ℂ := ![⟨-1, 1⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨-1, -1⟩]

/-- The half twists about `1` exchange NE and SE, those about `i` exchange NW and NE. -/
theorem smoothHalfTwist_corner (ρ : TwistProfile) (h₁ : 1 ≤ ρ.inner) (h₂ : ρ.outer ≤ √5) (k : ℤ)
    (j : Fin 4) : smoothHalfTwist ρ 1 k (corner j) = corner ((swap 1 2 ^ k) j) ∧
      smoothHalfTwist ρ Complex.I k (corner j) = corner ((swap 0 1 ^ k) j) := by
  have near (c z : ℂ) (hc : Complex.normSq (z - c) = 1) :
      smoothHalfTwist ρ c k z = if Even k then z else 2 * c - z := by
    rw [smoothHalfTwist_apply_of_le _ _ _ _ ?_]
    · split_ifs with hk
      · rw [hk.neg_one_zpow]
        ring
      · rw [(Int.not_even_iff_odd.1 hk).neg_one_zpow]
        ring
    · rwa [Complex.norm_def, hc, Real.sqrt_one]
  have far (c z : ℂ) (hc : Complex.normSq (z - c) = 5) : smoothHalfTwist ρ c k z = z :=
    smoothHalfTwist_apply_of_ge _ _ _ _ (by rwa [Complex.norm_def, hc])
  have e₁ : (2 * 1 - ⟨1, 1⟩ : ℂ) = ⟨1, -1⟩ := by norm_num [Complex.ext_iff]
  have e₂ : (2 * 1 - ⟨1, -1⟩ : ℂ) = ⟨1, 1⟩ := by norm_num [Complex.ext_iff]
  have e₃ : (2 * Complex.I - ⟨-1, 1⟩ : ℂ) = ⟨1, 1⟩ := by norm_num [Complex.ext_iff]
  have e₄ : (2 * Complex.I - ⟨1, 1⟩ : ℂ) = ⟨-1, 1⟩ := by norm_num [Complex.ext_iff]
  rw [swap_zpow, swap_zpow]
  constructor <;> fin_cases j <;>
    first
    | rw [far _ _ (by norm_num [corner, Complex.normSq_apply])]
      split_ifs <;> rfl
    | rw [near _ _ (by norm_num [corner, Complex.normSq_apply])]
      split_ifs
      · rfl
      · first | exact e₁ | exact e₂ | exact e₃ | exact e₄

/-- The product of half twists permutes the corners of the square like the pegs in a row. -/
theorem rationalTwist_corner (ρ : TwistProfile) (h₁ : 1 ≤ ρ.inner) (h₂ : ρ.outer ≤ √5)
    (a : List ℤ) (j : Fin 4) : rationalTwist ρ 1 Complex.I a (corner j) = corner (pegPerm a j) := by
  have h (k : ℤ) (j : Fin 4) := smoothHalfTwist_corner ρ h₁ h₂ k j
  induction a using rationalTwist.induct generalizing j with
  | case1 => rfl
  | case2 a => exact (h (-a) j).1
  | case3 a b l ih =>
    show smoothHalfTwist ρ 1 (-a) (smoothHalfTwist ρ Complex.I b (rationalTwist _ _ _ l _)) = _
    rw [ih, (h _ _).2, (h _ _).1]
    rfl

/-- The corners of the square in space. -/
def tangleEnd (j : Fin 4) : EuclideanSpace ℝ (Fin 3) := !₂[(corner j).re, (corner j).im, 0]

/-- The tangle ends in the corners of the square. -/
theorem mem_rationalTangle_of_eq_zero (ρ : TwistProfile) (h₁ : 1 ≤ ρ.inner) (h₂ : ρ.outer ≤ √5)
    (a : List ℤ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0) :
    x ∈ rationalTangle ρ a ↔ ∃ j, tangleEnd j = x := by
  have hc (v : Bool) (w : ℂ) : (w, (0 : ℝ)) ∈ trivialArcs v ↔ ∃ j, corner j = w := by
    obtain ⟨x, y⟩ := w
    trans x ^ 2 = 1 ∧ y ^ 2 = 1
    · cases v <;> simp [trivialArcs, and_comm]
    · constructor
      · rintro ⟨hx, hy⟩
        rcases sq_eq_one_iff.1 hx with rfl | rfl <;> rcases sq_eq_one_iff.1 hy with rfl | rfl
        exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩]
      · rintro ⟨j, h⟩
        obtain rfl : _ = x := congrArg Complex.re h
        obtain rfl : _ = y := congrArg Complex.im h
        fin_cases j <;> norm_num [corner]
  constructor
  · rintro ⟨⟨w, h⟩, hp, rfl⟩
    obtain rfl : h = 0 := hx
    obtain ⟨j, rfl⟩ := (hc _ _).1 hp
    exact ⟨pegPerm a j, by rw [tangleEnd, rationalTwist_corner ρ h₁ h₂]⟩
  · rintro ⟨j, rfl⟩
    refine ⟨(corner ((pegPerm a).symm j), 0), (hc _ _).2 ⟨_, rfl⟩, ?_⟩
    simp only [rationalTwist_corner ρ h₁ h₂, Equiv.apply_symm_apply]
    rfl

/-- The arcs of the tangle join the corners like the diagram of the rational tangle. -/
theorem joinedIn_rationalTangle (ρ : TwistProfile) (h₁ : 1 ≤ ρ.inner) (h₂ : ρ.outer ≤ √5)
    (a : List ℤ) (j : Fin 4) : JoinedIn (rationalTangle ρ a) (tangleEnd j)
      (tangleEnd (pairing (Diagram.fraction a).1 (Diagram.fraction a).2 j)) := by
  have hs {t : ℝ} (ht : t ∈ unitInterval) : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (mul_le_of_le_one_right Real.pi_pos.le ht.2)
  have h₀ (v : Bool) (i : Fin 4) : JoinedIn (trivialArcs v) (corner i, 0)
      (corner ((if v then pairing 1 0 else pairing 0 1) i), 0) := by
    have hi : (corner i).re ^ 2 = 1 ∧ (corner i).im ^ 2 = 1 := by
      fin_cases i <;> norm_num [corner]
    have hc : Continuous fun t : ℝ => Real.cos (Real.pi * t) := by fun_prop
    have hc' : Continuous fun t : ℝ => -Real.sin (Real.pi * t) := by fun_prop
    cases v
    · refine JoinedIn.ofLine (f := fun t => (⟨(corner i).re * Real.cos (Real.pi * t),
        (corner i).im⟩, -Real.sin (Real.pi * t))) ?_ (by simp) ?_ ?_
      · exact ((Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_const.mul hc).prodMk continuous_const)).prodMk hc').continuousOn
      · fin_cases i <;> simp [corner, pairing] <;> rfl
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨neg_nonpos.2 (hs ht), hi.2, ?_⟩
        linear_combination
          Real.cos (Real.pi * t) ^ 2 * hi.1 + Real.sin_sq_add_cos_sq (Real.pi * t)
    · refine JoinedIn.ofLine (f := fun t => (⟨(corner i).re,
        (corner i).im * Real.cos (Real.pi * t)⟩, -Real.sin (Real.pi * t))) ?_ (by simp) ?_ ?_
      · exact ((Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_const.prodMk (continuous_const.mul hc))).prodMk hc').continuousOn
      · fin_cases i <;> simp [corner, pairing] <;> rfl
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨neg_nonpos.2 (hs ht), hi.1, ?_⟩
        linear_combination
          Real.cos (Real.pi * t) ^ 2 * hi.2 + Real.sin_sq_add_cos_sq (Real.pi * t)
  obtain ⟨i, rfl⟩ := (pegPerm a).surjective j
  have h := (h₀ (Even a.length) i).map (continuous_point
    ((rationalTwist ρ 1 Complex.I a).continuous.comp continuous_fst) continuous_snd)
  simp only [Function.comp_apply, rationalTwist_corner ρ h₁ h₂] at h
  rw [← pairing_pegPerm]
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
  simp only [decide_eq_true_eq] at h
  refine h.mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp, rfl⟩

end DiffeomorphismPlatSanity

end Published3
