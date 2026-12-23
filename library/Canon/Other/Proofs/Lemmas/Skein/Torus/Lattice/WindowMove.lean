import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.CycleCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Moves inside one square

Two simple closed curves of the punctured torus that agree outside a window of time, and inside it
run forwards along one axis within a box of side two lattice steps around a square without the
puncture, have isotopic flat lifts: the window is lifted above the rest while it moves linearly.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus.Lattice

open Mosaic (latticePoint scale)

/-- A bump of period one, positive exactly on the translates of the window `(a, b)`. -/
def windowBump (a b t : ℝ) : ℝ :=
  Real.smoothTransition (cos (2 * π * (t - (a + b) / 2)) - cos (π * (b - a)))

/-- The bump is smooth. -/
lemma contDiff_windowBump (a b : ℝ) : ContDiff ℝ ∞ (windowBump a b) :=
  Real.smoothTransition.contDiff.comp
    ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
      contDiff_const)

/-- The bump has period one. -/
lemma windowBump_add_int (a b t : ℝ) (k : ℤ) : windowBump a b (t + k) = windowBump a b t := by
  rw [windowBump, windowBump, show 2 * π * (t + k - (a + b) / 2) =
    2 * π * (t - (a + b) / 2) + k * (2 * π) by ring, cos_add_int_mul_two_pi]

/-- The bump is positive inside the window. -/
lemma windowBump_pos {a b t : ℝ} (hb : b < a + 1) (ht : t ∈ Ioo a b) : 0 < windowBump a b t := by
  refine Real.smoothTransition.pos_of_pos (sub_pos.2 ?_)
  rw [← cos_abs (2 * π * (t - (a + b) / 2)), abs_mul, abs_of_pos two_pi_pos]
  have h : |t - (a + b) / 2| < (b - a) / 2 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]) ?_
  nlinarith [pi_pos]

/-- The bump vanishes between the windows. -/
lemma windowBump_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc b (a + 1)) :
    windowBump a b t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
  set y := t - (a + b) / 2
  have h1 : (b - a) / 2 ≤ y := by simp only [y]; linarith [ht.1]
  have h2 : y ≤ 1 - (b - a) / 2 := by simp only [y]; linarith [ht.2]
  rcases le_total y (1 / 2) with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
  · rw [← cos_two_pi_sub (2 * π * y)]
    exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])

/-- A time has a translate inside the window or one between the windows. -/
lemma exists_translate {a b : ℝ} (t : ℝ) :
    (∃ k : ℤ, t + k ∈ Ioo a b) ∨ ∃ k : ℤ, t + k ∈ Icc b (a + 1) ∨ t + k = a := by
  obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico one_pos a t
  have he : toIcoMod one_pos a t = t + ((-toIcoDiv one_pos a t : ℤ) : ℝ) := by
    simp only [toIcoMod, zsmul_eq_mul, mul_one]; push_cast; ring
  rw [he] at h1 h2
  rcases h1.eq_or_lt with h | h
  · exact .inr ⟨_, .inr h.symm⟩
  · rcases lt_or_ge (t + ((-toIcoDiv one_pos a t : ℤ) : ℝ)) b with hb | hb
    · exact .inl ⟨_, h, hb⟩
    · exact .inr ⟨_, .inl ⟨hb, h2.le⟩⟩

/-- The linear form of a lattice vector on the plane. -/
def planeDot (e : ℤ × ℤ) : ℝ × ℝ →L[ℝ] ℝ :=
  (e.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (e.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- A lift, in lattice coordinates, of a closed curve: smooth, repeating after time one up to a
period, and immersed. -/
structure IsLift (n : ℕ) (v : ℤ × ℤ) (X : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ X
  cong : Cong (sidePeriods n) v 0
  shift : ∀ t, X (t + 1) = X t + latticePoint v
  immersion : ∀ t, deriv X t ≠ 0

namespace IsLift

variable {n : ℕ} {v : ℤ × ℤ} {X : ℝ → ℝ × ℝ}

/-- A lift repeats after every whole time. -/
lemma add_int (h : IsLift n v X) (t : ℝ) (k : ℤ) : X (t + k) = X t + (k : ℝ) • latticePoint v := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h.shift, ih]
    module
  | pred k ih =>
    push_cast at ih ⊢
    have := h.shift (t + (-(k : ℝ) - 1))
    rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, ih] at this
    rw [← add_right_cancel_iff (a := latticePoint v), ← this]
    module

/-- The velocity of a lift repeats after whole times. -/
lemma deriv_add_int (h : IsLift n v X) (t : ℝ) (k : ℤ) : deriv X (t + k) = deriv X t := by
  rw [← deriv_comp_add_const, funext fun y => h.add_int y k, deriv_add_const]

end IsLift

variable {n : ℕ} {v : ℤ × ℤ} {X₀ X₁ : ℝ → ℝ × ℝ}

/-- A point less than a step from the centre of a square without the puncture, in both
coordinates, is not the puncture. -/
lemma angleMap_scale_mem_punctured (hn : Odd n) {c : ℤ × ℤ} (hc₁ : Odd c.1) (hc₂ : Odd c.2)
    (hfree : ¬Cong (sidePeriods n + sidePeriods n) (punctureCell n) c) {x : ℝ × ℝ}
    (h₁ : |2 * x.1 - c.1| < 2) (h₂ : |2 * x.2 - c.2| < 2) :
    angleMap 1 (scale n • x) ∈ punctured := fun he => by
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn
  have hp : puncture = angleMap 1 (scale n • ((n / 2, n / 2) : ℝ × ℝ)) := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have : scale n * ((n : ℝ) / 2) = π := by simp only [scale]; field_simp
    simp [puncture, angleMap, this]
  rw [hp] at he
  obtain ⟨w, ⟨⟨p, hp1⟩, q, hq1⟩, e⟩ := (angleMap_scale_eq_iff hn0).1 he
  simp only [sidePeriods, Prod.fst_zero, Prod.snd_zero, sub_zero] at hp1 hq1
  have key : ∀ (d a : ℤ), Odd d → |((n : ℤ) : ℝ) + 2 * a - d| < 2 → (n : ℤ) + 2 * a = d :=
    fun d a hd h => by
    have h' : |(n : ℤ) + 2 * a - d| < 2 := by exact_mod_cast h
    obtain ⟨i, hi⟩ : Odd (n : ℤ) := by exact_mod_cast hn
    obtain ⟨j, rfl⟩ := hd
    obtain ⟨h1, h2⟩ := abs_lt.1 h'
    omega
  rw [e] at h₁ h₂
  simp only [latticePoint, Prod.fst_add, Prod.snd_add] at h₁ h₂
  have e1 := key c.1 w.1 hc₁ (by push_cast; convert h₁ using 2; ring)
  have e2 := key c.2 w.2 hc₂ (by push_cast; convert h₂ using 2; ring)
  refine hfree ⟨⟨-p, ?_⟩, ⟨-q, ?_⟩⟩
  · simp only [punctureCell, sidePeriods, Prod.fst_add]; rw [← e1, hp1]; ring
  · simp only [punctureCell, sidePeriods, Prod.snd_add]; rw [← e2, hq1]; ring

/-- The framed points of the flat lift of a curve of the punctured torus in angle coordinates. -/
lemma image_flatLift_support (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
    {V : ℝ → ℝ × ℝ} (hγ : ∀ t, (γ t : Torus) = angleMap 1 (V t)) :
    tangentMap torusModel torusModel puncturedInclusion '' γ.flatLift.support =
      ⋃ _ : Fin 1, range fun t => framedPoint 1 (V t) (1 / 2) := by
  show _ '' (⋃ _ : Fin 1, range γ.flatBand) = _
  rw [image_iUnion]
  refine iUnion_congr fun _ => ?_
  rw [← range_comp]
  refine congrArg range (funext fun t => ?_)
  have hmem : angleMap 1 (V t) ∈ punctured := hγ t ▸ (γ t).2
  have e1 : γ t = toPunctured (V t) := Subtype.ext ((hγ t).trans (coe_toPunctured hmem).symm)
  have e2 : middleHeight = toHeight (1 / 2) :=
    Subtype.ext (coe_toHeight (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)).symm
  have hb : γ.flatBand t = puncturedPoint 1 (V t) (1 / 2) :=
    congrArg₂ (fun (x : punctured) (z : openUnitInterval) =>
      (equivTangentBundleProd ((𝓡 1).prod (𝓡 1)) punctured 𝓘(ℝ) openUnitInterval).symm
        (⟨x, 0⟩, ⟨z, (1 : ℝ)⟩)) e1 e2
  rw [Function.comp_apply, hb, tangentMap_puncturedPoint _ _ hmem]

/-- A move inside a square without the puncture keeps the flat lift up to isotopy. -/
theorem flatLift_isIsotopic_of_window (hn : Odd n) (hn3 : 3 ≤ n)
    (γ₀ γ₁ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (hX₀ : IsLift n v X₀)
    (hX₁ : IsLift n v X₁) (hγ₀ : ∀ t, (γ₀ t : Torus) = angleMap 1 (scale n • X₀ t))
    (hγ₁ : ∀ t, (γ₁ t : Torus) = angleMap 1 (scale n • X₁ t)) {a b : ℝ} (hab : a < b)
    (hb : b < a + 1) (hout : EqOn X₀ X₁ (Icc b (a + 1))) {e : ℤ × ℤ}
    (hd₀ : ∀ t ∈ Ioo a b, 0 ≤ planeDot e (deriv X₀ t))
    (hd₁ : ∀ t ∈ Ioo a b, 0 < planeDot e (deriv X₁ t)) {c : ℤ × ℤ} (hc₁ : Odd c.1) (hc₂ : Odd c.2)
    (hfree : ¬Cong (sidePeriods n + sidePeriods n) (punctureCell n) c)
    (hbox₀ : ∀ t ∈ Ioo a b, |2 * (X₀ t).1 - c.1| < 2 ∧ |2 * (X₀ t).2 - c.2| < 2)
    (hbox₁ : ∀ t ∈ Ioo a b, |2 * (X₁ t).1 - c.1| < 2 ∧ |2 * (X₁ t).2 - c.2| < 2) :
    γ₀.flatLift.IsIsotopic γ₁.flatLift := by
  have hn0 : n ≠ 0 := by omega
  have hD₀ := hX₀.smooth.differentiable (by simp)
  have hD₁ := hX₁.smooth.differentiable (by simp)
  let X : ℝ → ℝ → ℝ × ℝ := fun u t => (1 - u) • X₀ t + u • X₁ t
  have hXd : ∀ u t, deriv (X u) t = (1 - u) • deriv X₀ t + u • deriv X₁ t := fun u t =>
    (((hD₀ t).hasDerivAt.const_smul (1 - u)).add ((hD₁ t).hasDerivAt.const_smul u)).deriv
  have hshift : ∀ u t (k : ℤ), X u (t + k) = X u t + (k : ℝ) • latticePoint v := fun u t k => by
    simp only [X, hX₀.add_int, hX₁.add_int]; module
  -- outside the windows nothing moves
  have hrest : ∀ t : ℝ, (¬∃ k : ℤ, t + k ∈ Ioo a b) →
      X₁ t = X₀ t ∧ deriv X₁ t = deriv X₀ t ∧ windowBump a b t = 0 := by
    intro t ht
    obtain ⟨k, hk⟩ : ∃ k : ℤ, t + k ∈ Icc b (a + 1) := by
      rcases exists_translate (a := a) (b := b) t with h | ⟨k, h | h⟩
      · exact absurd h ht
      · exact ⟨k, h⟩
      · refine ⟨k + 1, ?_⟩
        push_cast
        rw [← add_assoc, h]
        exact ⟨hb.le, le_rfl⟩
    have e0 : X₁ (t + k) = X₀ (t + k) := (hout hk).symm
    rw [hX₀.add_int, hX₁.add_int, add_left_inj] at e0
    refine ⟨e0, ?_, by rw [← windowBump_add_int a b t k, windowBump_eq_zero hab hk]⟩
    rw [← hX₀.deriv_add_int t k, ← hX₁.deriv_add_int t k]
    have h1 : HasDerivWithinAt X₁ (deriv X₀ (t + k)) (Icc b (a + 1)) (t + k) :=
      (hD₀ _).hasDerivAt.hasDerivWithinAt.congr (fun y hy => (hout hy).symm) (hout hk).symm
    exact (uniqueDiffOn_Icc hb _ hk).eq_deriv _ (hD₁ _).hasDerivAt.hasDerivWithinAt h1
  have hXrest : ∀ u t : ℝ, (¬∃ k : ℤ, t + k ∈ Ioo a b) →
      X u t = X₀ t ∧ deriv (X u) t = deriv X₀ t := fun u t ht => by
    obtain ⟨e0, e1, -⟩ := hrest t ht
    refine ⟨?_, ?_⟩
    · simp only [X, e0]; module
    · rw [hXd, e1]; module
  -- the height
  let Y : ℝ → ℝ → ℝ := fun u t => 1 / 2 + u * (1 - u) * windowBump a b t
  have hYmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Y u t ∈ Ioo (0 : ℝ) 1 := fun u hu t => by
    have h1 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have h2 : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (by linarith [hu.2])
    have h3 := Real.smoothTransition.nonneg
      (cos (2 * π * (t - (a + b) / 2)) - cos (π * (b - a)))
    have h4 := Real.smoothTransition.le_one
      (cos (2 * π * (t - (a + b) / 2)) - cos (π * (b - a)))
    simp only [Y, windowBump]
    constructor <;> nlinarith
  have hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo a b,
      |2 * (X u t).1 - c.1| < 2 ∧ |2 * (X u t).2 - c.2| < 2 := fun u hu t ht => by
    obtain ⟨p1, p2⟩ := hbox₀ t ht
    obtain ⟨q1, q2⟩ := hbox₁ t ht
    rw [abs_lt] at p1 p2 q1 q2
    have hu' : 0 ≤ 1 - u := by linarith [hu.2]
    simp only [X, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_lt]
    rcases hu.1.eq_or_lt with h0 | h0
    · subst h0; simp [p1, p2]
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        nlinarith [mul_pos h0 (sub_pos.2 q1.1), mul_pos h0 (sub_pos.2 q1.2),
          mul_pos h0 (sub_pos.2 q2.1), mul_pos h0 (sub_pos.2 q2.2),
          mul_nonneg hu' (sub_pos.2 p1.1).le, mul_nonneg hu' (sub_pos.2 p1.2).le,
          mul_nonneg hu' (sub_pos.2 p2.1).le, mul_nonneg hu' (sub_pos.2 p2.2).le]
  have hforward : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioo a b, 0 < planeDot e (deriv (X u) t) :=
    fun u hu t ht => by
    rw [hXd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) (hd₀ t ht))
      (mul_pos hu.1 (hd₁ t ht))
  have hinj₀ : ∀ s t, angleMap 1 (scale n • X₀ s) = angleMap 1 (scale n • X₀ t) →
      ∃ k : ℤ, t = s + k := fun s t h =>
    γ₀.injective_mod s t (Subtype.ext (by rw [hγ₀, hγ₀]; exact h))
  have hinj₁ : ∀ s t, angleMap 1 (scale n • X₁ s) = angleMap 1 (scale n • X₁ t) →
      ∃ k : ℤ, t = s + k := fun s t h =>
    γ₁.injective_mod s t (Subtype.ext (by rw [hγ₁, hγ₁]; exact h))
  have hscale : scale n ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (Nat.cast_ne_zero.2 hn0)
  have hsmooth : ∀ u, ContDiff ℝ ∞ (X u) := fun u =>
    (hX₀.smooth.const_smul (1 - u)).add (hX₁.smooth.const_smul u)
  have hlink : ∀ u ∈ Icc (0 : ℝ) 1,
      IsAngleLink (fun _ : Fin 1 => fun t => scale n • X u t) fun _ => Y u := by
    intro u hu
    refine ⟨fun _ => (hsmooth u).const_smul _,
      fun _ => contDiff_const.add (contDiff_const.mul (contDiff_windowBump a b)),
      fun _ t => hYmem u hu t, fun _ t => ?_, fun _ t => ?_, fun i j s t hst hz => ?_,
      fun _ t => ?_⟩
    · refine (angleMap_scale_eq_iff hn0).2 ⟨v, hX₀.cong, ?_⟩
      have := hshift u t 1
      simpa using this
    · show Y u (t + 1) = Y u t
      have := windowBump_add_int a b t 1
      simp only [Int.cast_one] at this
      simp only [Y, this]
    · refine ⟨Subsingleton.elim i j, ?_⟩
      rcases hu.1.eq_or_lt with h0 | h0
      · subst h0; exact hinj₀ s t (by simpa [X] using hst)
      rcases hu.2.eq_or_lt with h1 | h1
      · subst h1; exact hinj₁ s t (by simpa [X] using hst)
      have hbump : windowBump a b s = windowBump a b t :=
        mul_left_cancel₀ (mul_pos h0 (sub_pos.2 h1)).ne' (add_left_cancel (a := (1 / 2 : ℝ)) hz)
      by_cases hs : ∃ k : ℤ, s + k ∈ Ioo a b
      · obtain ⟨k, hk⟩ := hs
        obtain ⟨l, hl⟩ : ∃ l : ℤ, t + l ∈ Ioo a b := by
          by_contra hne
          rw [(hrest t hne).2.2, ← windowBump_add_int a b s k] at hbump
          exact (windowBump_pos hb hk).ne' hbump
        obtain ⟨w, hw, he⟩ := (angleMap_scale_eq_iff hn0).1 hst
        obtain ⟨p1, p2⟩ := hbox u hu _ hk
        obtain ⟨q1, q2⟩ := hbox u hu _ hl
        rw [hshift, he] at p1 p2
        rw [hshift] at q1 q2
        obtain ⟨⟨w1, hw1⟩, w2, hw2⟩ := hw
        obtain ⟨⟨v1, hv1⟩, v2, hv2⟩ := hX₀.cong
        simp only [sidePeriods, Prod.fst_zero, Prod.snd_zero, sub_zero] at hw1 hw2 hv1 hv2
        simp only [latticePoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, hw1, hw2, hv1, hv2, abs_lt] at p1 p2 q1 q2
        push_cast at p1 p2 q1 q2
        have zero : ∀ z : ℤ, |(n : ℝ) * z| < 2 → z = 0 := fun z hz' => by
          rw [abs_mul, Nat.abs_cast] at hz'
          have : |(z : ℝ)| < 1 := by
            have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
            nlinarith [abs_nonneg (z : ℝ)]
          exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
        have z1 := zero (w1 + k * v1 - l * v1) (by rw [abs_lt]; push_cast; constructor <;> linarith)
        have z2 := zero (w2 + k * v2 - l * v2) (by rw [abs_lt]; push_cast; constructor <;> linarith)
        have heq : X u (s + k) = X u (t + l) := by
          rw [hshift, hshift, he]
          have c1 : (w1 : ℝ) + k * v1 - l * v1 = 0 := by exact_mod_cast z1
          have c2 : (w2 : ℝ) + k * v2 - l * v2 = 0 := by exact_mod_cast z2
          simp only [Prod.ext_iff, latticePoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul, hw1, hw2, hv1, hv2]
          push_cast
          exact ⟨by linear_combination (n : ℝ) * c1, by linear_combination (n : ℝ) * c2⟩
        have hmono : StrictMonoOn (fun y => planeDot e (X u y)) (Icc a b) :=
          strictMonoOn_of_deriv_pos (convex_Icc a b)
            (((planeDot e).continuous.comp (hsmooth u).continuous).continuousOn) fun y hy => by
              rw [interior_Icc] at hy
              rw [show (fun y => planeDot e (X u y)) = planeDot e ∘ X u from rfl,
                (((planeDot e).hasFDerivAt).comp_hasDerivAt y
                  ((hsmooth u).differentiable (by simp) y).hasDerivAt).deriv]
              exact hforward u ⟨h0, hu.2⟩ y hy
        refine ⟨k - l, ?_⟩
        push_cast
        linarith [hmono.injOn (Ioo_subset_Icc_self hk) (Ioo_subset_Icc_self hl)
          (congrArg (planeDot e) heq)]
      · have ht : ¬∃ k : ℤ, t + k ∈ Ioo a b := fun ⟨k, hk⟩ => by
          rw [(hrest s hs).2.2, ← windowBump_add_int a b t k] at hbump
          exact (windowBump_pos hb hk).ne hbump
        rw [(hXrest u s hs).1, (hXrest u t ht).1] at hst
        exact hinj₀ s t hst
    · show deriv (fun y => scale n • X u y) t ≠ 0
      rw [show (fun y => scale n • X u y) = scale n • X u from rfl,
        (((hsmooth u).differentiable (by simp) t).hasDerivAt.const_smul (scale n)).deriv]
      refine smul_ne_zero hscale ?_
      by_cases ht : ∃ k : ℤ, t + k ∈ Ioo a b
      · obtain ⟨k, hk⟩ := ht
        rw [hXd, ← hX₀.deriv_add_int t k, ← hX₁.deriv_add_int t k, ← hXd]
        rcases hu.1.eq_or_lt with h0 | h0
        · subst h0; rw [hXd]; simpa using hX₀.immersion _
        · intro he
          have := hforward u ⟨h0, hu.2⟩ _ hk
          rw [he, map_zero] at this
          exact lt_irrefl _ this
      · rw [(hXrest u t ht).2]; exact hX₀.immersion t
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin 1) (t : ℝ),
      angleMap 1 (scale n • X u t) ∈ punctured := fun u hu _ t => by
    by_cases ht : ∃ k : ℤ, t + k ∈ Ioo a b
    · obtain ⟨k, hk⟩ := ht
      obtain ⟨p1, p2⟩ := hbox u hu _ hk
      have he : angleMap 1 (scale n • X u (t + k)) = angleMap 1 (scale n • X u t) :=
        (angleMap_scale_eq_iff hn0).2 ⟨k • v,
          ⟨by simpa using (show (sidePeriods n).1 ∣ v.1 by simpa using hX₀.cong.1).mul_left k,
            by simpa using (show (sidePeriods n).2 ∣ v.2 by simpa using hX₀.cong.2).mul_left k⟩,
          by rw [hshift]; simp [latticePoint]⟩
      rw [← he]
      exact angleMap_scale_mem_punctured hn hc₁ hc₂ hfree p1 p2
    · rw [(hXrest u t ht).1, ← hγ₀]; exact (γ₀ t).2
  refine Torus.isIsotopic_of_family (n := 1) (fun _ => 1) (fun _ p => scale n • X p.1 p.2)
    (fun _ p => Y p.1 p.2) contDiff_const (fun _ => ?_) (fun _ => ?_) (fun _ _ => one_ne_zero)
    hlink hmem ?_ ?_
  · exact (((contDiff_const.sub contDiff_fst).smul (hX₀.smooth.comp contDiff_snd)).add
      (contDiff_fst.smul (hX₁.smooth.comp contDiff_snd))).const_smul _
  · exact contDiff_const.add ((contDiff_fst.mul (contDiff_const.sub contDiff_fst)).mul
      ((contDiff_windowBump a b).comp contDiff_snd))
  · rw [image_flatLift_support γ₀ hγ₀, support_angleLink]
    simp [X, Y]
  · rw [image_flatLift_support γ₁ hγ₁, support_angleLink]
    simp [X, Y]

end Canon.Skein.Torus.Lattice
