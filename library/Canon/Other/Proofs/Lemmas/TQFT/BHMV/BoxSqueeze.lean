import Canon.Other.Proofs.Lemmas.Analysis.AxisSqueeze
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlaneMove
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Links of the handlebody squeezed into a low box round the holes

A link of the standard handlebody of positive genus is isotopic to one whose points lie near the
row of the holes: the plane is pressed onto a strip round the first axis, and beyond the outer
rims of the first and last hole onto short intervals, by convex combinations with the identity,
which keep inside the disc and off the holes.

## Main results

* `Canon.BHMVPlanar.exists_boxSqueezed`
-/

noncomputable section

open Set Function Real Bundle
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.LineKink (Space)

/-- The line pressed into the interval of radius six fifths, outwards near zero. -/
private def pressed (t : ℝ) : ℝ := 6 / 5 * sin (arctan (2 * t))

private lemma hasDerivAt_pressed (t : ℝ) :
    HasDerivAt pressed (6 / 5 * (cos (arctan (2 * t)) * (1 / (1 + (2 * t) ^ 2) * 2))) t := by
  have h := (((hasDerivAt_id t).const_mul 2).arctan.sin).const_mul (6 / 5 : ℝ)
  exact h.congr_deriv (by simp)

private lemma contDiff_pressed : ContDiff ℝ ∞ pressed :=
  contDiff_const.mul (contDiff_sin.comp (contDiff_arctan.comp (contDiff_const.mul contDiff_id)))

private lemma deriv_pressed_pos (t : ℝ) : 0 < deriv pressed t := by
  rw [(hasDerivAt_pressed t).deriv]
  have := cos_arctan_pos (2 * t)
  positivity

private lemma abs_pressed_lt (t : ℝ) : |pressed t| < 6 / 5 := by
  obtain ⟨h₁, h₂⟩ := arctan_mem_Ioo (2 * t)
  have hc := cos_arctan_pos (2 * t)
  have hs : |sin (arctan (2 * t))| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [sin_sq_add_cos_sq (arctan (2 * t))]
  rw [pressed, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
  linarith

/-- A point between two points beyond a bound is beyond it. -/
private lemma lt_lerp {a x y t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hx : a < x) (hy : a < y) :
    a < x + t * (y - x) := by
  have h := (convex_Ioi a).add_smul_sub_mem hx hy (t := t) ⟨t0, t1⟩
  simpa using h

/-- Near zero the pressed line moves away from it, and outside the unit interval it stays there. -/
private lemma pressed_far {t : ℝ} (ht : 0 ≤ t) : (t ≤ 1 → t ≤ pressed t) ∧
    (1 ≤ t → 1 < pressed t) := by
  have h1 : (1 : ℝ) < pressed 1 := by
    rw [pressed, sin_arctan, mul_one, mul_div_assoc', lt_div_iff₀ (by positivity), one_mul,
      sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨fun h => ?_, fun h => h1.trans_le ?_⟩
  · rw [pressed, sin_arctan, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hr : √(1 + (2 * t) ^ 2) ≤ 12 / 5 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
    nlinarith
  · exact (strictMono_of_deriv_pos deriv_pressed_pos).monotone h

/-- The excess over the identity of the positive half of the line pressed below six twenty
fifths. -/
private def excess (t : ℝ) : ℝ :=
  smoothTransition (5 * t) * (pressed (5 * t) - 5 * t) / 5

private lemma contDiff_excess : ContDiff ℝ ∞ excess :=
  ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    ((contDiff_pressed.comp (contDiff_const.mul contDiff_id)).sub
      (contDiff_const.mul contDiff_id))).div_const _

private lemma excess_spec (t : ℝ) : (t ≤ 0 → excess t = 0 ∧ deriv excess t = 0) ∧
    -1 < deriv excess t ∧ t + excess t < 6 / 25 ∧ (0 < t → 0 < t + excess t) := by
  have hd : HasDerivAt excess ((deriv smoothTransition (5 * t) * 5 * (pressed (5 * t) - 5 * t) +
      smoothTransition (5 * t) * (deriv pressed (5 * t) * 5 - 5)) / 5) t := by
    have h5 : HasDerivAt (fun t : ℝ => 5 * t) 5 t := by simpa using (hasDerivAt_id t).const_mul 5
    have := (((((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
      h5).fun_mul ((((contDiff_pressed.differentiable (by simp)) _).hasDerivAt.comp t h5).sub
        h5))).div_const 5
    exact this
  have hp := deriv_pressed_pos (5 * t)
  have s0 := smoothTransition.nonneg (5 * t)
  have s1 := smoothTransition.le_one (5 * t)
  have hb := (abs_lt.1 (abs_pressed_lt (5 * t))).2
  have hlt : t + excess t < 6 / 25 := by
    rcases le_or_gt (5 * t) 1 with h | h
    · have := lt_lerp s0 s1 (show (-6 / 5 : ℝ) < -(5 * t) by linarith)
        (show (-6 / 5 : ℝ) < -pressed (5 * t) by linarith)
      simp only [excess]
      linarith
    · rw [excess, smoothTransition.one_of_one_le h.le]
      linarith
  refine ⟨fun h => ⟨?_, ?_⟩, ?_, hlt, fun h => ?_⟩
  · rw [excess, smoothTransition.zero_of_nonpos (by linarith)]; ring
  · rw [hd.deriv, smoothTransition.zero_of_nonpos (by linarith),
      deriv_smoothTransition_eq_zero (.inl (by linarith))]
    ring
  · rw [hd.deriv, lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
    have hm : 0 ≤ deriv smoothTransition (5 * t) * (pressed (5 * t) - 5 * t) := by
      by_cases h : 5 * t ≤ 0 ∨ 1 ≤ 5 * t
      · rw [deriv_smoothTransition_eq_zero h, zero_mul]
      · push Not at h
        exact mul_nonneg smoothTransition.monotone.deriv_nonneg
          (sub_nonneg.2 ((pressed_far h.1.le).1 h.2.le))
    rcases s1.eq_or_lt with e | e
    · rw [e]; nlinarith
    · nlinarith [mul_nonneg s0 hp.le]
  · have hpos : 0 < pressed (5 * t) := by
      have := strictMono_of_deriv_pos deriv_pressed_pos (show (0 : ℝ) < 5 * t by linarith)
      simpa [pressed] using this
    have := lt_lerp s0 s1 (show (0 : ℝ) < 5 * t by linarith) hpos
    rw [excess]
    linarith

/-- The first coordinate pressed beyond the outer rims of the holes of genus `g`. -/
private def pressX (g : ℕ) (x : ℝ) : ℝ := x - excess (2 - x) + excess (x - (3 * g + 1))

private lemma pressX_spec {g : ℕ} (hg : 0 < g) : ContDiff ℝ ∞ (pressX g) ∧
    (∀ x, 0 < deriv (pressX g) x) ∧ (∀ x, pressX g x ∈ Ioo (44 / 25 : ℝ) (3 * g + 31 / 25)) ∧
    ∀ x, x ∈ Icc (2 : ℝ) (3 * g + 1) → pressX g x = x := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hid : ∀ x ∈ Icc (2 : ℝ) (3 * g + 1), pressX g x = x := fun x hx => by
    rw [pressX, ((excess_spec _).1 (by linarith [hx.1] : 2 - x ≤ 0)).1,
      ((excess_spec _).1 (by linarith [hx.2] : x - (3 * g + 1) ≤ 0)).1]
    ring
  have hd : ∀ x, HasDerivAt (pressX g)
      (1 + deriv excess (2 - x) + deriv excess (x - (3 * g + 1))) x := fun x => by
    have he := fun y => (contDiff_excess.differentiable (by simp) y).hasDerivAt
    have := ((hasDerivAt_id x).sub ((he (2 - x)).comp x ((hasDerivAt_id x).const_sub 2))).add
      ((he (x - (3 * g + 1))).comp x ((hasDerivAt_id x).sub_const (3 * (g : ℝ) + 1)))
    exact this.congr_deriv (by ring)
  refine ⟨(contDiff_id.sub (contDiff_excess.comp (contDiff_const.sub contDiff_id))).add
    (contDiff_excess.comp (contDiff_id.sub contDiff_const)), fun x => ?_, fun x => ?_, hid⟩
  · rw [(hd x).deriv]
    rcases le_or_gt 2 x with h | h
    · rw [((excess_spec _).1 (by linarith : 2 - x ≤ 0)).2]
      linarith [(excess_spec (x - (3 * g + 1))).2.1]
    · rw [((excess_spec _).1 (by linarith : x - (3 * g + 1) ≤ 0)).2]
      linarith [(excess_spec (2 - x)).2.1]
  · rcases lt_or_ge x 2 with h | h
    · rw [pressX, ((excess_spec _).1 (by linarith : x - (3 * g + 1) ≤ 0)).1]
      have := (excess_spec (2 - x)).2.2.1
      have := (excess_spec (2 - x)).2.2.2 (by linarith)
      constructor <;> linarith
    rcases le_or_gt x (3 * g + 1) with h' | h'
    · rw [hid x ⟨h, h'⟩]; constructor <;> linarith
    · rw [pressX, ((excess_spec _).1 (by linarith : 2 - x ≤ 0)).1]
      have := (excess_spec (x - (3 * g + 1))).2.2.1
      have := (excess_spec (x - (3 * g + 1))).2.2.2 (by linarith)
      constructor <;> linarith

/-- **A link of the handlebody is isotopic to one in a low box round the holes.** -/
theorem exists_boxSqueezed {g : ℕ} (hg : 0 < g)
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      ∀ x ∈ (inSpace L').image, x 0 ∈ Icc (44 / 25 : ℝ) (3 * g + 31 / 25) ∧ |x 1| ≤ 6 / 5 := by
  obtain ⟨hX, hX', hXI, hXid⟩ := pressX_spec hg
  have hone : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ) := contDiff_const
  have hΦ := (isEmbeddingFamily_squeezeFst hX hX' hone fun _ => ⟨zero_le_one, le_rfl⟩).comp
    (isEmbeddingFamily_squeezeSnd contDiff_pressed deriv_pressed_pos hone
      fun _ => ⟨zero_le_one, le_rfl⟩)
  have hval : ∀ s (q : ℝ × ℝ), (squeezeFst (pressX g) (fun _ => 1) s ∘
      squeezeSnd pressed (fun _ => 1) s) q = (q.1 + smoothTransition s * (pressX g q.1 - q.1),
        q.2 + smoothTransition s * (pressed q.2 - q.2)) := fun s q => by
    simp [squeezeFst, squeezeSnd]
  obtain ⟨L', hiso, -, himg⟩ := exists_moved_levelMap L hΦ fun s x hx => by
    obtain ⟨hr, hz⟩ := mem_union_singleton.1 (image_inSpace_subset L hx)
    obtain ⟨hdisc, hoff⟩ := mem_planarRegion.1 hr
    refine mem_union_singleton.2 ⟨mem_planarRegion.2 ?_, by simpa using hz⟩
    simp only [levelMap_zero, levelMap_one, hval]
    have t0 := smoothTransition.nonneg s
    have t1 := smoothTransition.le_one s
    generalize smoothTransition s = t at t0 t1
    refine ⟨?_, fun i => ?_⟩
    · obtain ⟨a₁, a₂⟩ := hXI (x 0)
      obtain ⟨b₁, b₂⟩ := abs_lt.1 (abs_pressed_lt (x 1))
      have hend : pressX g (x 0) ^ 2 + pressed (x 1) ^ 2 < (3 * g + 2) ^ 2 := by
        have : pressX g (x 0) ^ 2 < (3 * g + 31 / 25) ^ 2 := by nlinarith
        have : pressed (x 1) ^ 2 < 36 / 25 := by nlinarith
        have : (1 : ℝ) ≤ g := by exact_mod_cast hg
        nlinarith
      simp only at hdisc ⊢
      have hmax := lt_lerp t0 t1 (neg_lt_neg hdisc) (neg_lt_neg hend)
      nlinarith [mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1))
        (add_nonneg (sq_nonneg (pressX g (x 0) - x 0)) (sq_nonneg (pressed (x 1) - x 1)))]
    · have hi := hoff i
      have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      set c := 3 * ((i : ℝ) + 1) with hc
      simp only at hi ⊢
      rcases lt_or_ge (1 : ℝ) |x 0 - c| with h | h
      · -- beside the hole the first coordinate stays beside it
        have hm := strictMono_of_deriv_pos hX'
        have e₁ : pressX g (c - 1) = c - 1 := hXid _ ⟨by linarith, by linarith⟩
        have e₂ : pressX g (c + 1) = c + 1 := hXid _ ⟨by linarith, by linarith⟩
        rcases lt_abs.1 h with h | h
        · have := e₂ ▸ hm (show c + 1 < x 0 by linarith)
          have : 1 < x 0 + t * (pressX g (x 0) - x 0) - c := by
            linarith [lt_lerp t0 t1 (show c + 1 < x 0 by linarith) this]
          nlinarith [sq_nonneg (x 1 + t * (pressed (x 1) - x 1))]
        · have := e₁ ▸ hm (show x 0 < c - 1 by linarith)
          have : x 0 + t * (pressX g (x 0) - x 0) - c < -1 := by
            linarith [lt_lerp t0 t1 (show 1 - c < -x 0 by linarith)
              (show 1 - c < -pressX g (x 0) by linarith)]
          nlinarith [sq_nonneg (x 1 + t * (pressed (x 1) - x 1))]
      · -- over or under the hole it is fixed and the second one does not pass it
        obtain ⟨h₁, h₂⟩ := abs_le.1 h
        rw [hXid (x 0) ⟨by linarith, by linarith⟩, sub_self, mul_zero, add_zero]
        have habs : |pressed (x 1)| = pressed |x 1| := by
          rcases le_total 0 (x 1) with h' | h'
          · rw [abs_of_nonneg h', abs_of_nonneg]
            have := (strictMono_of_deriv_pos deriv_pressed_pos).monotone h'
            simpa [pressed] using this
          · rw [abs_of_nonpos h', abs_of_nonpos, pressed, pressed, mul_neg, arctan_neg, sin_neg,
              mul_neg]
            have := (strictMono_of_deriv_pos deriv_pressed_pos).monotone h'
            simpa [pressed] using this
        have hsum : |x 1 + t * (pressed (x 1) - x 1)| =
            |x 1| + t * (pressed |x 1| - |x 1|) := by
          rw [← habs]
          rcases le_total 0 (x 1) with h' | h'
          · have h0 : 0 ≤ pressed (x 1) := by
              have := (strictMono_of_deriv_pos deriv_pressed_pos).monotone h'
              simpa [pressed] using this
            rw [abs_of_nonneg h', abs_of_nonneg h0, abs_of_nonneg]
            nlinarith
          · have h0 : pressed (x 1) ≤ 0 := by
              have := (strictMono_of_deriv_pos deriv_pressed_pos).monotone h'
              simpa [pressed] using this
            rw [abs_of_nonpos h', abs_of_nonpos h0, abs_of_nonpos]
            · ring
            · nlinarith
        rw [← sq_abs (x 1 + t * (pressed (x 1) - x 1)), hsum]
        obtain ⟨f₁, f₂⟩ := pressed_far (abs_nonneg (x 1))
        rw [← sq_abs (x 1)] at hi
        rcases le_or_gt |x 1| 1 with h' | h'
        · have := f₁ h'
          nlinarith [mul_nonneg t0 (sub_nonneg.2 this), abs_nonneg (x 1)]
        · have := f₂ h'.le
          have : 1 < |x 1| + t * (pressed |x 1| - |x 1|) := lt_lerp t0 t1 h' this
          nlinarith
  refine ⟨L', hiso, ?_⟩
  rw [himg]
  rintro _ ⟨x, -, rfl⟩
  simp only [levelMap_zero, levelMap_one, hval, smoothTransition.one_of_one_le le_rfl, one_mul,
    add_sub_cancel]
  exact ⟨Ioo_subset_Icc_self (hXI _), (abs_pressed_lt _).le⟩

end Canon.BHMVPlanar

end
