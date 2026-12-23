import Canon.Other.Proofs.Lemmas.Topology.CircleArcs
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Basic

/-!
# Homeomorphisms of the disc prescribed on the sides of a polygon

Increasing maps of the sides of a polygon onto consecutive arcs of the circle come from a
homeomorphism of the disc. Two maps halve the disc along the diameter.

## Main results

* `Canon.exists_rimHomeomorph`: prescribed sides;
* `Canon.upperHalfMap`, `Canon.upperHalfInv`: the upper half disc parametrised by the disc.
-/

noncomputable section

open Set Metric
open scoped Real

namespace Canon

/-- The angle `t`, in turns, as a point of the rim. -/
def rimTurnPoint (t : ℝ) : closedBall (0 : ℂ) 1 :=
  polygonPoint 1 t

theorem coe_rimTurnPoint (t : ℝ) : (rimTurnPoint t : ℂ) = Circle.exp (2 * π * t) := by
  simp [rimTurnPoint, polygonPoint]

theorem polygonPoint_eq_rimTurnPoint (n : ℕ) (t : ℝ) : polygonPoint n t = rimTurnPoint (t / n) :=
  Subtype.ext (by simp [rimTurnPoint, polygonPoint])

/-- The rim repeats after the number of sides. -/
theorem polygonPoint_add_mul (n : ℕ) (t : ℝ) (m : ℕ) :
    polygonPoint n (t + m * n) = polygonPoint n t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine Subtype.ext ?_
    change (Circle.exp (2 * π * ((t + m * n) / n)) : ℂ) = Circle.exp (2 * π * (t / n))
    rw [show 2 * π * ((t + m * n) / n) = 2 * π * (t / n) + (m : ℤ) * (2 * π) by
      field_simp; push_cast; ring]
    exact congrArg _ (Circle.periodic_exp.int_mul m _)

/-- Increasing maps of consecutive unit intervals onto consecutive intervals join up. -/
private theorem exists_strictMono_sides {n : ℕ} (u : ℕ → ℝ → ℝ) (a : ℕ → ℝ)
    (hu : ∀ k < n, ContinuousOn (u k) (Icc 0 1) ∧ StrictMonoOn (u k) (Icc 0 1) ∧
      u k 0 = a k ∧ u k 1 = a (k + 1)) :
    ∀ m, 0 < m → m ≤ n → ∃ f : ℝ → ℝ,
      (ContinuousOn f (Icc (0 : ℝ) m) ∧ StrictMonoOn f (Icc (0 : ℝ) m)) ∧
      ∀ k < m, ∀ s ∈ Icc (0 : ℝ) 1, f (k + s) = u k s := by
  intro m
  induction m with
  | zero => exact fun h => absurd h (lt_irrefl 0)
  | succ m ih =>
    intro _ hm
    obtain ⟨hc, hmono, -, -⟩ := hu m hm
    have hshift : MapsTo (fun t : ℝ => t - m) (Icc (m : ℝ) (m + 1 : ℕ)) (Icc 0 1) := fun t ht => by
      push_cast at ht
      constructor <;> linarith [ht.1, ht.2]
    have hv : ContinuousOn (fun t => u m (t - m)) (Icc (m : ℝ) (m + 1 : ℕ)) ∧
        StrictMonoOn (fun t => u m (t - m)) (Icc (m : ℝ) (m + 1 : ℕ)) :=
      ⟨hc.comp (by fun_prop) hshift,
        fun s hs t ht hst => hmono (hshift hs) (hshift ht) (by linarith)⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · refine ⟨fun t => u 0 (t - (0 : ℕ)), by simpa using hv, fun k hk s _ => ?_⟩
      obtain rfl : k = 0 := by omega
      simp
    obtain ⟨f, hf, hfu⟩ := ih hm0 (by omega)
    obtain ⟨g, hg, hgf, hgv⟩ := exists_strictMono_glue (a := (0 : ℝ)) (b := (m : ℝ))
      (c := ((m + 1 : ℕ) : ℝ)) (Nat.cast_nonneg m) (by push_cast; linarith) hf hv (by
        have h1 := hfu (m - 1) (by omega) 1 (by simp)
        rw [Nat.cast_sub hm0, Nat.cast_one, sub_add_cancel, (hu (m - 1) (by omega)).2.2.2,
          Nat.sub_add_cancel hm0] at h1
        rw [h1]
        simp [(hu m hm).2.2.1])
    refine ⟨g, hg, fun k hk s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
      rw [hgf ⟨by positivity [hs.1], by linarith [hs.2]⟩, hfu k hk s hs]
    · rw [hgv ⟨by linarith [hs.1], by push_cast; linarith [hs.2]⟩]
      simp

/-- Increasing maps of the sides of a polygon onto consecutive arcs, one whole turn in all, come
from a homeomorphism of the disc. -/
theorem exists_rimHomeomorph {n : ℕ} (hn : 0 < n) (u : ℕ → ℝ → ℝ) (a : ℕ → ℝ)
    (hu : ∀ k < n, ContinuousOn (u k) (Icc 0 1) ∧ StrictMonoOn (u k) (Icc 0 1) ∧
      u k 0 = a k ∧ u k 1 = a (k + 1)) (ha : a n = a 0 + 1) :
    ∃ R : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      ∀ k < n, ∀ s ∈ Icc (0 : ℝ) 1, R (polygonPoint n (k + s)) = rimTurnPoint (u k s) := by
  obtain ⟨f, ⟨hfc, hfm⟩, hf⟩ := exists_strictMono_sides u a hu n hn le_rfl
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hπ := Real.two_pi_pos
  have hscale : MapsTo (fun t : ℝ => t / (2 * π) * n) (Icc 0 (0 + 2 * π)) (Icc (0 : ℝ) n) :=
    fun t ht => by
      rw [zero_add] at ht
      exact ⟨by positivity [ht.1],
        mul_le_of_le_one_left hnR.le ((div_le_one hπ).2 ht.2)⟩
  obtain ⟨R, hR, hRt⟩ := exists_homeomorph_of_window (w := 0) (w' := 2 * π * a 0)
    (h := fun t => 2 * π * f (t / (2 * π) * n))
    (continuousOn_const.mul (hfc.comp (by fun_prop) hscale))
    (fun s hs t ht hst => mul_lt_mul_of_pos_left (hfm (hscale hs) (hscale ht)
      (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hst hπ) hnR)) hπ)
    (by
      have := hf 0 hn 0 (by simp)
      simp only [Nat.cast_zero, add_zero] at this
      simp [this, (hu 0 hn).2.2.1])
    (by
      have := hf (n - 1) (by omega) 1 (by simp)
      rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel, (hu (n - 1) (by omega)).2.2.2,
        Nat.sub_add_cancel hn, ha] at this
      rw [zero_add, div_self hπ.ne', one_mul, this]
      ring)
  refine ⟨R.subtype fun z => by simp [hR], fun k hk s hs => ?_⟩
  refine Subtype.ext ?_
  have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have h0 : 0 ≤ ((k : ℝ) + s) / n := by positivity [hs.1]
  have h1 : ((k : ℝ) + s) / n ≤ 1 := (div_le_one hnR).2 (by linarith [hs.2])
  have key := hRt (2 * π * ((k + s) / n)) ⟨by positivity, by nlinarith⟩
  change R (Circle.exp (2 * π * ((k + s) / n)) : ℂ) = _
  rw [coe_rimTurnPoint, Circle.coe_exp, Circle.coe_exp]
  simp only [anglePoint] at key
  rw [key, show 2 * π * ((k + s) / n) / (2 * π) * n = k + s by field_simp, hf k hk s hs]

/-- The disc turned over along the diameter. -/
def discMirror : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  Complex.conjCLE.toHomeomorph.subtype fun z => by simp

@[simp]
theorem coe_discMirror (z : closedBall (0 : ℂ) 1) :
    (discMirror z : ℂ) = (starRingEnd ℂ) z.1 :=
  rfl

@[simp]
theorem discMirror_discMirror (z : closedBall (0 : ℂ) 1) : discMirror (discMirror z) = z :=
  Subtype.ext (by simp)

/-- Turning over reverses the rim. -/
theorem discMirror_polygonPoint (n : ℕ) (t : ℝ) :
    discMirror (polygonPoint n t) = polygonPoint n (-t) := by
  refine Subtype.ext ?_
  change (starRingEnd ℂ) (Circle.exp (2 * π * (t / n)) : ℂ) = Circle.exp (2 * π * (-t / n))
  rw [neg_div, mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj]

/-- Turning over takes a side to the one as far from the other end, backwards. -/
theorem discMirror_polygonPoint_sub (n : ℕ) {k : ℕ} (hk : k < n) (s : ℝ) :
    discMirror (polygonPoint n (k + s)) = polygonPoint n ((n - 1 - k : ℕ) + (1 - s)) := by
  rw [discMirror_polygonPoint, ← polygonPoint_add_mul n (-(k + s)) 1, Nat.cast_sub (by omega),
    Nat.cast_sub (by omega : 1 ≤ n)]
  congr 1
  push_cast
  ring

/-- The disc onto its upper half: vertical segments are halved towards the upper half circle. -/
def upperHalfMap (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨⟨z.1.re, (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2⟩, by
    have h := mem_closedBall_zero_iff.1 z.2
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one] at h
    rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one]
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - z.1.re ^ 2 by nlinarith)
    nlinarith [sq_nonneg (z.1.im - Real.sqrt (1 - z.1.re ^ 2))]⟩

theorem continuous_upperHalfMap : Continuous upperHalfMap := by
  refine Continuous.subtype_mk ?_ _
  exact (Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (by fun_prop) (by fun_prop))).congr fun z => rfl

/-- Its inverse, extended by its value on the diameter below it. -/
def upperHalfInv (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨⟨z.1.re, 2 * max z.1.im 0 - Real.sqrt (1 - z.1.re ^ 2)⟩, by
    have h := mem_closedBall_zero_iff.1 z.2
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one] at h
    rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one]
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - z.1.re ^ 2 by nlinarith)
    have h3 : max z.1.im 0 ≤ Real.sqrt (1 - z.1.re ^ 2) :=
      max_le (Real.le_sqrt_of_sq_le (by linarith)) (Real.sqrt_nonneg _)
    nlinarith [le_max_right z.1.im 0, sq_nonneg (max z.1.im 0)]⟩

theorem continuous_upperHalfInv : Continuous upperHalfInv := by
  refine Continuous.subtype_mk ?_ _
  exact (Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (by fun_prop) (by fun_prop))).congr fun z => rfl

theorem im_upperHalfMap_nonneg (z : closedBall (0 : ℂ) 1) : 0 ≤ (upperHalfMap z).1.im := by
  have h := mem_closedBall_zero_iff.1 z.2
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one] at h
  have h1 : |z.1.im| ≤ Real.sqrt (1 - z.1.re ^ 2) := Real.abs_le_sqrt (by linarith)
  change 0 ≤ (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2
  linarith [neg_abs_le z.1.im]

theorem upperHalfInv_upperHalfMap (z : closedBall (0 : ℂ) 1) :
    upperHalfInv (upperHalfMap z) = z := by
  refine Subtype.ext (Complex.ext rfl ?_)
  change 2 * max (upperHalfMap z).1.im 0 - Real.sqrt (1 - z.1.re ^ 2) = z.1.im
  rw [max_eq_left (im_upperHalfMap_nonneg z)]
  simp only [upperHalfMap]
  ring

theorem upperHalfMap_upperHalfInv {z : closedBall (0 : ℂ) 1} (hz : 0 ≤ z.1.im) :
    upperHalfMap (upperHalfInv z) = z := by
  refine Subtype.ext (Complex.ext rfl ?_)
  simp [upperHalfMap, upperHalfInv, max_eq_left hz]

/-- The upper half circle is fixed, and the lower one goes straight up to the diameter. -/
theorem upperHalfMap_rimTurnPoint {t : ℝ} :
    (t ∈ Icc (0 : ℝ) (1 / 2) → upperHalfMap (rimTurnPoint t) = rimTurnPoint t) ∧
    (t ∈ Icc (1 / 2 : ℝ) 1 → (upperHalfMap (rimTurnPoint t) : ℂ) = Real.cos (2 * π * t)) := by
  have e : ∀ t : ℝ, ((rimTurnPoint t).1.re = Real.cos (2 * π * t)) ∧
      (rimTurnPoint t).1.im = Real.sin (2 * π * t) := fun t => by
    rw [coe_rimTurnPoint, Circle.coe_exp]
    exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
  have hs : Real.sqrt (1 - Real.cos (2 * π * t) ^ 2) = |Real.sin (2 * π * t)| :=
    (Real.abs_sin_eq_sqrt_one_sub_cos_sq _).symm
  constructor
  · intro ht
    have : 0 ≤ Real.sin (2 * π * t) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity [ht.1]) (by nlinarith [ht.2, Real.pi_pos])
    refine Subtype.ext (Complex.ext rfl ?_)
    simp only [upperHalfMap, e, hs, abs_of_nonneg this]
    ring
  · intro ht
    have : Real.sin (2 * π * t) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [ht.2, Real.pi_pos])
        (by nlinarith [ht.1, Real.pi_pos])
    refine Complex.ext ?_ ?_
    · simp only [upperHalfMap, e, Complex.ofReal_re]
    · simp only [upperHalfMap, e, hs, abs_of_nonpos this, Complex.ofReal_im]
      ring

end Canon
