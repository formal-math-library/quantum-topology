import Mathlib.Analysis.Calculus.Deriv.Prod
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Torus.Chart
import Canon.Other.Proofs.Lemmas.Skein.Torus.Corner
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# The longitude times the meridian

Stacking the longitude on the meridian gives a diagram with one crossing. Its smoothings are the
zigzags around the two diagonals, so the product is `A (1, 1) + A⁻¹ (1, -1)`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus


lemma one_lt_two_pi : 1 < 2 * π := by linarith [Real.two_le_pi]

lemma eq_zero_of_abs_mul_lt {k : ℤ} {c : ℝ} (hc : 0 < c) (h : |(k : ℝ) * c| < c) : k = 0 := by
  rw [abs_mul, abs_of_pos hc, mul_lt_iff_lt_one_left hc] at h
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)

/-- Near a multiple of `h` the zigzag is near a multiple of `h` of the same parity. -/
lemma zigzag_near {h : ℝ} (hh : 0 < h) (hh' : 1 < h) {s : ℝ} {k : ℤ}
    (hs : |s - k * h| < 1 / 8) :
    ∃ l : ℤ, |zigzag hh s - (k + 2 * l) * h| < 3 / 16 := by
  have hp := periodic_zigzag hh
  have hc := cornerDist_le hs
  have hpos := cornerDist_pos (s - k * h)
  have hz := zigzag_eq_of_mem hh (hs.le.trans (by linarith))
  obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' k
  · refine ⟨-i, ?_⟩
    have he := hp.int_mul i (s - ((2 * i : ℤ) : ℝ) * h)
    rw [show s - ((2 * i : ℤ) : ℝ) * h + (i : ℤ) * (2 * h) = s by push_cast; ring, hz] at he
    rw [he]; push_cast
    rw [show (2 * (i : ℝ) + 2 * -i) * h = 0 by ring, sub_zero, abs_of_pos]
    · push_cast at hc; exact hc
    · push_cast at hpos; exact hpos
  · refine ⟨-i, ?_⟩
    have he := hp.int_mul i (s - ((2 * i + 1 : ℤ) : ℝ) * h + h)
    rw [show s - ((2 * i + 1 : ℤ) : ℝ) * h + h + (i : ℤ) * (2 * h) = s by push_cast; ring,
      zigzag_add_half hh hh', hz] at he
    rw [he]; push_cast
    rw [show h - cornerDist (s - (2 * (i : ℝ) + 1) * h) - (2 * (i : ℝ) + 1 + 2 * -i) * h =
      -cornerDist (s - (2 * (i : ℝ) + 1) * h) by ring, abs_neg, abs_of_pos]
    · push_cast at hc; exact hc
    · push_cast at hpos; exact hpos

/-- Away from the multiples of `h` the zigzag is a distance to a multiple of `2 * h`. -/
lemma zigzag_far {h : ℝ} (hh : 0 < h) (hh' : 1 < h) {s : ℝ}
    (hs : ∀ k : ℤ, 1 / 8 ≤ |s - k * h|) : ∃ i : ℤ, zigzag hh s = |s - i * (2 * h)| := by
  set i := toIcoDiv (show 0 < 2 * h by positivity) (-h) s
  obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico (show 0 < 2 * h by positivity) (-h) s
  have hx : toIcoMod (show 0 < 2 * h by positivity) (-h) s = s - i * (2 * h) := by
    rw [toIcoMod, zsmul_eq_mul]
  rw [hx] at h1 h2
  refine ⟨i, ?_⟩
  rw [← (periodic_zigzag hh).sub_int_mul_eq i (x := s)]
  refine zigzag_eq_abs hh hh' ?_ (abs_le.2 ⟨?_, ?_⟩)
  · simpa [mul_assoc, mul_left_comm] using hs (2 * i)
  · have hk := hs (2 * i - 1)
    push_cast at hk
    by_contra hcon
    rw [abs_of_nonneg (by linarith)] at hk
    linarith
  · have hk := hs (2 * i + 1)
    push_cast at hk
    rw [abs_of_neg (by linarith)] at hk
    linarith

/-- Two strands with height bump over the crossing: coordinates of the crossing diagram. -/
def crossHeight (t : ℝ) : ℝ := 1 / 2 + periodicBump Real.two_pi_pos (2 * π * t) / 8

lemma contDiff_crossHeight : ContDiff ℝ ∞ crossHeight := by
  exact contDiff_const.add (((contDiff_periodicBump Real.two_pi_pos
    (by linarith [one_lt_two_pi])).comp (contDiff_const.mul contDiff_id)).div_const 8)

lemma crossHeight_periodic (t : ℝ) : crossHeight (t + 1) = crossHeight t := by
  simp [crossHeight, mul_add, (periodic_periodicBump Real.two_pi_pos) _]

lemma crossHeight_mem (t : ℝ) : crossHeight t ∈ Icc (1 / 2 : ℝ) (65 / 128) := by
  have h1 := periodicBump_nonneg Real.two_pi_pos (2 * π * t)
  have h2 := periodicBump_le Real.two_pi_pos (2 * π * t)
  constructor <;> unfold crossHeight <;> linarith

/-- The longitude above the meridian, with the two heights moved by `u` from those of the stack
to those of the local model. -/
lemma isAngleLink_crossing {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsAngleLink ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]
      ![fun t => (1 - u) * (3 / 4) + u * crossHeight t, fun _ => (1 - u) / 4 + u / 2] := by
  have hne : ∀ (s t : ℝ), angleMap 1 (2 * π * s, 0) = angleMap 1 (0, 2 * π * t) →
      (1 - u) * (3 / 4) + u * crossHeight s ≠ (1 - u) / 4 + u / 2 := fun s t hst he => by
    obtain ⟨⟨m, hm⟩, -⟩ := angleMap_one_eq_iff.1 hst
    have hb : periodicBump Real.two_pi_pos (2 * π * s) = periodicBump Real.two_pi_pos 0 := by
      rw [show 2 * π * s = 0 + m * (2 * π) by simpa using hm]
      exact (periodic_periodicBump Real.two_pi_pos).int_mul m 0
    have h0 := periodicBump_zero Real.two_pi_pos
    simp only [crossHeight, hb] at he
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst h; norm_num at he
    · nlinarith [mul_pos h h0, hu.2]
  refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩, Fin.forall_fin_two.2
      ⟨fun t => ?_, fun t => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩, ?_, Fin.forall_fin_two.2
      ⟨fun t => ?_, fun t => ?_⟩⟩
  · exact (contDiff_const.mul contDiff_id).prodMk contDiff_const
  · exact contDiff_const.prodMk (contDiff_const.mul contDiff_id)
  · exact contDiff_const.add (contDiff_const.mul contDiff_crossHeight)
  · exact contDiff_const
  · obtain ⟨h1, h2⟩ := crossHeight_mem t
    show (1 - u) * (3 / 4) + u * crossHeight t ∈ _
    constructor <;> nlinarith [hu.1, hu.2]
  · show (1 - u) / 4 + u / 2 ∈ _
    constructor <;> nlinarith [hu.1, hu.2]
  · exact angleMap_one_eq_iff.2 ⟨⟨1, by simp; ring⟩, 0, by simp⟩
  · exact angleMap_one_eq_iff.2 ⟨⟨0, by simp⟩, 1, by simp; ring⟩
  · show (1 - u) * (3 / 4) + u * crossHeight (t + 1) = _
    rw [crossHeight_periodic]
    rfl
  · rfl
  · have key : ∀ s t : ℝ, (∃ m : ℤ, 2 * π * s = 2 * π * t + m * (2 * π)) → ∃ k : ℤ, t = s + k :=
      fun s t ⟨m, hm⟩ => ⟨-m, by
        have : s = t + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm)
        push_cast; linarith⟩
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact fun s t hv _ => ⟨rfl, key s t (angleMap_one_eq_iff.1 hv).1⟩
    · exact fun s t hv hz => absurd hz (hne s t hv)
    · exact fun s t hv hz => absurd hz.symm (hne t s hv.symm)
    · exact fun s t hv _ => ⟨rfl, key s t (angleMap_one_eq_iff.1 hv).2⟩
  · show deriv (fun t => (2 * π * t, (0 : ℝ))) t ≠ 0
    have hd : HasDerivAt (fun u : ℝ => (2 * π * u, (0 : ℝ))) (2 * π * 1, 0) t :=
      HasDerivAt.prodMk ((hasDerivAt_id t).const_mul (2 * π)) (hasDerivAt_const t (0 : ℝ))
    rw [hd.deriv]
    simp [pi_ne_zero]
  · show deriv (fun t => ((0 : ℝ), 2 * π * t)) t ≠ 0
    have hd : HasDerivAt (fun u : ℝ => ((0 : ℝ), 2 * π * u)) (0, 2 * π * 1) t :=
      HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)) ((hasDerivAt_id t).const_mul (2 * π))
    rw [hd.deriv]
    simp [pi_ne_zero]

/-- The zigzag around a diagonal, scaled by `a`; the sign `e` chooses the diagonal. -/
def diagonal (e a t : ℝ) : ℝ × ℝ :=
  ((4 * π * t + a * zigzag Real.two_pi_pos (4 * π * t)) / 2,
    e * ((4 * π * t - a * zigzag Real.two_pi_pos (4 * π * t)) / 2))

lemma contDiff_diagonal (e : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => diagonal e p.1 p.2 := by
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * zigzag Real.two_pi_pos (4 * π * p.2) :=
    contDiff_fst.mul ((contDiff_zigzag Real.two_pi_pos one_lt_two_pi).comp
      (contDiff_const.mul contDiff_snd))
  exact ((((contDiff_const.mul contDiff_snd)).add hz).div_const 2).prodMk
    (contDiff_const.mul ((((contDiff_const.mul contDiff_snd)).sub hz).div_const 2))

lemma isAngleLink_diagonal {e a : ℝ} (he : e = 1 ∨ e = -1) (ha : a ∈ Icc (0 : ℝ) 1) :
    IsAngleLink (n := 1) (fun _ => diagonal e a) fun _ _ => 1 / 2 := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  refine ⟨fun _ => (contDiff_diagonal e).comp (contDiff_const.prodMk contDiff_id),
    fun _ => contDiff_const, fun _ _ => by norm_num, fun _ t => ?_, fun _ _ => rfl,
    fun i j s t hst _ => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · have hp : zigzag Real.two_pi_pos (4 * π * (t + 1)) = zigzag Real.two_pi_pos (4 * π * t) := by
      rw [← periodic_zigzag Real.two_pi_pos (4 * π * t)]; ring_nf
    refine angleMap_one_eq_iff.2 ⟨⟨1, ?_⟩, ?_⟩
    · simp [diagonal, hp]; ring
    · rcases he with rfl | rfl
      · exact ⟨1, by simp [diagonal, hp]; ring⟩
      · exact ⟨-1, by simp [diagonal, hp]; ring⟩
  · obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 hst
    simp only [diagonal] at hm hn
    set x := zigzag Real.two_pi_pos (4 * π * s)
    set y := zigzag Real.two_pi_pos (4 * π * t)
    obtain ⟨n', hn'⟩ : ∃ n' : ℤ, (4 * π * s - a * x) / 2 =
        (4 * π * t - a * y) / 2 + n' * (2 * π) := by
      rcases he with rfl | rfl
      · exact ⟨n, by linarith⟩
      · exact ⟨-n, by push_cast; linarith⟩
    have hd : a * x - a * y = ((m - n' : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    have hb : |a * x - a * y| < 2 * π := by
      obtain ⟨x0, x1⟩ := zigzag_mem Real.two_pi_pos one_lt_two_pi (4 * π * s)
      obtain ⟨y0, y1⟩ := zigzag_mem Real.two_pi_pos one_lt_two_pi (4 * π * t)
      have e1 : |x - y| < 2 * π := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      rw [← mul_sub, abs_mul, abs_of_nonneg ha.1]
      nlinarith [abs_nonneg (x - y), ha.2]
    rw [hd] at hb
    have hmn : m = n' := by linarith [eq_zero_of_abs_mul_lt Real.two_pi_pos hb]
    refine ⟨-m, mul_left_cancel₀ (a := 4 * π) (by positivity) ?_⟩
    push_cast
    rw [← hmn] at hn'
    linarith
  · intro h0
    have hd : HasDerivAt (diagonal e a) (deriv (diagonal e a) t) t :=
      (((contDiff_diagonal e).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        t).hasDerivAt
    rw [h0] at hd
    have h1 : HasDerivAt (fun u => (diagonal e a u).1) 0 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have h2 : HasDerivAt (fun u => e * (diagonal e a u).2) 0 t := by
      simpa using ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_mul e
    have h3 : HasDerivAt (fun u : ℝ => 4 * π * u) (4 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * π)
    have h4 : (fun u => (diagonal e a u).1 + e * (diagonal e a u).2) = fun u => 4 * π * u :=
      funext fun u => by simp only [diagonal, ← mul_assoc, hee]; ring
    have h5 := h1.fun_add h2
    rw [h4] at h5
    have := h5.unique h3
    nlinarith [Real.pi_pos]

/-- The window along the axes centred at `c`. -/
def axisWindow (c : ℝ × ℝ) : Window where
  centre := c
  fstEdge := (modelScale, 0)
  sndEdge := (0, modelScale)
  det_pos := by norm_num [modelScale]
  small_fst := by norm_num [modelScale]
  small_snd := by norm_num [modelScale]

lemma axisWindow_angles (c : ℝ × ℝ) (x y : ℝ) :
    (axisWindow c).angles x y = (c.1 + x * modelScale, c.2 + y * modelScale) := by
  ext <;> simp [Window.angles, axisWindow]

/-- The window at the crossing of the two axes. -/
abbrev originWindow : Window := axisWindow 0

lemma originWindow_angles (x y : ℝ) :
    originWindow.angles x y = (x * modelScale, y * modelScale) := by
  simp [axisWindow_angles]

lemma mem_boxSet_originWindow {X Y z : ℝ} (m n : ℤ) (hX : |X - m * (2 * π)| < 1 / 4)
    (hY : |Y - n * (2 * π)| < 1 / 4) (hz : |z - 1 / 2| < 1 / 8) :
    ((X, Y), z) ∈ originWindow.boxSet := by
  refine ⟨!₂[(X - m * (2 * π)) / modelScale, (Y - n * (2 * π)) / modelScale, (z - 1 / 2) * 8],
    fun k => ?_, ?_, ?_⟩
  · fin_cases k <;> simp [modelScale, abs_mul] <;> linarith
  · simp only [originWindow_angles]
    refine angleMap_one_eq_iff.2 ⟨⟨m, ?_⟩, n, ?_⟩ <;> simp [modelScale]
  · simp [Window.height]

/-- The two axes at the middle height. -/
def grid : Set ((ℝ × ℝ) × ℝ) :=
  {x | ((∃ n : ℤ, x.1.2 = n * (2 * π)) ∨ ∃ m : ℤ, x.1.1 = m * (2 * π)) ∧ x.2 = 1 / 2}

lemma mem_coverSet_crossing {X Y z : ℝ} :
    ((X, Y), z) ∈ coverSet ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]
      ![crossHeight, fun _ => 1 / 2] ↔
    ((∃ n : ℤ, Y = n * (2 * π)) ∧ z = 1 / 2 + periodicBump Real.two_pi_pos X / 8) ∨
      ((∃ m : ℤ, X = m * (2 * π)) ∧ z = 1 / 2) := by
  simp only [coverSet, mem_ofPred_eq, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  refine or_congr ⟨fun ⟨t, hv, hz⟩ => ?_, fun ⟨⟨n, hn⟩, hz⟩ => ?_⟩
    ⟨fun ⟨t, hv, hz⟩ => ?_, fun ⟨⟨m, hm⟩, hz⟩ => ?_⟩
  · obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 hv
    refine ⟨⟨n, by simpa using hn⟩, hz.trans ?_⟩
    simp only at hm
    rw [crossHeight, hm, (periodic_periodicBump Real.two_pi_pos).int_mul m]
  · refine ⟨X / (2 * π), angleMap_one_eq_iff.2 ⟨⟨0, ?_⟩, n, by simp [hn]⟩, hz.trans ?_⟩
    · simp; field_simp
    · rw [crossHeight, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · obtain ⟨⟨m, hm⟩, -⟩ := angleMap_one_eq_iff.1 hv
    exact ⟨⟨m, by simpa using hm⟩, hz⟩
  · refine ⟨Y / (2 * π), angleMap_one_eq_iff.2 ⟨⟨m, by simp [hm]⟩, 0, ?_⟩, hz⟩
    simp; field_simp

/-- The points of a zigzag around the diagonal of slope `1`. -/
def IsOnDiagonal (X Y : ℝ) : Prop :=
  ∃ j : ℤ, |X - Y - j * (4 * π)| = zigzag Real.two_pi_pos (X + Y)

lemma mem_coverSet_diagonal {e : ℝ} (he : e = 1 ∨ e = -1) {X Y z : ℝ} :
    ((X, Y), z) ∈ coverSet (n := 1) (fun _ => diagonal e 1) (fun _ _ => 1 / 2) ↔
      IsOnDiagonal X (e * Y) ∧ z = 1 / 2 := by
  have hmul : ∀ a b : ℝ, (∃ n : ℤ, a = e * b + n * (2 * π)) ↔ ∃ n : ℤ, e * a = b + n * (2 * π) := by
    intro a b
    rcases he with rfl | rfl
    · simp
    · constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨-n, by push_cast; linarith⟩
  simp only [coverSet, mem_ofPred_eq, Fin.exists_fin_one, angleMap_one_eq_iff, diagonal, one_mul,
    hmul, IsOnDiagonal]
  generalize e * Y = Y
  have hp := periodic_zigzag Real.two_pi_pos
  constructor
  · rintro ⟨t, ⟨⟨m, hm⟩, n, hn⟩, hz⟩
    refine ⟨?_, hz⟩
    set s := 4 * π * t
    have hs : X + Y = s + ((m + n : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    have hpos := (zigzag_mem Real.two_pi_pos one_lt_two_pi s)
    obtain ⟨l, hl | hl⟩ := Int.even_or_odd' (m + n)
    · refine ⟨l - n, ?_⟩
      have hlR : (m : ℝ) + n = 2 * l := by exact_mod_cast hl
      rw [show zigzag Real.two_pi_pos (X + Y) = zigzag Real.two_pi_pos s by
        rw [hs, hl, ← hp.int_mul l s]; push_cast; ring_nf]
      rw [show X - Y - ((l - n : ℤ) : ℝ) * (4 * π) = zigzag Real.two_pi_pos s by
        push_cast
        linear_combination hm - hn + (2 * π) * hlR]
      exact abs_of_pos hpos.1
    · refine ⟨l + 1 - n, ?_⟩
      have hlR : (m : ℝ) + n = 2 * l + 1 := by exact_mod_cast hl
      rw [show zigzag Real.two_pi_pos (X + Y) = 2 * π - zigzag Real.two_pi_pos s by
        rw [hs, hl, show s + ((2 * l + 1 : ℤ) : ℝ) * (2 * π) =
          s + 2 * π + (l : ℤ) * (2 * (2 * π)) by push_cast; ring, hp.int_mul l _,
          zigzag_add_half _ one_lt_two_pi]]
      rw [show X - Y - ((l + 1 - n : ℤ) : ℝ) * (4 * π) = -(2 * π - zigzag Real.two_pi_pos s) by
        push_cast
        linear_combination hm - hn + (2 * π) * hlR]
      rw [abs_neg, abs_of_pos]
      linarith [hpos.2]
  · rintro ⟨⟨j, hj⟩, hz⟩
    have hpos := (zigzag_mem Real.two_pi_pos one_lt_two_pi (X + Y))
    rcases (abs_eq hpos.1.le).1 hj with h | h
    · refine ⟨(X + Y) / (4 * π), ⟨⟨j, ?_⟩, -j, ?_⟩, hz⟩ <;>
        rw [mul_div_cancel₀ _ (show 4 * π ≠ 0 by positivity)] <;> push_cast <;> linarith
    · refine ⟨(X + Y + 2 * π) / (4 * π), ⟨⟨j - 1, ?_⟩, -j, ?_⟩, hz⟩ <;>
        rw [mul_div_cancel₀ _ (show 4 * π ≠ 0 by positivity),
          zigzag_add_half _ one_lt_two_pi] <;> push_cast <;> linarith

lemma isOnDiagonal_outside {X Y z : ℝ} (hz : z = 1 / 2) (hb : ((X, Y), z) ∉ originWindow.boxSet) :
    IsOnDiagonal X Y ↔ ((∃ n : ℤ, Y = n * (2 * π)) ∨ ∃ m : ℤ, X = m * (2 * π)) := by
  by_cases hs : ∃ k : ℤ, |X + Y - k * (2 * π)| < 1 / 8
  · obtain ⟨k, hk⟩ := hs
    refine iff_of_false (fun ⟨j, hj⟩ => ?_) ?_
    · obtain ⟨l, hl⟩ := zigzag_near Real.two_pi_pos one_lt_two_pi hk
      obtain ⟨hk1, hk2⟩ := abs_lt.1 hk
      obtain ⟨hl1, hl2⟩ := abs_lt.1 hl
      rcases (abs_eq (zigzag_mem Real.two_pi_pos one_lt_two_pi (X + Y)).1.le).1 hj with h | h
      · refine hb (mem_boxSet_originWindow (k + l + j) (-l - j) (abs_lt.2 ?_) (abs_lt.2 ?_)
          (by norm_num [hz])) <;> push_cast <;> constructor <;> linarith
      · refine hb (mem_boxSet_originWindow (j - l) (k + l - j) (abs_lt.2 ?_) (abs_lt.2 ?_)
          (by norm_num [hz])) <;> push_cast <;> constructor <;> linarith
    · obtain ⟨hk1, hk2⟩ := abs_lt.1 hk
      rintro (⟨n, hn⟩ | ⟨m, hm⟩)
      · refine hb (mem_boxSet_originWindow (k - n) n (abs_lt.2 ?_) ?_ (by norm_num [hz]))
        · push_cast; constructor <;> linarith
        · simp [hn]
      · refine hb (mem_boxSet_originWindow m (k - m) ?_ (abs_lt.2 ?_) (by norm_num [hz]))
        · simp [hm]
        · push_cast; constructor <;> linarith
  · push Not at hs
    obtain ⟨i, hi⟩ := zigzag_far Real.two_pi_pos one_lt_two_pi hs
    simp only [IsOnDiagonal, hi, abs_eq_abs]
    constructor
    · rintro ⟨j, h | h⟩
      · exact .inl ⟨i - j, by push_cast; linarith⟩
      · exact .inr ⟨i + j, by push_cast; linarith⟩
    · rintro (⟨n, hn⟩ | ⟨m, hm⟩)
      · exact ⟨i - n, .inl (by push_cast; linarith)⟩
      · exact ⟨m - i, .inr (by push_cast; linarith)⟩

lemma isOnDiagonal_box {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    IsOnDiagonal (x * modelScale) (y * modelScale) ↔ x * y = -bend ((x + y) ^ 2) := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  have hs : |x * modelScale + y * modelScale| < 1 / 2 := by
    rw [modelScale, abs_lt]; constructor <;> linarith
  have hc : cornerDist (x * modelScale + y * modelScale) < 1 / 2 := by
    rcases lt_or_ge |x * modelScale + y * modelScale| (1 / 8) with h | h
    · linarith [cornerDist_le h]
    · rw [cornerDist_eq_abs h]; exact hs
  have hiff : IsOnDiagonal (x * modelScale) (y * modelScale) ↔
      |x * modelScale - y * modelScale| = cornerDist (x * modelScale + y * modelScale) := by
    simp only [IsOnDiagonal, zigzag_eq_of_mem Real.two_pi_pos
      (hs.le.trans (by linarith [one_lt_two_pi]) :
        |x * modelScale + y * modelScale| ≤ 2 * π / 2)]
    refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨0, by simpa using h⟩⟩
    have hlt : |(j : ℝ) * (4 * π)| < 4 * π := by
      have h1 : |x * modelScale - y * modelScale| < 1 / 2 := by
        rw [modelScale, abs_lt]; constructor <;> linarith
      have h2 := abs_sub_abs_le_abs_sub ((j : ℝ) * (4 * π)) (x * modelScale - y * modelScale)
      rw [abs_sub_comm ((j : ℝ) * (4 * π)) _, hj] at h2
      linarith [one_lt_two_pi]
    rw [eq_zero_of_abs_mul_lt (by positivity) hlt] at hj
    simpa using hj
  rw [hiff, abs_eq_cornerDist_iff]
  have e1 : ((x * modelScale + y * modelScale + (x * modelScale - y * modelScale)) / 2 /
      modelScale) = x := by unfold modelScale; ring
  have e2 : ((x * modelScale + y * modelScale - (x * modelScale - y * modelScale)) / 2 /
      modelScale) = y := by unfold modelScale; ring
  have e3 : (x * modelScale + y * modelScale) / modelScale = x + y := by unfold modelScale; ring
  rw [e1, e2, e3]

lemma height_eq_half_iff (z : ℝ) : Window.height z = 1 / 2 ↔ z = 0 := by
  simp [Window.height]

/-- Inside the window at the origin the crossing diagram and the two zigzags are the three models;
outside they are the two axes at the middle height. -/
lemma coverSet_oneCrossing :
    (∀ p ∈ modelBox,
      ((originWindow.angles (p 0) (p 1), Window.height (p 2)) ∈ coverSet
          ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)] ![crossHeight, fun _ => 1 / 2] ↔
        p ∈ crossingModel) ∧
      ((originWindow.angles (p 0) (p 1), Window.height (p 2)) ∈
          coverSet (n := 1) (fun _ => diagonal 1 1) (fun _ _ => 1 / 2) ↔ p ∈ smoothingModelA) ∧
      ((originWindow.angles (p 0) (p 1), Window.height (p 2)) ∈
          coverSet (n := 1) (fun _ => diagonal (-1) 1) (fun _ _ => 1 / 2) ↔ p ∈ smoothingModelB)) ∧
    ∀ v, ∀ z ∈ Ioo (0 : ℝ) 1, (v, z) ∉ originWindow.boxSet →
      ((v, z) ∈ coverSet ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]
          ![crossHeight, fun _ => 1 / 2] ↔ (v, z) ∈ grid) ∧
      ((v, z) ∈ coverSet (n := 1) (fun _ => diagonal 1 1) (fun _ _ => 1 / 2) ↔ (v, z) ∈ grid) ∧
      ((v, z) ∈ coverSet (n := 1) (fun _ => diagonal (-1) 1) (fun _ _ => 1 / 2) ↔
        (v, z) ∈ grid) := by
  refine ⟨fun p hp => ?_, fun ⟨X, Y⟩ z hz hb => ?_⟩
  · have h0 : |p 0| < 1 := hp 0
    have h1 : |p 1| < 1 := hp 1
    rw [originWindow_angles, mem_coverSet_crossing, mem_coverSet_diagonal (.inl rfl),
      mem_coverSet_diagonal (.inr rfl), one_mul, height_eq_half_iff]
    have hzero : ∀ {c : ℝ}, |c| < 1 → ((∃ n : ℤ, c * modelScale = n * (2 * π)) ↔ c = 0) := by
      refine fun {c} hc => ⟨fun ⟨n, hn⟩ => ?_, fun hc' => ⟨0, by simp [hc']⟩⟩
      have hlt : |(n : ℝ) * (2 * π)| < 2 * π := by
        rw [← hn, abs_mul, show |modelScale| = 1 / 4 by norm_num [modelScale]]
        linarith [one_lt_two_pi]
      rw [eq_zero_of_abs_mul_lt Real.two_pi_pos hlt] at hn
      simpa [modelScale] using hn
    have hb : periodicBump Real.two_pi_pos (p 0 * modelScale) = bend (p 0 ^ 2) := by
      rw [periodicBump_eq_of_abs]
      · congr 2; unfold modelScale; ring
      · rw [abs_mul, show |modelScale| = 1 / 4 by norm_num [modelScale]]
        linarith [one_lt_two_pi]
    refine ⟨?_, ?_, ?_⟩
    · rw [hzero h0, hzero h1, hb, crossingModel, mem_union, mem_ofPred_eq, mem_ofPred_eq]
      refine or_congr (and_congr_right' ?_) Iff.rfl
      simp only [Window.height]
      constructor <;> intro h <;> linarith
    · rw [isOnDiagonal_box h0 h1]; rfl
    · rw [show -1 * (p 1 * modelScale) = -p 1 * modelScale by ring,
        isOnDiagonal_box h0 (by rwa [abs_neg]), mul_neg, neg_inj, ← sub_eq_add_neg]
      rfl
  · have hsymm : ∀ e : ℝ, e = 1 ∨ e = -1 → (((X, e * Y), z) ∈ originWindow.boxSet →
        ((X, Y), z) ∈ originWindow.boxSet) := by
      rintro e he ⟨p, hp, hv, hzp⟩
      obtain ⟨⟨m, hm⟩, n, hn⟩ := angleMap_one_eq_iff.1 hv
      simp only [originWindow_angles] at hm hn
      refine ⟨!₂[p 0, e * p 1, p 2], fun k => ?_, angleMap_one_eq_iff.2 ⟨⟨m, ?_⟩, ?_⟩, hzp⟩
      · have := hp k
        rcases he with rfl | rfl <;> fin_cases k <;> simpa using this
      · simpa [originWindow_angles] using hm
      · rcases he with rfl | rfl
        · exact ⟨n, by simpa [originWindow_angles] using hn⟩
        · exact ⟨-n, by simp [originWindow_angles] at hn ⊢; linarith⟩
    have hdiag : ∀ e : ℝ, e = 1 ∨ e = -1 →
        (IsOnDiagonal X (e * Y) ∧ z = 1 / 2 ↔ ((X, Y), z) ∈ grid) := by
      intro e he
      refine and_congr_left fun hz2 => (isOnDiagonal_outside hz2 (hb ∘ hsymm e he)).trans ?_
      refine or_congr ?_ Iff.rfl
      rcases he with rfl | rfl
      · simp
      · constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨-n, by push_cast; linarith⟩
    refine ⟨mem_coverSet_crossing.trans ?_, (mem_coverSet_diagonal (.inl rfl)).trans
        (hdiag 1 (.inl rfl)),
      (mem_coverSet_diagonal (.inr rfl)).trans (hdiag (-1) (.inr rfl))⟩
    simp only [grid, mem_ofPred_eq, or_and_right]
    refine or_congr (and_congr_right fun ⟨n, hn⟩ => ?_) Iff.rfl
    suffices hflat : z = 1 / 2 + periodicBump Real.two_pi_pos X / 8 ∨ z = 1 / 2 →
        periodicBump Real.two_pi_pos X = 0 by
      constructor <;> intro hz'
      · simpa [hflat (.inl hz')] using hz'
      · simp [hflat (.inr hz'), hz']
    intro hz'
    refine periodicBump_eq_zero Real.two_pi_pos fun k => ?_
    by_contra hc
    push Not at hc
    refine hb (mem_boxSet_originWindow (-k) n ?_ (by simp [hn]) ?_)
    · push_cast; rw [neg_mul, sub_neg_eq_add]; linarith
    · have := periodicBump_nonneg Real.two_pi_pos X
      have := periodicBump_le Real.two_pi_pos X
      rcases hz' with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith

/-- In the window at the origin the crossing diagram and the two zigzags are the crossing and its
smoothings. -/
lemma agreesWith_oneCrossing
    (h : IsAngleLink ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]
      ![crossHeight, fun _ => 1 / 2])
    (hA : IsAngleLink (n := 1) (fun _ => diagonal 1 1) fun _ _ => 1 / 2)
    (hB : IsAngleLink (n := 1) (fun _ => diagonal (-1) 1) fun _ _ => 1 / 2) :
    ∃ K, AgreesWith originWindow.chart K crossingModel (angleLink (1 / 8) (by norm_num) h) ∧
      AgreesWith originWindow.chart K smoothingModelA (angleLink (1 / 8) (by norm_num) hA) ∧
      AgreesWith originWindow.chart K smoothingModelB (angleLink (1 / 8) (by norm_num) hB) := by
  obtain ⟨hin, hout⟩ := coverSet_oneCrossing
  exact ⟨_, Window.agreesWith_angleLink h (fun p hp => (hin p hp).1)
      fun v z hz hb => (hout v z hz hb).1,
    Window.agreesWith_angleLink hA (fun p hp => (hin p hp).2.1)
      fun v z hz hb => (hout v z hz hb).2.1,
    Window.agreesWith_angleLink hB (fun p hp => (hin p hp).2.2)
      fun v z hz hb => (hout v z hz hb).2.2⟩

lemma isKauffmanTriple_oneCrossing
    (h : IsAngleLink ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]
      ![crossHeight, fun _ => 1 / 2])
    (hA : IsAngleLink (n := 1) (fun _ => diagonal 1 1) fun _ _ => 1 / 2)
    (hB : IsAngleLink (n := 1) (fun _ => diagonal (-1) 1) fun _ _ => 1 / 2) :
    IsKauffmanTriple (thickeningOrientation orientation) (angleLink (1 / 8) (by norm_num) h)
      (angleLink (1 / 8) (by norm_num) hA) (angleLink (1 / 8) (by norm_num) hB) :=
  let ⟨K, hK⟩ := agreesWith_oneCrossing h hA hB
  ⟨_, K, originWindow.isPositiveEmbedding_chart, hK⟩

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The longitude times the meridian. -/
theorem longitude_mul_meridian :
    SkeinAlgebra.mk orientation R A (curve 1 1 0 isCoprime_one_left).flatLift *
        SkeinAlgebra.mk orientation R A (curve 1 0 1 isCoprime_one_right).flatLift =
      (A : R) • SkeinAlgebra.mk orientation R A (curve 1 1 1 isCoprime_one_left).flatLift +
        (↑A⁻¹ : R) •
          SkeinAlgebra.mk orientation R A (curve 1 1 (-1) isCoprime_one_left).flatLift := by
  have h : IsAngleLink ![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)]
      ![crossHeight, fun _ => 1 / 2] := by
    convert isAngleLink_crossing (u := 1) (by norm_num) using 2 <;> funext t <;> simp
  have hA := isAngleLink_diagonal (e := 1) (a := 1) (.inl rfl) (by norm_num)
  have hB := isAngleLink_diagonal (e := -1) (a := 1) (.inr rfl) (by norm_num)
  have hstack : ((curve 1 1 0 isCoprime_one_left).flatLift.stack
      (curve 1 0 1 isCoprime_one_right).flatLift).IsIsotopic
        (angleLink (1 / 8) (by norm_num) h) := by
    refine .trans _ (angleLink (1 / 2) (by norm_num) (isAngleLink_crossing (u := 0) (by norm_num)))
      _ (FramedLink.isIsotopic_of_support_eq ?_) ?_
    · rw [flatLift_curve, flatLift_curve, support_stack_angleLink, support_angleLink]
      ext x
      simp only [mem_union, mem_range, mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num [mul_comm]
    · refine isIsotopic_angleLink (fun u => (1 - u) / 2 + u / 8)
        ![fun p => (2 * π * p.2, 0), fun p => (0, 2 * π * p.2)]
        ![fun p => (1 - p.1) * (3 / 4) + p.1 * crossHeight p.2, fun p => (1 - p.1) / 4 + p.1 / 2]
        (by fun_prop) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
        (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu => ?_) ⟨by norm_num, ?_⟩ ⟨by norm_num, ?_⟩
      · exact (contDiff_const.mul contDiff_snd).prodMk contDiff_const
      · exact contDiff_const.prodMk (contDiff_const.mul contDiff_snd)
      · exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
          (contDiff_fst.mul (contDiff_crossHeight.comp contDiff_snd))
      · exact ((contDiff_const.sub contDiff_fst).div_const 4).add (contDiff_fst.div_const 2)
      · convert isAngleLink_crossing hu using 1 <;>
          exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      · exact Fin.forall_fin_two.2 ⟨fun t => ⟨rfl, rfl⟩, fun t => ⟨rfl, rfl⟩⟩
      · exact Fin.forall_fin_two.2 ⟨fun t => ⟨rfl, by simp⟩, fun t => ⟨rfl, by simp⟩⟩
  have hline : ∀ (e : ℤ) (he : IsCoprime 1 e) (d : ℝ) (he' : d = 1 ∨ d = -1), d = e →
      (angleLink (1 / 8) (by norm_num)
        (isAngleLink_diagonal (e := d) (a := 1) he' (by norm_num))).IsIsotopic
        (curve 1 1 e he).flatLift := fun e he d he' hd => by
    subst hd
    rw [flatLift_curve]
    refine isIsotopic_angleLink (fun u => (1 - u) / 8 + u)
      (fun _ p => diagonal e (1 - p.1) p.2) (fun _ _ => 1 / 2) (by fun_prop)
      (fun _ => (contDiff_diagonal e).comp
        ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
      (fun _ => contDiff_const) (fun u hu => by nlinarith [hu.1, hu.2])
      (fun u hu => isAngleLink_diagonal (a := 1 - u) he' ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      ⟨by norm_num, fun i t => ⟨by simp, rfl⟩⟩ ⟨by norm_num, fun i t => ⟨?_, rfl⟩⟩
    refine congrArg (angleMap 1) ?_
    simp [diagonal, Prod.ext_iff]
    constructor <;> ring
  rw [SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ hstack]
  refine (SkeinModule.mk_kauffmanTriple (isKauffmanTriple_oneCrossing h hA hB)).trans ?_
  have e1 := SkeinAlgebra.mk_eq_of_isIsotopic orientation R A
    (hline 1 isCoprime_one_left 1 (.inl rfl) (by norm_num))
  have e2 := SkeinAlgebra.mk_eq_of_isIsotopic orientation R A
    (hline (-1) isCoprime_one_left (-1) (.inr rfl) (by norm_num))
  rw [← e1, ← e2]
  rfl

end Canon.Skein.Torus
