import Canon.Other.Proofs.Lemmas.Skein.BandModel.PlaneChart
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Vertex
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Crossings
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ports of a square and chords between them

In the chart of a square the band at a side `k` crosses the circle of radius `3/4` in a short arc,
and a strand at height `y` across the side meets it in a port. The ports lie on the circle in the
order of the side and then of `y`, so two straight chords between ports meet only if their ends
interleave.
-/

noncomputable section

open Set Real
open scoped RealInnerProductSpace ContDiff

namespace Canon.Skein.BandModel

/-- The first coordinate of the point at height `y` of the right arc of the circle of radius
`3/4`. -/
def circleWidth (y : ℝ) : ℝ := √(9 / 16 - y ^ 2)

/-- The port at height `y` across the side `k` of a square. -/
def footPoint (k : Fin 4) (y : ℝ) : Plane := quarterTurn k !₂[circleWidth y, y]

/-- The turning angle of the port at height `y` across the side `k`. -/
def footAngle (k : Fin 4) (y : ℝ) : ℝ := (k : ℕ) * (π / 2) + arcsin (4 / 3 * y)

/-- A quarter turn is linear. -/
lemma quarterTurn_add_smul (k : Fin 4) (p q : Plane) (c : ℝ) :
    quarterTurn k (p + c • q) = quarterTurn k p + c • quarterTurn k q := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [quarterTurn] <;> ring

/-- A quarter turn keeps inner products. -/
lemma inner_quarterTurn (k : Fin 4) (p q : Plane) :
    ⟪quarterTurn k p, quarterTurn k q⟫ = ⟪p, q⟫ := by
  fin_cases k <;> simp [quarterTurn, PiLp.inner_apply, Fin.sum_univ_two] <;> ring

/-- A quarter turn keeps lengths. -/
lemma norm_quarterTurn (k : Fin 4) (p : Plane) : ‖quarterTurn k p‖ = ‖p‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_quarterTurn]

variable {k : Fin 4} {y : ℝ}

/-- The square of the width. -/
lemma circleWidth_sq (hy : |y| ≤ 1 / 4) : circleWidth y ^ 2 = 9 / 16 - y ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_abs y, abs_nonneg y])

/-- Ports lie well to the right of the middle. -/
lemma circleWidth_mem (hy : |y| ≤ 1 / 4) : 7 / 10 ≤ circleWidth y ∧ circleWidth y ≤ 3 / 4 :=
  ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_abs y, abs_nonneg y]),
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg y]⟩⟩

/-- The width depends smoothly on the height. -/
lemma contDiffAt_circleWidth (hy : |y| ≤ 1 / 4) : ContDiffAt ℝ ∞ circleWidth y :=
  (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
    (show (9 / 16 : ℝ) - y ^ 2 ≠ 0 by nlinarith [sq_abs y, abs_nonneg y])

/-- A port lies on the circle of radius `3/4`. -/
lemma norm_footPoint (hy : |y| ≤ 1 / 4) : ‖footPoint k y‖ = 3 / 4 := by
  have h1 := circleWidth_sq hy
  have h : ‖footPoint k y‖ ^ 2 = (3 / 4) ^ 2 := by
    rw [footPoint, norm_quarterTurn, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    linarith
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h

/-- The outward direction of the side has positive product with its ports. -/
lemma inner_footPoint_sideVec (hy : |y| ≤ 1 / 4) : 0 < ⟪footPoint k y, sideVec k⟫ := by
  rw [footPoint, sideVec, inner_quarterTurn]
  simp [PiLp.inner_apply, axisVec]
  linarith [(circleWidth_mem hy).1]

/-- The outward direction is a unit vector. -/
lemma norm_sideVec (k : Fin 4) : ‖sideVec k‖ = 1 := by
  rw [sideVec, norm_quarterTurn]; simp [axisVec]

/-- A port in polar form. -/
lemma footPoint_eq (hy : |y| ≤ 1 / 4) :
    footPoint k y = (3 / 4 : ℝ) • (!₂[cos (footAngle k y), sin (footAngle k y)] : Plane) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  have hs : sin (arcsin (4 / 3 * y)) = 4 / 3 * y := sin_arcsin (by linarith) (by linarith)
  have hc : cos (arcsin (4 / 3 * y)) = 4 / 3 * circleWidth y := by
    rw [cos_arcsin, circleWidth, show (1 - (4 / 3 * y) ^ 2 : ℝ) = (4 / 3) ^ 2 * (9 / 16 - y ^ 2) by
      ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  fin_cases k
  · ext i; fin_cases i <;> simp [footPoint, quarterTurn, footAngle, hs, hc] <;> ring
  · ext i; fin_cases i <;>
      simp [footPoint, quarterTurn, footAngle, cos_add, sin_add, hs, hc] <;> ring
  · ext i; fin_cases i <;>
      simp [footPoint, quarterTurn, footAngle, show (2 : ℝ) * (π / 2) = π by ring, cos_add,
        sin_add, hs, hc] <;> ring
  · ext i; fin_cases i <;>
      simp [footPoint, quarterTurn, footAngle, show (3 : ℝ) * (π / 2) = π + π / 2 by ring,
        cos_add, sin_add, hs, hc] <;> ring

/-- The angles of the ports of one square increase with the side and then with the height, within
one turn. -/
lemma footAngle_lt {k k' : Fin 4} {y y' : ℝ} (hy : |y| ≤ 1 / 4) (hy' : |y'| ≤ 1 / 4)
    (h : k < k' ∨ k = k' ∧ y < y') :
    footAngle k y < footAngle k' y' ∧ footAngle k' y' < footAngle k y + 2 * π := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  obtain ⟨h₃, h₄⟩ := abs_le.1 hy'
  have hπ := pi_pos
  have key : ∀ t, |t| ≤ 1 / 4 → |arcsin (4 / 3 * t)| < π / 4 := by
    intro t ht
    obtain ⟨t₁, t₂⟩ := abs_le.1 ht
    have hsin : (1 / 2 : ℝ) < sin (π / 4) := by
      rw [sin_pi_div_four]
      have : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    refine abs_lt.2 ⟨(lt_arcsin_iff_sin_lt' ?_).2 ?_, (arcsin_lt_iff_lt_sin' ?_).2 ?_⟩
    · exact ⟨by linarith, by linarith⟩
    · rw [sin_neg]; linarith
    · exact ⟨by linarith, by linarith⟩
    · linarith
  obtain ⟨a₁, a₂⟩ := abs_lt.1 (key y hy)
  obtain ⟨b₁, b₂⟩ := abs_lt.1 (key y' hy')
  have hk : (k' : ℕ) ≤ 3 := Nat.lt_succ_iff.1 k'.isLt
  have hk' : ((k' : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases h with h | ⟨rfl, h⟩
  · have hle : ((k : ℕ) : ℝ) + 1 ≤ ((k' : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 h
    have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ π / 2)
    have := mul_le_mul_of_nonneg_right hk' (by positivity : (0 : ℝ) ≤ π / 2)
    have := mul_nonneg hk0 (by positivity : (0 : ℝ) ≤ π / 2)
    simp only [footAngle]
    constructor <;> linarith
  · have := strictMonoOn_arcsin (show 4 / 3 * y ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (show 4 / 3 * y' ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩) (by linarith)
    simp only [footAngle]
    constructor <;> linarith

/-- Three points on a circle in increasing order of angle span a positive area. -/
lemma area_circle_pos {r a b c : ℝ} (hr : r ≠ 0) (hab : a < b) (hbc : b < c)
    (hca : c < a + 2 * π) :
    0 < area (r • (!₂[cos b, sin b] : Plane) - r • !₂[cos a, sin a])
      (r • (!₂[cos c, sin c] : Plane) - r • !₂[cos a, sin a]) := by
  have key : ∀ A B : ℝ, sin (2 * A) + sin (2 * B) - sin (2 * A + 2 * B) =
      4 * sin A * sin B * sin (A + B) := fun A B => by
    rw [sin_add, sin_add, sin_two_mul, sin_two_mul, cos_two_mul, cos_two_mul]
    linear_combination (-4 * sin A * cos A) * sin_sq_add_cos_sq B +
      (-4 * sin B * cos B) * sin_sq_add_cos_sq A
  have e : area (r • (!₂[cos b, sin b] : Plane) - r • !₂[cos a, sin a])
      (r • (!₂[cos c, sin c] : Plane) - r • !₂[cos a, sin a]) =
      r ^ 2 * (4 * sin ((b - a) / 2) * sin ((c - b) / 2) * sin ((c - a) / 2)) := by
    have := key ((b - a) / 2) ((c - b) / 2)
    rw [show (b - a) / 2 + (c - b) / 2 = (c - a) / 2 by ring,
      show 2 * ((b - a) / 2) + 2 * ((c - b) / 2) = c - a by ring,
      show 2 * ((b - a) / 2) = b - a by ring, show 2 * ((c - b) / 2) = c - b by ring] at this
    rw [← this, sin_sub, sin_sub, sin_sub]
    simp [area]
    ring
  rw [e]
  have h₁ := sin_pos_of_pos_of_lt_pi (x := (b - a) / 2) (by linarith) (by linarith)
  have h₂ := sin_pos_of_pos_of_lt_pi (x := (c - b) / 2) (by linarith) (by linarith)
  have h₃ := sin_pos_of_pos_of_lt_pi (x := (c - a) / 2) (by linarith) (by linarith)
  have := sq_pos_of_ne_zero hr
  positivity

/-- Straight segments between ports that meet inside have interleaved ends, for any linear order of
the ports in which three increasing ports span a positive area. -/
theorem crosses_of_segments_meet {α : Type*} [LinearOrder α] {P : α → Plane} {a b c d : α}
    (hP : ∀ u ∈ ({a, b, c, d} : Set α), ∀ v ∈ ({a, b, c, d} : Set α),
      ∀ w ∈ ({a, b, c, d} : Set α), u < v → v < w → 0 < area (P v - P u) (P w - P u))
    (hne : [a, c, b, d].Nodup) {s t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : P a + s • (P c - P a) = P b + t • (P d - P b)) :
    ChordCalculus.Crosses (a, c) (b, d) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hne
  set A : α → ℝ := fun q => area (P c - P a) (P q - P a)
  have hzero : (1 - t) * A b + t * A d = 0 := by
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp at h0 h1
    simp only [A, area, PiLp.sub_apply]
    linear_combination (P c 1 - P a 1) * h0 - (P c 0 - P a 0) * h1
  -- the side of the line through the chord is decided by the order
  have hside : ∀ q ∈ ({a, b, c, d} : Set α), q ≠ a → q ≠ c →
      (a < c → if a < q ∧ q < c then A q < 0 else 0 < A q) ∧
      (c < a → if c < q ∧ q < a then 0 < A q else A q < 0) := by
    intro q hq hqa hqc
    have perm : ∀ u v w : α, area (P w - P u) (P v - P u) = -area (P v - P u) (P w - P u) ∧
        area (P w - P v) (P u - P v) = area (P v - P u) (P w - P u) ∧
        area (P u - P w) (P v - P w) = area (P v - P u) (P w - P u) := by
      intro u v w
      simp only [area, PiLp.sub_apply]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    have ma : a ∈ ({a, b, c, d} : Set α) := by simp
    have mc : c ∈ ({a, b, c, d} : Set α) := by simp
    constructor <;> intro hac
    · split_ifs with hb
      · have := hP a ma q hq c mc hb.1 hb.2
        have := (perm a q c).1
        simp only [A]; linarith
      · rcases lt_or_gt_of_ne hqa with h' | h'
        · have := hP q hq a ma c mc h' hac
          have := (perm q a c).2.1
          simp only [A]; linarith
        · have := hP a ma c mc q hq hac (lt_of_le_of_ne (not_lt.1 fun h => hb ⟨h', h⟩) hqc.symm)
          exact this
    · split_ifs with hb
      · have := hP c mc q hq a ma hb.1 hb.2
        have := (perm c q a).2.2
        have := (perm a c q).1
        simp only [A]; linarith
      · rcases lt_or_gt_of_ne hqc with h' | h'
        · have := hP q hq c mc a ma h' hac
          have := (perm q c a).2.2
          have := (perm a q c).1
          simp only [A]; linarith
        · have := hP c mc a ma q hq hac (lt_of_le_of_ne (not_lt.1 fun h => hb ⟨h', h⟩) hqa.symm)
          have := (perm c a q).2.1
          have := (perm a c q).1
          simp only [A]; linarith
  obtain ⟨ht0, ht1⟩ := ht
  have hb := hside b (by simp) (Ne.symm hne.1.2.1) (Ne.symm hne.2.1.1)
  have hd := hside d (by simp) (Ne.symm hne.1.2.2) (Ne.symm hne.2.1.2)
  simp only [ChordCalculus.Crosses, ChordCalculus.Between]
  intro hiff
  rcases lt_or_gt_of_ne hne.1.1 with hac | hac
  · have h₁ := hb.1 hac
    have h₂ := hd.1 hac
    have e : (a < b ∧ b < c) ↔ (a < d ∧ d < c) := by
      constructor
      · exact fun h => (hiff.1 (.inl h)).elim id fun h' => absurd hac (h'.1.trans h'.2).not_gt
      · exact fun h => (hiff.2 (.inl h)).elim id fun h' => absurd hac (h'.1.trans h'.2).not_gt
    by_cases hbb : a < b ∧ b < c
    · rw [if_pos hbb] at h₁; rw [if_pos (e.1 hbb)] at h₂
      nlinarith
    · rw [if_neg hbb] at h₁; rw [if_neg (fun h => hbb (e.2 h))] at h₂
      nlinarith
  · have h₁ := hb.2 hac
    have h₂ := hd.2 hac
    have e : (c < b ∧ b < a) ↔ (c < d ∧ d < a) := by
      constructor
      · exact fun h => (hiff.1 (.inr h)).elim (fun h' => absurd hac (h'.1.trans h'.2).not_gt) id
      · exact fun h => (hiff.2 (.inr h)).elim (fun h' => absurd hac (h'.1.trans h'.2).not_gt) id
    by_cases hbb : c < b ∧ b < a
    · rw [if_pos hbb] at h₁; rw [if_pos (e.1 hbb)] at h₂
      nlinarith
    · rw [if_neg hbb] at h₁; rw [if_neg (fun h => hbb (e.2 h))] at h₂
      nlinarith

end Canon.Skein.BandModel
