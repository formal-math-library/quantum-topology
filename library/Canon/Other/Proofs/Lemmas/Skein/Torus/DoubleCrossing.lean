import Canon.Other.Proofs.Lemmas.Skein.Torus.OneCrossing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The diagram of two diagonals with two crossings

The diagonal of slope `1` above the diagonal of slope `-1` meets it at `(0, 0)` and `(π, π)`. The
resolutions at the first crossing are a self-crossing zigzag and its mirror image in the diagonal;
those of the zigzag at the second crossing are two vertical zigzags and a null-homotopic loop.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus

lemma one_lt_pi : 1 < π := by linarith [Real.two_le_pi]

lemma four_pi_pos : 0 < 4 * π := by positivity

lemma angleMap_eq_iff_angle {v w : ℝ × ℝ} :
    angleMap 1 v = angleMap 1 w ↔ (v.1 : Real.Angle) = w.1 ∧ (v.2 : Real.Angle) = w.2 := by
  simp only [angleMap_one_eq_iff, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine and_congr (exists_congr fun k => ?_) (exists_congr fun k => ?_) <;>
    constructor <;> intro h <;> linarith

lemma angle_eq_iff_of_lt {a b : ℝ} (h : |a - b| < 2 * π) : (a : Real.Angle) = b ↔ a = b := by
  refine ⟨fun he => ?_, fun he => congrArg _ he⟩
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he
  rw [show a - b = (k : ℝ) * (2 * π) by linarith] at h
  rw [eq_zero_of_abs_mul_lt Real.two_pi_pos h] at hk
  simpa [sub_eq_zero] using hk

lemma exists_angle_rep (Y : ℝ) : ∃ y : ℝ, (Y : Real.Angle) = y ∧ |y| ≤ π := by
  refine ⟨(Y : Real.Angle).toReal, (Real.Angle.coe_toReal _).symm, ?_⟩
  exact Real.Angle.abs_toReal_le_pi _

lemma periodicBump_eq_zero_of_abs {T : ℝ} (hT : 0 < T) {s : ℝ} (h1 : 1 / 8 ≤ |s|)
    (h2 : |s| ≤ T - 1 / 8) : periodicBump hT s = 0 := by
  refine periodicBump_eq_zero hT fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using h1
  · have h3 : T ≤ |(n : ℝ) * T| := by
      rw [abs_mul, abs_of_pos hT]
      exact le_mul_of_one_le_left hT.le (by exact_mod_cast Int.one_le_abs hn)
    have h4 := abs_sub_abs_le_abs_sub ((n : ℝ) * T) (-s)
    rw [abs_neg, sub_neg_eq_add, add_comm] at h4
    linarith

/-- The zigzag of period `4 π`, as used for the resolutions at one of the two crossings. -/
abbrev wideZigzag : ℝ → ℝ := zigzag Real.two_pi_pos

lemma wideZigzag_add_two_pi (y : ℝ) :
    (wideZigzag (y + 2 * π) : Real.Angle) = ((-wideZigzag y : ℝ) : Real.Angle) := by
  rw [wideZigzag, zigzag_add_half _ one_lt_two_pi]
  simp [Real.Angle.coe_sub]

lemma wideZigzag_eq_abs {y : ℝ} (h1 : 1 / 8 ≤ |y|) (h2 : |y| ≤ 2 * π - 1 / 8) :
    wideZigzag y = |y| := zigzag_eq_abs _ one_lt_two_pi h1 h2

lemma wideZigzag_eq_cornerDist {y : ℝ} (h : |y| ≤ π) : wideZigzag y = cornerDist y :=
  zigzag_eq_of_mem _ (by linarith)

lemma cornerDist_le_max (y : ℝ) : cornerDist y ≤ max (3 / 16) |y| := by
  rcases lt_or_ge |y| (1 / 8) with h | h
  · exact (cornerDist_le h).le.trans (le_max_left _ _)
  · exact (cornerDist_eq_abs h).le.trans (le_max_right _ _)

/-! ### The diagrams -/

/-- The two diagonals, with heights moved by `u` from those of the stack to those of the model. -/
def doubleV : Fin 2 → ℝ → ℝ × ℝ := ![fun t => (2 * π * t, 2 * π * t),
  fun t => (-(2 * π * t), 2 * π * t)]

/-- The heights of the two diagonals. -/
def doubleZ (u : ℝ) : Fin 2 → ℝ → ℝ := ![fun t =>
  (1 - u) * (3 / 4) + u * (1 / 2 + periodicBump Real.pi_pos (2 * π * t) / 8),
  fun _ => (1 - u) / 4 + u / 2]

/-- The zigzag that crosses itself over `(π, π)`. -/
def twistV : Fin 1 → ℝ → ℝ × ℝ := fun _ t => (wideZigzag (4 * π * t), 4 * π * t)

/-- The heights of the self-crossing zigzag. -/
def twistZ : Fin 1 → ℝ → ℝ := fun _ t => 1 / 2 + periodicBump four_pi_pos (4 * π * t - π) / 8

/-- Two zigzags of period `2 π` on the two sides of the meridian, scaled by `1 - u`. -/
def pairV (u : ℝ) : Fin 2 → ℝ → ℝ × ℝ :=
  ![fun t => ((1 - u) * zigzag Real.pi_pos (2 * π * t), 2 * π * t),
    fun t => (-((1 - u) * zigzag Real.pi_pos (2 * π * t)), 2 * π * t)]

/-- The heights of the two vertical zigzags. -/
def pairZ (u : ℝ) : Fin 2 → ℝ → ℝ := ![fun _ => 1 / 2 + u / 4, fun _ => 1 / 2 - u / 4]

/-- The first coordinate of the rounded square around `(π, 0)`, deformed by `u` into a circle. -/
def loopCoord (u s : ℝ) : ℝ := (1 - u) * (wideZigzag s - π) + u * (-Real.cos (s / 2) / 8)

/-- The rounded square around `(π, 0)` and its deformation into a round circle. -/
def loopV (u : ℝ) : Fin 1 → ℝ → ℝ × ℝ :=
  fun _ t => (π + loopCoord u (4 * π * t), loopCoord u (4 * π * t - π))

/-- The constant middle height. -/
def loopZ : Fin 1 → ℝ → ℝ := fun _ _ => 1 / 2

lemma mem_coverSet_double {X Y z : ℝ} :
    ((X, Y), z) ∈ coverSet doubleV (doubleZ 1) ↔
      ((X : Real.Angle) = Y ∧ z = 1 / 2 + periodicBump Real.pi_pos Y / 8) ∨
        ((X : Real.Angle) = ((-Y : ℝ) : Real.Angle) ∧ z = 1 / 2) := by
  simp only [coverSet, mem_ofPred_eq, Fin.exists_fin_two, doubleV, doubleZ, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, angleMap_eq_iff_angle, sub_self, zero_mul,
    zero_div, zero_add, one_mul]
  constructor
  · rintro (⟨t, ⟨hX, hY⟩, hz⟩ | ⟨t, ⟨hX, hY⟩, hz⟩)
    · refine .inl ⟨hX.trans hY.symm, hz.trans ?_⟩
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hY
      rw [show Y = 2 * π * t + ((2 * k : ℤ) : ℝ) * π by push_cast; linarith,
        (periodic_periodicBump Real.pi_pos).int_mul]
    · refine .inr ⟨?_, hz⟩
      rw [hX, Real.Angle.coe_neg, Real.Angle.coe_neg, hY]
  · rintro (⟨hX, hz⟩ | ⟨hX, hz⟩)
    · refine .inl ⟨Y / (2 * π), ?_⟩
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact ⟨⟨hX, rfl⟩, hz⟩
    · refine .inr ⟨Y / (2 * π), ?_⟩
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact ⟨⟨hX, rfl⟩, hz⟩

lemma mem_coverSet_twist {X Y z : ℝ} :
    ((X, Y), z) ∈ coverSet twistV twistZ ↔
      ((X : Real.Angle) = wideZigzag Y ∧ z = 1 / 2 + periodicBump four_pi_pos (Y - π) / 8) ∨
        ((X : Real.Angle) = ((-wideZigzag Y : ℝ) : Real.Angle) ∧
          z = 1 / 2 + periodicBump four_pi_pos (Y + π) / 8) := by
  simp only [coverSet, mem_ofPred_eq, Fin.exists_fin_one, twistV, twistZ, angleMap_eq_iff_angle]
  constructor
  · rintro ⟨t, ⟨hX, hY⟩, hz⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hY
    obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' k
    · have he : 4 * π * t = Y + ((-i : ℤ) : ℝ) * (4 * π) := by push_cast at hk ⊢; linarith
      refine .inl ⟨hX.trans ?_, hz.trans ?_⟩
      · rw [he, show ((-i : ℤ) : ℝ) * (4 * π) = ((-i : ℤ) : ℝ) * (2 * (2 * π)) by ring, wideZigzag,
          (periodic_zigzag _).int_mul]
      · rw [he, show Y + ((-i : ℤ) : ℝ) * (4 * π) - π = Y - π + ((-i : ℤ) : ℝ) * (4 * π) by ring,
          (periodic_periodicBump four_pi_pos).int_mul]
    · have he : 4 * π * t = Y + 2 * π + ((-i - 1 : ℤ) : ℝ) * (4 * π) := by
        push_cast at hk ⊢; linarith
      refine .inr ⟨hX.trans ?_, hz.trans ?_⟩
      · rw [he, show ((-i - 1 : ℤ) : ℝ) * (4 * π) = ((-i - 1 : ℤ) : ℝ) * (2 * (2 * π)) by ring,
          wideZigzag, (periodic_zigzag _).int_mul]
        exact wideZigzag_add_two_pi Y
      · rw [he, show Y + 2 * π + ((-i - 1 : ℤ) : ℝ) * (4 * π) - π =
          Y + π + ((-i - 1 : ℤ) : ℝ) * (4 * π) by ring,
          (periodic_periodicBump four_pi_pos).int_mul]
  · rintro (⟨hX, hz⟩ | ⟨hX, hz⟩)
    · refine ⟨Y / (4 * π), ?_⟩
      rw [mul_div_cancel₀ _ four_pi_pos.ne']
      exact ⟨⟨hX, rfl⟩, hz⟩
    · refine ⟨(Y + 2 * π) / (4 * π), ?_⟩
      rw [mul_div_cancel₀ _ four_pi_pos.ne', show Y + 2 * π - π = Y + π by ring]
      exact ⟨⟨hX.trans (wideZigzag_add_two_pi Y).symm, by simp [Real.Angle.coe_add]⟩, hz⟩

lemma mem_coverSet_pair {X Y z : ℝ} :
    ((X, Y), z) ∈ coverSet (pairV 0) (pairZ 0) ↔
      ((X : Real.Angle) = zigzag Real.pi_pos Y ∨
        (X : Real.Angle) = ((-zigzag Real.pi_pos Y : ℝ) : Real.Angle)) ∧ z = 1 / 2 := by
  simp only [coverSet, mem_ofPred_eq, Fin.exists_fin_two, pairV, pairZ, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, angleMap_eq_iff_angle, sub_zero, one_mul,
    zero_div, add_zero, or_and_right]
  have key : ∀ t : ℝ, (Y : Real.Angle) = ((2 * π * t : ℝ) : Real.Angle) →
      zigzag Real.pi_pos (2 * π * t) = zigzag Real.pi_pos Y := fun t hY => by
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hY
    rw [show Y = 2 * π * t + (k : ℤ) * (2 * π) by linarith, (periodic_zigzag _).int_mul]
  refine or_congr ?_ ?_
  all_goals
    constructor
    · rintro ⟨t, ⟨hX, hY⟩, hz⟩
      exact ⟨key t hY ▸ hX, hz⟩
    · rintro ⟨hX, hz⟩
      refine ⟨Y / (2 * π), ?_⟩
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact ⟨⟨hX, rfl⟩, hz⟩

lemma mem_coverSet_loop {X Y z : ℝ} :
    ((X, Y), z) ∈ coverSet (loopV 0) loopZ ↔
      ((∃ y : ℝ, |y| ≤ π - 1 / 8 ∧ (Y : Real.Angle) = y ∧ ((X : Real.Angle) = wideZigzag y ∨
          (X : Real.Angle) = ((-wideZigzag y : ℝ) : Real.Angle))) ∨
        ∃ e : ℝ, |e| < 1 / 8 ∧ (X : Real.Angle) = ((π + e : ℝ) : Real.Angle) ∧
          ((Y : Real.Angle) = ((π + cornerDist e : ℝ) : Real.Angle) ∨
            (Y : Real.Angle) = ((π - cornerDist e : ℝ) : Real.Angle))) ∧ z = 1 / 2 := by
  simp only [coverSet, mem_ofPred_eq, Fin.exists_fin_one, loopV, loopZ, loopCoord, sub_zero,
    one_mul, zero_mul, add_zero, add_sub_cancel, angleMap_eq_iff_angle, exists_and_right]
  refine and_congr_left fun _ => ?_
  have hp : Function.Periodic wideZigzag (4 * π) := by
    have := periodic_zigzag Real.two_pi_pos
    rwa [show 2 * (2 * π) = 4 * π by ring] at this
  have hh := fun x => zigzag_add_half Real.two_pi_pos one_lt_two_pi x
  have hπ : (π : Real.Angle) = ((-π : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_neg, Real.Angle.neg_coe_pi]
  have far : ∀ y, |y| ≤ π - 1 / 8 → wideZigzag (y + π) = π + y := fun y hy => by
    obtain ⟨h1, h2⟩ := abs_le.1 hy
    rw [wideZigzag_eq_abs] <;> rw [abs_of_pos (by linarith [one_lt_pi] : 0 < y + π)] <;>
      linarith [one_lt_pi]
  have heven := fun x => zigzag_neg Real.two_pi_pos one_lt_two_pi x
  constructor
  · rintro ⟨t, hX, hY⟩
    set τ := 4 * π * t
    obtain ⟨r, hr, n, hn⟩ : ∃ r, |r| ≤ π ∧ ∃ n : ℤ, τ = r + n * (2 * π) := by
      obtain ⟨r, hr, hr'⟩ := exists_angle_rep τ
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hr
      exact ⟨r, hr', k, by linarith⟩
    obtain ⟨e, he, hX', hY'⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        (X : Real.Angle) = ((e * wideZigzag r : ℝ) : Real.Angle) ∧
        (Y : Real.Angle) = ((e * (wideZigzag (r - π) - π) : ℝ) : Real.Angle) := by
      obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' n
      · refine ⟨1, .inl rfl, hX.trans ?_, hY.trans ?_⟩
        · rw [hn, show ((2 * i : ℤ) : ℝ) * (2 * π) = (i : ℤ) * (4 * π) by push_cast; ring,
            hp.int_mul, one_mul]
        · rw [hn, show r + ((2 * i : ℤ) : ℝ) * (2 * π) - π = r - π + (i : ℤ) * (4 * π) by
            push_cast; ring, hp.int_mul, one_mul]
      · refine ⟨-1, .inr rfl, hX.trans ?_, hY.trans ?_⟩
        · rw [hn, show r + ((2 * i + 1 : ℤ) : ℝ) * (2 * π) = r + 2 * π + (i : ℤ) * (4 * π) by
            push_cast; ring, hp.int_mul, neg_one_mul]
          exact wideZigzag_add_two_pi r
        · rw [hn, show r + ((2 * i + 1 : ℤ) : ℝ) * (2 * π) - π =
            r - π + 2 * π + (i : ℤ) * (4 * π) by push_cast; ring, hp.int_mul, wideZigzag, hh]
          congr 1; ring
    obtain ⟨h1, h2⟩ := abs_le.1 hr
    rcases le_or_gt |r| (π - 1 / 8) with hfar | hnear
    · refine .inl ⟨-e * r, ?_, hY'.trans (congrArg _ ?_), ?_⟩
      · rcases he with rfl | rfl <;> simpa using hfar
      · rw [show r - π = -(-r + π) by ring, wideZigzag, heven, ← wideZigzag,
          far (-r) (by rwa [abs_neg])]
        ring
      · rcases he with rfl | rfl
        · exact .inl (by simpa [wideZigzag, heven] using hX')
        · exact .inr (by simpa using hX')
    · refine .inr ?_
      rcases le_or_gt 0 r with h0 | h0
      · rw [abs_of_nonneg h0] at hnear
        have hd : |r - π| < 1 / 8 := by rw [abs_lt]; constructor <;> linarith
        rw [wideZigzag_eq_cornerDist (hd.le.trans (by linarith [one_lt_pi]))] at hY'
        rw [wideZigzag_eq_abs (by rw [abs_of_nonneg h0]; linarith [one_lt_pi])
          (by rw [abs_of_nonneg h0]; linarith [one_lt_pi]), abs_of_nonneg h0] at hX'
        refine ⟨e * (r - π), ?_, hX'.trans ?_, ?_⟩
        · rcases he with rfl | rfl
          · simpa using hd
          · rw [neg_one_mul, abs_neg]; exact hd
        · rcases he with rfl | rfl
          · simp
          · rw [show π + -1 * (r - π) = -1 * r + 2 * π by ring, Real.Angle.coe_add,
              Real.Angle.coe_two_pi, add_zero]
        · rcases he with rfl | rfl
          · refine .inl (hY'.trans ?_)
            rw [one_mul, one_mul, show cornerDist (r - π) - π = -π + cornerDist (r - π) by ring,
              Real.Angle.coe_add, ← hπ, ← Real.Angle.coe_add]
          · refine .inr (hY'.trans ?_)
            rw [neg_one_mul, neg_one_mul, cornerDist_neg, neg_sub]
      · rw [abs_of_neg h0] at hnear
        have hd : |r + π| < 1 / 8 := by rw [abs_lt]; constructor <;> linarith
        rw [show wideZigzag r = -r by
          rw [wideZigzag_eq_abs (by rw [abs_of_neg h0]; linarith [one_lt_pi])
            (by rw [abs_of_neg h0]; linarith [one_lt_pi]), abs_of_neg h0]] at hX'
        refine ⟨-e * (r + π), ?_, hX'.trans ?_, ?_⟩
        · rcases he with rfl | rfl
          · rw [neg_one_mul, abs_neg]; exact hd
          · simpa using hd
        · rcases he with rfl | rfl
          · congr 1; ring
          · rw [show π + -(-1 : ℝ) * (r + π) = -1 * -r + 2 * π by ring, Real.Angle.coe_add,
              Real.Angle.coe_two_pi, add_zero]
        · rw [show r - π = r + π + 2 * π + ((-1 : ℤ) : ℝ) * (4 * π) by push_cast; ring,
            hp.int_mul, wideZigzag, hh, zigzag_eq_of_mem _ (hd.le.trans
              (by linarith [one_lt_pi]))] at hY'
          rcases he with rfl | rfl
          · refine .inr (hY'.trans (congrArg _ ?_))
            rw [neg_one_mul, cornerDist_neg]; ring
          · refine .inl (hY'.trans ?_)
            rw [neg_neg, one_mul, show -1 * (2 * π - cornerDist (r + π) - π) =
              -π + cornerDist (r + π) by ring, Real.Angle.coe_add, ← hπ, ← Real.Angle.coe_add]
  · rintro (⟨y, hy, hY, hX | hX⟩ | ⟨e, he, hX, hY | hY⟩)
    · refine ⟨-y / (4 * π), ?_⟩
      rw [mul_div_cancel₀ _ four_pi_pos.ne', wideZigzag, heven,
        show -y - π = -(y + π) by ring, heven, ← wideZigzag, far y hy]
      exact ⟨hX, by simpa using hY⟩
    · refine ⟨(y + 2 * π) / (4 * π), ?_⟩
      rw [mul_div_cancel₀ _ four_pi_pos.ne', show y + 2 * π - π = y + π by ring, far y hy]
      exact ⟨hX.trans (wideZigzag_add_two_pi y).symm, by simpa using hY⟩
    · refine ⟨(π + e) / (4 * π), ?_⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 he
      rw [mul_div_cancel₀ _ four_pi_pos.ne', add_sub_cancel_left,
        wideZigzag_eq_cornerDist (he.le.trans (by linarith [one_lt_pi])),
        wideZigzag_eq_abs (by rw [abs_of_pos (by linarith [one_lt_pi])]; linarith [one_lt_pi])
          (by rw [abs_of_pos (by linarith [one_lt_pi])]; linarith [one_lt_pi]),
        abs_of_pos (by linarith [one_lt_pi])]
      refine ⟨hX, hY.trans ?_⟩
      rw [show cornerDist e - π = -π + cornerDist e by ring, Real.Angle.coe_add, hπ,
        ← Real.Angle.coe_add]
    · refine ⟨(-(π + e)) / (4 * π), ?_⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 he
      rw [mul_div_cancel₀ _ four_pi_pos.ne', show -(π + e) - π = -(e + 2 * π) by ring, wideZigzag,
        heven, heven, hh, zigzag_eq_of_mem _ (he.le.trans (by linarith [one_lt_pi])),
        ← wideZigzag,
        wideZigzag_eq_abs (by rw [abs_of_pos (by linarith [one_lt_pi])]; linarith [one_lt_pi])
          (by rw [abs_of_pos (by linarith [one_lt_pi])]; linarith [one_lt_pi]),
        abs_of_pos (by linarith [one_lt_pi])]
      exact ⟨hX, hY.trans (congrArg _ (by ring))⟩

/-! ### The resolutions -/

lemma mem_coverSet_congr {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} {v w : ℝ × ℝ} {z : ℝ}
    (h : angleMap 1 v = angleMap 1 w) : (v, z) ∈ coverSet V Z ↔ (w, z) ∈ coverSet V Z := by
  simp only [coverSet, mem_ofPred_eq, h]

/-- Three sets of angles and heights that are a crossing and its two smoothings in a window, and
the common set `P` outside it. -/
def Resolves (w : Window) (C CA CB P : Set ((ℝ × ℝ) × ℝ)) : Prop :=
  (∀ p ∈ modelBox, ((w.angles (p 0) (p 1), Window.height (p 2)) ∈ C ↔ p ∈ crossingModel) ∧
      ((w.angles (p 0) (p 1), Window.height (p 2)) ∈ CA ↔ p ∈ smoothingModelA) ∧
      ((w.angles (p 0) (p 1), Window.height (p 2)) ∈ CB ↔ p ∈ smoothingModelB)) ∧
    ∀ v, ∀ z ∈ Ioo (0 : ℝ) 1, (v, z) ∉ w.boxSet →
      ((v, z) ∈ C ↔ (v, z) ∈ P) ∧ ((v, z) ∈ CA ↔ (v, z) ∈ P) ∧ ((v, z) ∈ CB ↔ (v, z) ∈ P)

/-- The window of slope `1` and `-1` centred at `(c, c)`. -/
def tiltedWindow (c : ℝ) : Window where
  centre := (c, c)
  fstEdge := (modelScale, modelScale)
  sndEdge := (-modelScale, modelScale)
  det_pos := by norm_num [modelScale]
  small_fst := by norm_num [modelScale]
  small_snd := by norm_num [modelScale]

lemma tiltedWindow_angles (c x y : ℝ) :
    (tiltedWindow c).angles x y = (c + (x - y) / 4, c + (x + y) / 4) := by
  ext <;> simp [Window.angles, tiltedWindow, modelScale] <;> ring

lemma mem_boxSet_tilted {c X Y z a b : ℝ} (hX : (X : Real.Angle) = ((c + a : ℝ) : Real.Angle))
    (hY : (Y : Real.Angle) = ((c + b : ℝ) : Real.Angle)) (ha : |a| < 1 / 4) (hb : |b| < 1 / 4)
    (hz : |z - 1 / 2| < 1 / 8) : ((X, Y), z) ∈ (tiltedWindow c).boxSet := by
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  refine ⟨!₂[2 * (a + b), 2 * (b - a), (z - 1 / 2) * 8], fun k => ?_, angleMap_eq_iff_angle.2 ?_,
    by simp [Window.height]⟩
  · obtain ⟨z1, z2⟩ := abs_lt.1 hz
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> rw [abs_lt] <;>
      constructor <;> simp <;> linarith
  · refine ⟨hX.trans (congrArg _ ?_), hY.trans (congrArg _ ?_)⟩ <;>
      simp [tiltedWindow_angles] <;> ring

/-- The mirror image in the diagonal. -/
def mirrorSet (C : Set ((ℝ × ℝ) × ℝ)) : Set ((ℝ × ℝ) × ℝ) := {x | (x.1.swap, x.2) ∈ C}

lemma angleMap_swap_eq {v w : ℝ × ℝ} :
    angleMap 1 v.swap = angleMap 1 w.swap ↔ angleMap 1 v = angleMap 1 w := by
  simp only [angleMap_eq_iff_angle, Prod.fst_swap, Prod.snd_swap]
  exact and_comm

lemma coverSet_swap {n : ℕ} (V : Fin n → ℝ → ℝ × ℝ) (Z : Fin n → ℝ → ℝ) :
    coverSet (fun i t => (V i t).swap) Z = mirrorSet (coverSet V Z) := by
  ext ⟨v, z⟩
  simp only [coverSet, mirrorSet, mem_ofPred_eq]
  refine exists_congr fun i => exists_congr fun t => and_congr_left' ?_
  rw [← angleMap_swap_eq, Prod.swap_swap]

lemma IsAngleLink.swap {n : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ}
    (h : IsAngleLink V Z) : IsAngleLink (fun i t => (V i t).swap) Z := by
  refine ⟨fun i => contDiff_snd.comp (h.smooth i) |>.prodMk (contDiff_fst.comp (h.smooth i)),
    h.smooth_height, h.height_mem, fun i t => angleMap_swap_eq.2 (h.periodic i t),
    h.periodic_height, fun i j s t hv hz => h.injective i j s t (angleMap_swap_eq.1 hv) hz,
    fun i t h0 => h.immersion i t ?_⟩
  let σ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hd : HasDerivAt (fun u => σ (V i u)) (σ (deriv (V i) t)) t :=
    σ.hasFDerivAt.comp_hasDerivAt t ((h.smooth i).differentiable (by simp) t).hasDerivAt
  have h1 : σ (deriv (V i) t) = 0 := hd.deriv.symm.trans h0
  exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)

/-- The mirror image in the diagonal exchanges the two smoothings. -/
lemma Resolves.mirror {c : ℝ} {C CA CB P : Set ((ℝ × ℝ) × ℝ)}
    (h : Resolves (tiltedWindow c) C CA CB P) :
    Resolves (tiltedWindow c) (mirrorSet C) (mirrorSet CB) (mirrorSet CA) (mirrorSet P) := by
  refine ⟨fun p hp => ?_, fun v z hz hb => ?_⟩
  · obtain ⟨hC, hA, hB⟩ := h.1 !₂[p 0, -p 1, p 2] fun k => by
      have := hp k
      fin_cases k <;> simpa using this
    have e : (((tiltedWindow c).angles (p 0) (p 1)).swap, Window.height (p 2)) =
        ((tiltedWindow c).angles ((!₂[p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 0)
          ((!₂[p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 1),
          Window.height ((!₂[p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 2)) := by
      simp [tiltedWindow_angles, sub_eq_add_neg]
    simp only [mirrorSet, mem_ofPred_eq, e, hC, hA, hB]
    refine ⟨?_, ?_, ?_⟩
    · simp [crossingModel]
    · simp [smoothingModelA, smoothingModelB, sub_eq_add_neg, neg_eq_iff_eq_neg]
    · simp [smoothingModelA, smoothingModelB, sub_eq_add_neg, neg_eq_iff_eq_neg]
  · have hb' : (v.swap, z) ∉ (tiltedWindow c).boxSet := by
      rintro ⟨p, hp, hv, hz'⟩
      refine hb ⟨!₂[p 0, -p 1, p 2], fun k => ?_, ?_, hz'⟩
      · have := hp k
        fin_cases k <;> simpa using this
      · rw [← angleMap_swap_eq, hv]
        congr 1
        simp [tiltedWindow_angles, sub_eq_add_neg]
    obtain ⟨hC, hA, hB⟩ := h.2 _ z hz hb'
    exact ⟨hC, hB, hA⟩

lemma mirrorSet_double : mirrorSet (coverSet doubleV (doubleZ 1)) =
    coverSet doubleV (doubleZ 1) := by
  ext ⟨⟨X, Y⟩, z⟩
  show ((Y, X), z) ∈ coverSet doubleV (doubleZ 1) ↔ _
  rw [mem_coverSet_double, mem_coverSet_double]
  have hper : ∀ {a b : ℝ}, (a : Real.Angle) = b →
      periodicBump Real.pi_pos a = periodicBump Real.pi_pos b := fun {a b} h => by
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    rw [show a = b + ((2 * k : ℤ) : ℝ) * π by push_cast; linarith,
      (periodic_periodicBump Real.pi_pos).int_mul]
  refine or_congr ⟨fun ⟨h, hz⟩ => ⟨h.symm, hz.trans (by rw [hper h.symm])⟩,
    fun ⟨h, hz⟩ => ⟨h.symm, hz.trans (by rw [hper h.symm])⟩⟩ (and_congr_left' ?_)
  rw [Real.Angle.coe_neg, Real.Angle.coe_neg]
  exact ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩

lemma twist_crossing_height {y : ℝ} (h : |y| ≤ π) (h0 : 1 / 8 ≤ |y|) :
    periodicBump four_pi_pos (if 0 < y then y - π else y + π) = periodicBump Real.pi_pos y ∧
      periodicBump four_pi_pos (if 0 < y then y + π else y - π) = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hπ := one_lt_pi
  have key : ∀ w, |w| ≤ π - 1 / 8 → (w = y - π ∨ w = y + π) →
      periodicBump four_pi_pos w = periodicBump Real.pi_pos y := fun w hw hwy => by
    have hy : periodicBump Real.pi_pos y = periodicBump Real.pi_pos w := by
      rcases hwy with rfl | rfl
      · exact ((periodic_periodicBump Real.pi_pos).sub_eq y).symm
      · exact ((periodic_periodicBump Real.pi_pos) y).symm
    rw [hy]
    rcases lt_or_ge |w| (π / 2) with hw' | hw'
    · rw [periodicBump_eq_of_abs _ hw', periodicBump_eq_of_abs _ (hw'.trans_le (by linarith))]
    · rw [periodicBump_eq_zero_of_abs _ (by linarith) (hw.trans (by linarith)),
        periodicBump_eq_zero_of_abs _ (by linarith) hw]
  rcases lt_or_ge 0 y with hy | hy
  · rw [if_pos hy, if_pos hy]
    rw [abs_of_pos hy] at h0
    exact ⟨key _ (abs_le.2 ⟨by linarith, by linarith⟩) (.inl rfl),
      periodicBump_eq_zero_of_abs _ (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith)⟩
  · rw [if_neg hy.not_gt, if_neg hy.not_gt]
    rw [abs_of_nonpos hy] at h0
    exact ⟨key _ (abs_le.2 ⟨by linarith, by linarith⟩) (.inr rfl),
      periodicBump_eq_zero_of_abs _ (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith)⟩

lemma bump_height_near {T : ℝ} (hT : 0 < T) (s : ℝ) :
    |1 / 2 + periodicBump hT s / 8 - 1 / 2| < 1 / 8 := by
  rw [abs_lt]
  constructor <;> linarith [periodicBump_nonneg hT s, periodicBump_le hT s]

lemma twist_outside {X Y z : ℝ} (hb : ((X, Y), z) ∉ (tiltedWindow 0).boxSet) :
    ((X, Y), z) ∈ coverSet twistV twistZ ↔ ((X, Y), z) ∈ coverSet doubleV (doubleZ 1) := by
  obtain ⟨y, hY, hy⟩ := exists_angle_rep Y
  have he : angleMap 1 (X, Y) = angleMap 1 (X, y) := angleMap_eq_iff_angle.2 ⟨rfl, hY⟩
  rw [mem_coverSet_congr he, mem_coverSet_congr he, mem_coverSet_twist, mem_coverSet_double]
  have hπ := one_lt_pi
  by_cases h0 : |y| < 1 / 8
  · have hd := cornerDist_le h0
    have hp := cornerDist_pos y
    have box : ∀ a : ℝ, |a| < 1 / 4 → (X : Real.Angle) = a → |z - 1 / 2| < 1 / 8 → False :=
      fun a ha hX hz => hb (mem_boxSet_tilted (c := 0) (a := a) (b := y) (by simpa using hX)
        (by simpa using hY) ha (h0.trans (by norm_num)) hz)
    rw [wideZigzag_eq_cornerDist hy]
    refine iff_of_false ?_ ?_
    · rintro (⟨hX, rfl⟩ | ⟨hX, rfl⟩)
      · exact box _ (by rw [abs_of_pos hp]; linarith) hX (bump_height_near _ _)
      · exact box _ (by rw [abs_neg, abs_of_pos hp]; linarith) hX (bump_height_near _ _)
    · rintro (⟨hX, rfl⟩ | ⟨hX, rfl⟩)
      · exact box y (by linarith) hX (bump_height_near _ _)
      · exact box (-y) (by rw [abs_neg]; linarith) hX (by norm_num)
  · obtain ⟨e1, e2⟩ := twist_crossing_height hy (not_lt.1 h0)
    rw [wideZigzag_eq_abs (not_lt.1 h0) (by linarith)]
    rcases lt_or_ge 0 y with h | h
    · rw [if_pos h] at e1 e2
      rw [abs_of_pos h, e1, e2]
      simp
    · rw [if_neg h.not_gt] at e1 e2
      rw [abs_of_nonpos h, e1, e2, neg_neg, or_comm]
      simp

lemma tilted_coord_lt {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    |(p 0 - p 1) / 4| < 1 / 2 ∧ |(p 0 + p 1) / 4| < 1 / 2 := by
  obtain ⟨a1, a2⟩ := abs_lt.1 (hp 0)
  obtain ⟨b1, b2⟩ := abs_lt.1 (hp 1)
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

lemma abs_eq_cornerDist_tilted (x y : ℝ) :
    |(x - y) / 4| = cornerDist ((x + y) / 4) ↔ x * y = -bend ((x + y) ^ 2) := by
  rw [abs_eq_cornerDist_iff]
  have e1 : ((x + y) / 4 + (x - y) / 4) / 2 / modelScale = x := by unfold modelScale; ring
  have e2 : ((x + y) / 4 - (x - y) / 4) / 2 / modelScale = y := by unfold modelScale; ring
  have e3 : (x + y) / 4 / modelScale = x + y := by unfold modelScale; ring
  rw [e1, e2, e3]

lemma abs_eq_iff_angle {a d c : ℝ} (hd : 0 < d) (h : |a| + d < 2 * π) :
    ((((c + a : ℝ) : ℝ) : Real.Angle) = ((c + d : ℝ) : Real.Angle) ∨
      (((c + a : ℝ) : ℝ) : Real.Angle) = ((c - d : ℝ) : Real.Angle)) ↔ |a| = d := by
  obtain ⟨h1, h2⟩ := abs_le.1 (le_refl |a|)
  rw [angle_eq_iff_of_lt, angle_eq_iff_of_lt, abs_eq hd.le]
  · constructor <;> rintro (h | h)
    · exact .inl (by linarith)
    · exact .inr (by linarith)
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  all_goals rw [abs_lt]; constructor <;> linarith

lemma cornerDist_lt_half {b : ℝ} (hb : |b| < 1 / 2) : cornerDist b < 1 / 2 :=
  (cornerDist_le_max b).trans_lt (max_lt (by norm_num) hb)

/-- The resolutions of the two diagonals at their crossing over `(0, 0)`. -/
theorem resolves_double :
    Resolves (tiltedWindow 0) (coverSet doubleV (doubleZ 1)) (coverSet twistV twistZ)
      (mirrorSet (coverSet twistV twistZ)) (coverSet doubleV (doubleZ 1)) := by
  have hA : ∀ p ∈ modelBox, ((tiltedWindow 0).angles (p 0) (p 1), Window.height (p 2)) ∈
      coverSet twistV twistZ ↔ p ∈ smoothingModelA := fun p hp => by
    obtain ⟨ha, hb⟩ := tilted_coord_lt hp
    have hπ := one_lt_pi
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    rw [tiltedWindow_angles, zero_add, zero_add, mem_coverSet_twist,
      periodicBump_eq_zero_of_abs _ (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith),
      periodicBump_eq_zero_of_abs _ (by rw [abs_of_pos (by linarith)]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith),
      zero_div, add_zero, height_eq_half_iff, ← or_and_right,
      wideZigzag_eq_cornerDist (hb.le.trans (by linarith))]
    have := abs_eq_iff_angle (c := 0) (a := (p 0 - p 1) / 4) (cornerDist_pos ((p 0 + p 1) / 4))
      (by linarith [cornerDist_lt_half hb])
    simp only [zero_add, zero_sub] at this
    rw [this, abs_eq_cornerDist_tilted]
    rfl
  refine ⟨fun p hp => ⟨?_, hA p hp, ?_⟩, fun v z hz hb => ⟨Iff.rfl, twist_outside hb, ?_⟩⟩
  · obtain ⟨ha, hb⟩ := tilted_coord_lt hp
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    obtain ⟨b1, b2⟩ := abs_lt.1 hb
    have hπ := one_lt_pi
    rw [tiltedWindow_angles, zero_add, zero_add, mem_coverSet_double, height_eq_half_iff,
      angle_eq_iff_of_lt (by rw [abs_lt]; constructor <;> linarith),
      angle_eq_iff_of_lt (by rw [abs_lt]; constructor <;> linarith),
      periodicBump_eq_of_abs _ (hb.trans_le (by linarith)), crossingModel, mem_union,
      mem_ofPred_eq, mem_ofPred_eq]
    refine or_congr ⟨fun ⟨h, hz⟩ => ?_, fun ⟨h, hz⟩ => ?_⟩ (and_congr_left' ?_)
    · have h1 : p 1 = 0 := by linarith
      refine ⟨h1, ?_⟩
      have e : (p 0 + p 1) / 4 / modelScale = p 0 := by rw [h1]; unfold modelScale; ring
      rw [e, Window.height] at hz
      linarith
    · refine ⟨by rw [h]; ring, ?_⟩
      have e : (p 0 + p 1) / 4 / modelScale = p 0 := by rw [h]; unfold modelScale; ring
      rw [e, hz, Window.height]
    · constructor <;> intro h <;> linarith
  · have h := hA !₂[p 0, -p 1, p 2] fun k => by
      have := hp k
      fin_cases k <;> simpa using this
    simp [tiltedWindow_angles, sub_eq_add_neg, smoothingModelA, neg_eq_iff_eq_neg] at h
    simp [mirrorSet, tiltedWindow_angles, sub_eq_add_neg, smoothingModelB]
    simpa using h
  · have hb' : (v.swap, z) ∉ (tiltedWindow 0).boxSet := by
      rintro ⟨p, hp, hv, hz'⟩
      refine hb ⟨!₂[p 0, -p 1, p 2], fun k => ?_, ?_, hz'⟩
      · have := hp k
        fin_cases k <;> simpa using this
      · rw [← angleMap_swap_eq, hv]
        congr 1
        simp [tiltedWindow_angles, sub_eq_add_neg]
    exact (twist_outside hb').trans (Set.ext_iff.1 mirrorSet_double (v, z))

lemma mem_box_pi {X Y z : ℝ} {y : ℝ} (hy : |y| ≤ π) (hnear : π - 1 / 8 < |y|)
    (hY : (Y : Real.Angle) = y) {e : ℝ} (he : |e - π| < 1 / 4)
    (hX : (X : Real.Angle) = e ∨ (X : Real.Angle) = ((-e : ℝ) : Real.Angle))
    (hz : |z - 1 / 2| < 1 / 8) : ((X, Y), z) ∈ (tiltedWindow π).boxSet := by
  have h2 : ∀ x : ℝ, ((x - 2 * π : ℝ) : Real.Angle) = (x : Real.Angle) := fun x => by
    rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
  obtain ⟨b, hb, hb'⟩ : ∃ b : ℝ, |b| < 1 / 4 ∧ (Y : Real.Angle) = ((π + b : ℝ) : Real.Angle) := by
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h] at hnear
      exact ⟨y - π, abs_lt.2 ⟨by linarith, by linarith⟩, by rwa [add_sub_cancel]⟩
    · rw [abs_of_neg h] at hnear
      refine ⟨y + π, abs_lt.2 ⟨by linarith, by linarith⟩, hY.trans ?_⟩
      rw [← h2 (π + (y + π))]; congr 1; ring
  rcases hX with hX | hX
  · exact mem_boxSet_tilted (a := e - π) (by rwa [add_sub_cancel]) hb' he hb hz
  · refine mem_boxSet_tilted (a := -(e - π)) ?_ hb' (by rwa [abs_neg]) hb hz
    rw [hX, ← h2 (π + -(e - π))]; congr 1; ring

/-- The resolutions of the self-crossing zigzag at its crossing over `(π, π)`. -/
theorem resolves_twist :
    Resolves (tiltedWindow π) (coverSet twistV twistZ) (coverSet (pairV 0) (pairZ 0))
      (coverSet (loopV 0) loopZ) (coverSet twistV twistZ) := by
  have hπ := one_lt_pi
  have h2 : ∀ x : ℝ, ((x - 2 * π : ℝ) : Real.Angle) = (x : Real.Angle) := fun x => by
    rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
  refine ⟨fun p hp => ?_, fun v z hz hb => ?_⟩
  · obtain ⟨ha, hb⟩ := tilted_coord_lt hp
    set a := (p 0 - p 1) / 4 with ha_def
    set b := (p 0 + p 1) / 4 with hb_def
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    obtain ⟨b1, b2⟩ := abs_lt.1 hb
    have hE : wideZigzag (π + b) = π + b := by
      rw [wideZigzag_eq_abs] <;> rw [abs_of_pos (by linarith : 0 < π + b)] <;> linarith
    have hneg : ((-(π + b) : ℝ) : Real.Angle) = ((π - b : ℝ) : Real.Angle) := by
      rw [← h2 (π - b)]; congr 1; ring
    have hcd : 0 < cornerDist b ∧ cornerDist b < 1 / 2 := ⟨cornerDist_pos b, cornerDist_lt_half hb⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [tiltedWindow_angles, mem_coverSet_twist, hE, hneg, add_sub_cancel_left,
        periodicBump_eq_zero_of_abs four_pi_pos (s := π + b + π)
          (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith),
        zero_div, add_zero, height_eq_half_iff,
        angle_eq_iff_of_lt (by rw [abs_lt]; constructor <;> linarith),
        angle_eq_iff_of_lt (by rw [abs_lt]; constructor <;> linarith),
        periodicBump_eq_of_abs _ (hb.trans_le (by linarith)), crossingModel, mem_union,
        mem_ofPred_eq, mem_ofPred_eq]
      refine or_congr ⟨fun ⟨h, hz⟩ => ?_, fun ⟨h, hz⟩ => ?_⟩ (and_congr_left' ?_)
      · have h1 : p 1 = 0 := by linarith
        refine ⟨h1, ?_⟩
        have e : b / modelScale = p 0 := by rw [hb_def, h1]; unfold modelScale; ring
        rw [e, Window.height] at hz
        linarith
      · refine ⟨by linarith, ?_⟩
        have e : b / modelScale = p 0 := by rw [hb_def, h]; unfold modelScale; ring
        rw [e, hz, Window.height]
      · constructor <;> intro h <;> linarith
    · have hD : zigzag Real.pi_pos (π + b) = π - cornerDist b := by
        rw [add_comm, zigzag_add_half _ one_lt_pi,
          zigzag_eq_of_mem Real.pi_pos (hb.le.trans (by linarith))]
      have hneg' : ((-(π - cornerDist b) : ℝ) : Real.Angle) =
          ((π + cornerDist b : ℝ) : Real.Angle) := by
        rw [← h2 (π + cornerDist b)]; congr 1; ring
      rw [tiltedWindow_angles, mem_coverSet_pair, hD, hneg', or_comm,
        abs_eq_iff_angle hcd.1 (by linarith), abs_eq_cornerDist_tilted,
        height_eq_half_iff]
      rfl
    · rw [tiltedWindow_angles, ← ha_def, ← hb_def, mem_coverSet_loop, height_eq_half_iff]
      have hswap : |b| = cornerDist a ↔ p 0 * p 1 = bend ((p 0 - p 1) ^ 2) := by
        have := abs_eq_cornerDist_tilted (p 0) (-p 1)
        simp only [sub_neg_eq_add, mul_neg, neg_inj, ← sub_eq_add_neg] at this
        rw [← this, ← ha_def, ← hb_def]
      show _ ↔ p 0 * p 1 = bend ((p 0 - p 1) ^ 2) ∧ p 2 = 0
      refine and_congr_left fun _ => Iff.trans ?_ hswap
      constructor
      · rintro (⟨y, hy, hY, hX⟩ | ⟨e, he, hX, hY⟩)
        · obtain ⟨y1, y2⟩ := abs_le.1 hy
          obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hY
          have hk' : k = 0 ∨ k = 1 := by
            have k1 : (-1 : ℝ) < k := by nlinarith
            have k2 : (k : ℝ) < 2 := by nlinarith
            have k1' : -1 < k := by exact_mod_cast k1
            have k2' : k < 2 := by exact_mod_cast k2
            omega
          obtain ⟨hy8, hyb⟩ : 1 / 8 ≤ |b| ∧ (y = π + b ∨ y = b - π) := by
            rcases hk' with rfl | rfl <;> push_cast at hk
            · have : y = π + b := by linarith
              exact ⟨by rw [abs_of_neg (by linarith)]; linarith, .inl this⟩
            · have : y = b - π := by linarith
              exact ⟨by rw [abs_of_pos (by linarith)]; linarith, .inr this⟩
          have hwy : wideZigzag y = π + b ∨ wideZigzag y = π - b := by
            rcases hyb with rfl | rfl
            · exact .inl hE
            · exact .inr (by
                rw [wideZigzag_eq_abs] <;> rw [abs_of_neg (by linarith : b - π < 0)] <;> linarith)
          have hab : |a| = |b| := by
            have key : ((π + a : ℝ) : Real.Angle) = ((π + b : ℝ) : Real.Angle) ∨
                ((π + a : ℝ) : Real.Angle) = ((π - b : ℝ) : Real.Angle) := by
              rcases hwy with h | h <;> rw [h] at hX <;> rcases hX with hX | hX
              · exact .inl hX
              · exact .inr (hX.trans hneg)
              · exact .inr hX
              · refine .inl (hX.trans ?_)
                rw [← h2 (π + b)]; congr 1; ring
            rw [angle_eq_iff_of_lt (by rw [abs_lt]; constructor <;> linarith),
              angle_eq_iff_of_lt (by rw [abs_lt]; constructor <;> linarith)] at key
            exact abs_eq_abs.2 (key.imp (fun h => by linarith) fun h => by linarith)
          rw [cornerDist_eq_abs (hab ▸ hy8), hab]
        · obtain ⟨e1, e2⟩ := abs_lt.1 he
          rw [angle_eq_iff_of_lt (by rw [abs_lt]; constructor <;> linarith)] at hX
          obtain rfl : a = e := by linarith
          exact (abs_eq_iff_angle (cornerDist_pos a)
            (by linarith [cornerDist_lt_half ha])).1 hY
      · intro h
        rcases lt_or_ge |a| (1 / 8) with h8 | h8
        · exact .inr ⟨a, h8, rfl,
            (abs_eq_iff_angle (cornerDist_pos a) (by linarith [cornerDist_lt_half ha])).2 h⟩
        · rw [cornerDist_eq_abs h8] at h
          refine .inl ?_
          rcases le_or_gt 0 b with hb0 | hb0
          · have h8' : 1 / 8 ≤ b := by rw [← h, abs_of_nonneg hb0] at h8; exact h8
            refine ⟨b - π, by rw [abs_of_neg (by linarith)]; linarith, ?_, ?_⟩
            · rw [← h2 (π + b)]; congr 1; ring
            · rw [wideZigzag_eq_abs (by rw [abs_of_neg (by linarith)]; linarith)
                (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith), neg_sub]
              rcases abs_eq_abs.1 h.symm with hab | hab
              · refine .inr ?_
                rw [hab, ← h2 (π + b)]; congr 1; ring
              · exact .inl (by rw [hab, sub_eq_add_neg])
          · have h8' : 1 / 8 ≤ -b := by rw [← h, abs_of_neg hb0] at h8; exact h8
            refine ⟨π + b, by rw [abs_of_pos (by linarith)]; linarith, rfl, ?_⟩
            rw [hE, hneg]
            rcases abs_eq_abs.1 h.symm with hab | hab
            · exact .inl (by rw [hab])
            · exact .inr (by rw [hab, sub_eq_add_neg])
  · obtain ⟨X, Y⟩ := v
    obtain ⟨y, hY, hy⟩ := exists_angle_rep Y
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    have he : angleMap 1 (X, Y) = angleMap 1 (X, y) := angleMap_eq_iff_angle.2 ⟨rfl, hY⟩
    refine ⟨Iff.rfl, ?_⟩
    rw [mem_coverSet_congr he, mem_coverSet_congr (V := loopV 0) he,
      mem_coverSet_congr (V := twistV) he, mem_coverSet_pair, mem_coverSet_twist, mem_coverSet_loop]
    by_cases hn : π - 1 / 8 < |y|
    · have hwide : wideZigzag y = |y| :=
        wideZigzag_eq_abs (by linarith) (by linarith)
      have hpair : |zigzag Real.pi_pos y - π| < 1 / 4 := by
        have hr : ∃ r, |r| < 1 / 8 ∧ zigzag Real.pi_pos y = π - cornerDist r := by
          rcases le_or_gt 0 y with h | h
          · rw [abs_of_nonneg h] at hn
            refine ⟨y - π, by rw [abs_lt]; constructor <;> linarith, ?_⟩
            have := zigzag_add_half Real.pi_pos one_lt_pi (y - π)
            rwa [sub_add_cancel, zigzag_eq_of_mem Real.pi_pos (s := y - π)
              (by rw [abs_le]; constructor <;> linarith)] at this
          · rw [abs_of_neg h] at hn
            refine ⟨y + π, by rw [abs_lt]; constructor <;> linarith, ?_⟩
            have := zigzag_add_half Real.pi_pos one_lt_pi y
            rw [zigzag_eq_of_mem Real.pi_pos (s := y + π)
              (by rw [abs_le]; constructor <;> linarith)] at this
            linarith
        obtain ⟨r, hr, hr'⟩ := hr
        rw [hr', sub_sub_cancel_left, abs_neg, abs_of_pos (cornerDist_pos r)]
        linarith [cornerDist_le hr]
      have hyπ : |wideZigzag y - π| < 1 / 4 := by
        rw [hwide, abs_lt]; constructor <;> linarith
      refine ⟨iff_of_false ?_ ?_, iff_of_false ?_ ?_⟩
      · rintro ⟨hX, rfl⟩
        exact hb (mem_box_pi hy hn hY hpair hX (by norm_num))
      · rintro (⟨hX, rfl⟩ | ⟨hX, rfl⟩)
        · exact hb (mem_box_pi hy hn hY hyπ (.inl hX) (bump_height_near _ _))
        · exact hb (mem_box_pi hy hn hY hyπ (.inr hX) (bump_height_near _ _))
      · rintro ⟨⟨y', hy', hY', hX⟩ | ⟨e, he', hX, hY'⟩, rfl⟩
        · rw [angle_eq_iff_of_lt (by
            rw [abs_lt]; obtain ⟨u1, u2⟩ := abs_le.1 hy'; constructor <;> linarith)] at hY'
          subst hY'
          linarith
        · refine hb ?_
          have hc := cornerDist_le he'
          have hc0 := cornerDist_pos e
          rcases hY' with h | h
          · exact mem_boxSet_tilted hX (hY.trans h) (he'.trans (by norm_num))
              (by rw [abs_of_pos hc0]; linarith) (by norm_num)
          · exact mem_boxSet_tilted hX (hY.trans (h.trans (by rw [sub_eq_add_neg])))
              (he'.trans (by norm_num)) (by rw [abs_neg, abs_of_pos hc0]; linarith) (by norm_num)
      · rintro (⟨hX, rfl⟩ | ⟨hX, rfl⟩)
        · exact hb (mem_box_pi hy hn hY hyπ (.inl hX) (bump_height_near _ _))
        · exact hb (mem_box_pi hy hn hY hyπ (.inr hX) (bump_height_near _ _))
    · push Not at hn
      obtain ⟨n1, n2⟩ := abs_le.1 hn
      have hDE : zigzag Real.pi_pos y = wideZigzag y := by
        rcases lt_or_ge |y| (1 / 8) with h | h
        · rw [zigzag_eq_of_mem _ (h.le.trans (by linarith)), wideZigzag_eq_cornerDist hy]
        · rw [zigzag_eq_abs _ one_lt_pi h hn, wideZigzag_eq_abs h (by linarith)]
      rw [periodicBump_eq_zero_of_abs _ (by rw [abs_of_neg (by linarith)]; linarith)
          (by rw [abs_of_neg (by linarith)]; linarith),
        periodicBump_eq_zero_of_abs _ (by rw [abs_of_pos (by linarith)]; linarith)
          (by rw [abs_of_pos (by linarith)]; linarith),
        zero_div, add_zero, ← or_and_right, hDE]
      refine ⟨Iff.rfl, and_congr_left fun hz' => ⟨?_, fun h => .inl ⟨y, hn, rfl, h⟩⟩⟩
      rintro (⟨y', hy', hY', hX⟩ | ⟨e, he', hX, hY'⟩)
      · rw [angle_eq_iff_of_lt (by
          rw [abs_lt]; obtain ⟨u1, u2⟩ := abs_le.1 hy'; constructor <;> linarith)] at hY'
        exact hY' ▸ hX
      · refine absurd ?_ hb
        have hc := cornerDist_le he'
        have hc0 := cornerDist_pos e
        rcases hY' with h | h
        · exact mem_boxSet_tilted hX (hY.trans h) (he'.trans (by norm_num))
            (by rw [abs_of_pos hc0]; linarith) (by norm_num [hz'])
        · exact mem_boxSet_tilted hX (hY.trans (h.trans (by rw [sub_eq_add_neg])))
            (he'.trans (by norm_num)) (by rw [abs_neg, abs_of_pos hc0]; linarith)
              (by norm_num [hz'])

lemma Resolves.isKauffmanTriple {w : Window} {n a b : ℕ} {V : Fin n → ℝ → ℝ × ℝ}
    {Z : Fin n → ℝ → ℝ} {VA : Fin a → ℝ → ℝ × ℝ} {ZA : Fin a → ℝ → ℝ}
    {VB : Fin b → ℝ → ℝ × ℝ} {ZB : Fin b → ℝ → ℝ} {P : Set ((ℝ × ℝ) × ℝ)}
    (hr : Resolves w (coverSet V Z) (coverSet VA ZA) (coverSet VB ZB) P)
    (h : IsAngleLink V Z) (hA : IsAngleLink VA ZA) (hB : IsAngleLink VB ZB) :
    IsKauffmanTriple (thickeningOrientation orientation) (angleLink (1 / 8) (by norm_num) h)
      (angleLink (1 / 8) (by norm_num) hA) (angleLink (1 / 8) (by norm_num) hB) :=
  Window.isKauffmanTriple_angleLink h hA hB P hr.1 hr.2

end Canon.Skein.Torus
