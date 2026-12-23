import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Twist

/-!
# Half turns of the disc about consecutive holes

A half turn of the plane about the middle of the holes from the `i`-th to before the `j`-th,
counterclockwise and fading out in an annulus away from the boundary circles, reverses the order of
these holes and keeps the planar profile of each genus from `j` on.

## Main definitions

* `Canon.StandardSurface.holesTurn`: the faded turn by a whole number of half turns.

## Main results

* `Canon.StandardSurface.profile_holesTurn`: it keeps the profile;
* `Canon.StandardSurface.holesTurn_of_le`: inside it is the reflection in the middle of the holes;
* `Canon.StandardSurface.holesTurn_succ`: it commutes with the translation by `(3, 0)`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g i j : ℕ}

/-- The radius of the disc that turns rigidly. -/
def holesInner (i j : ℕ) : ℝ := centreBetween i j - 3 * i - 17 / 10

/-- The radius beyond which nothing turns. -/
def holesOuter (i j : ℕ) : ℝ := centreBetween i j - 3 * i - 8 / 5

/-- The angle by which a point turns. -/
def holesAngle (i j : ℕ) (n : ℤ) (w : ℝ × ℝ) : ℝ :=
  Real.pi * n * (1 - Real.smoothTransition
    ((sqDist i j w - holesInner i j ^ 2) / (holesOuter i j ^ 2 - holesInner i j ^ 2)))

/-- The counterclockwise turn by `n` half turns about the middle of the holes from the `i`-th to
before the `j`-th, fading out in an annulus. -/
def holesTurn (i j : ℕ) (n : ℤ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (centreBetween i j + ((w.1 - centreBetween i j) * Real.cos (holesAngle i j n w) -
      w.2 * Real.sin (holesAngle i j n w)),
    (w.1 - centreBetween i j) * Real.sin (holesAngle i j n w) +
      w.2 * Real.cos (holesAngle i j n w))

/-- The radii are positive and increase. -/
theorem holesRadius_lt (h : i < j) :
    0 < holesInner i j ∧ holesInner i j < holesOuter i j := by
  have : (i : ℝ) + 1 ≤ j := mod_cast h
  constructor <;> simp only [holesInner, holesOuter, centreBetween] <;> linarith

/-- The turn is smooth. -/
theorem contDiff_holesTurn (i j : ℕ) (n : ℤ) : ContDiff ℝ ∞ (holesTurn i j n) := by
  have : ContDiff ℝ ∞ (holesAngle i j n) := by
    unfold holesAngle sqDist
    exact contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (by fun_prop)))
  unfold holesTurn; fun_prop

/-- The turn keeps the distance from the middle. -/
theorem sqDist_holesTurn (n : ℤ) (w : ℝ × ℝ) :
    sqDist i j (holesTurn i j n w) = sqDist i j w := by
  simp only [sqDist, holesTurn, add_sub_cancel_left]
  linear_combination (((w.1 - centreBetween i j) ^ 2 + w.2 ^ 2)) *
    Real.sin_sq_add_cos_sq (holesAngle i j n w)

/-- Half turns add up. -/
theorem holesTurn_holesTurn (m n : ℤ) (w : ℝ × ℝ) :
    holesTurn i j m (holesTurn i j n w) = holesTurn i j (m + n) w := by
  have e : holesAngle i j (m + n) w =
      holesAngle i j m (holesTurn i j n w) + holesAngle i j n w := by
    simp only [holesAngle, sqDist_holesTurn]; push_cast; ring
  generalize hα : holesAngle i j m (holesTurn i j n w) = α at e
  rw [holesTurn, hα]
  simp only [holesTurn, add_sub_cancel_left, e, Real.cos_add, Real.sin_add]
  ext <;> simp only <;> ring

/-- No half turn does nothing. -/
theorem holesTurn_zero (w : ℝ × ℝ) : holesTurn i j 0 w = w := by simp [holesTurn, holesAngle]

/-- The turn by `-n` undoes the turn by `n`. -/
theorem holesTurn_leftInverse (i j : ℕ) (n : ℤ) :
    Function.LeftInverse (holesTurn i j (-n)) (holesTurn i j n) := fun w => by
  rw [holesTurn_holesTurn, neg_add_cancel, holesTurn_zero]

/-- Beyond the outer radius nothing turns. -/
theorem holesTurn_eq_self (h : i < j) (n : ℤ) {w : ℝ × ℝ}
    (hw : holesOuter i j ^ 2 ≤ sqDist i j w) : holesTurn i j n w = w := by
  obtain ⟨h0, h1⟩ := holesRadius_lt h
  have ha : holesAngle i j n w = 0 := by
    rw [holesAngle, Real.smoothTransition.one_of_one_le
      ((one_le_div (by nlinarith)).2 (by linarith)), sub_self, mul_zero]
  simp [holesTurn, ha]

/-- Left of the first hole nothing turns. -/
theorem holesTurn_eq_self_of_le (h : i < j) (n : ℤ) {w : ℝ × ℝ}
    (hw : w.1 ≤ 3 * (i : ℝ) + 8 / 5) : holesTurn i j n w = w := by
  refine holesTurn_eq_self h n ?_
  have : (i : ℝ) + 1 ≤ j := mod_cast h
  simp only [sqDist, holesOuter, centreBetween]
  nlinarith [sq_nonneg w.2]

/-- Inside the inner radius one half turn is the reflection in the middle. -/
theorem holesTurn_of_le (h : i < j) {w : ℝ × ℝ} (hw : sqDist i j w ≤ holesInner i j ^ 2) :
    holesTurn i j 1 w = (2 * centreBetween i j - w.1, -w.2) := by
  obtain ⟨h0, h1⟩ := holesRadius_lt h
  have ha : holesAngle i j 1 w = Real.pi := by
    rw [holesAngle, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith))]
    simp
  ext <;> simp [holesTurn, ha]
  ring

/-- The turn commutes with the translation by `(3, 0)`. -/
theorem holesTurn_succ (i j : ℕ) (n : ℤ) (w : ℝ × ℝ) :
    holesTurn (i + 1) (j + 1) n (w + (3, 0)) = holesTurn i j n w + (3, 0) := by
  have hc : centreBetween (i + 1) (j + 1) = centreBetween i j + 3 := by
    simp only [centreBetween]; push_cast; ring
  have hr : holesInner (i + 1) (j + 1) = holesInner i j ∧
      holesOuter (i + 1) (j + 1) = holesOuter i j := by
    simp only [holesInner, holesOuter, hc]; push_cast; constructor <;> ring
  have hd : sqDist (i + 1) (j + 1) (w + (3, 0)) = sqDist i j w := by
    simp only [sqDist, hc, Prod.fst_add, Prod.snd_add]; ring
  have ha : holesAngle (i + 1) (j + 1) n (w + (3, 0)) = holesAngle i j n w := by
    simp only [holesAngle, hr, hd]
  ext <;> simp only [holesTurn, ha, hc, Prod.fst_add, Prod.snd_add, add_zero] <;> ring

/-- A point at distance between `r - |d|` and `r + |d|` from a centre. -/
theorem gap_le {u v d r e : ℝ} (hr : r ^ 2 = u ^ 2 + v ^ 2) (hr0 : 0 ≤ r) (he0 : 0 ≤ e)
    (he : e ≤ r - |d| ∨ e ≤ |d| - r) : e ^ 2 ≤ (u - d) ^ 2 + v ^ 2 := by
  have hu : |u| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg v]) hr0
  have hud : u * d ≤ r * |d| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg d)
  have : e ^ 2 ≤ (r - |d|) ^ 2 := by rcases he with he | he <;> nlinarith
  nlinarith [sq_abs d]

/-- Off the disc that turns rigidly the holes that turn are far. -/
theorem half_le_factor_of_inner_le {l : Fin g} (hl : i ≤ (l : ℕ)) (hlj : (l : ℕ) < j) {w : ℝ × ℝ}
    (hw : holesInner i j ^ 2 ≤ sqDist i j w) (z : ℝ) :
    1 / 2 ≤ factor g (some l) !₂[w.1, w.2, z] := by
  have h1 : (i : ℝ) ≤ (l : ℕ) := mod_cast hl
  have h2 : ((l : ℕ) : ℝ) + 1 ≤ j := mod_cast hlj
  simp only [sqDist, holesInner] at hw
  simp [factor]
  set c := centreBetween i j with hc
  have hc' : c = 3 * ((i : ℝ) + j + 1) / 2 := rfl
  set d : ℝ := 3 * (((l : ℕ) : ℝ) + 1) - c with hd
  have hd' : |d| ≤ c - 3 * i - 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have hrl : c - 3 * i - 17 / 10 ≤ √((w.1 - c) ^ 2 + w.2 ^ 2) := Real.le_sqrt_of_sq_le hw
  have := gap_le (d := d) (e := 13 / 10) (Real.sq_sqrt (by positivity)) (Real.sqrt_nonneg _)
    (by norm_num) (.inl (by linarith : (13 / 10 : ℝ) ≤ √((w.1 - c) ^ 2 + w.2 ^ 2) - |d|))
  have e : w.1 - 3 * (((l : ℕ) : ℝ) + 1) = w.1 - c - d := by rw [hd]; ring
  rw [e]
  linarith

/-- Within the outer radius the rim and the holes that do not turn are far. -/
theorem half_le_factor_of_le_outer (h : i < j) (hj : j ≤ g) {l : Option (Fin g)}
    (hl : ∀ k, l = some k → (k : ℕ) < i ∨ j ≤ (k : ℕ)) {w : ℝ × ℝ}
    (hw : sqDist i j w ≤ holesOuter i j ^ 2) (z : ℝ) :
    1 / 2 ≤ factor g l !₂[w.1, w.2, z] := by
  have hi : (i : ℝ) + 1 ≤ j := mod_cast h
  have hg : (j : ℝ) ≤ g := mod_cast hj
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  simp only [sqDist, holesOuter] at hw
  set c := centreBetween i j with hc
  have hc' : c = 3 * ((i : ℝ) + j + 1) / 2 := rfl
  set r : ℝ := √((w.1 - c) ^ 2 + w.2 ^ 2)
  have hr : r ^ 2 = (w.1 - c) ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hru : r ≤ c - 3 * i - 8 / 5 := (Real.sqrt_le_left (by linarith)).2 hw
  rcases l with _ | k
  · simp [factor]
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hu : |w.1 - c| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.2]) hr0
    have hc0 : 0 ≤ c := by rw [hc']; positivity
    have hm := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hu) hc0
    have hn : w.1 ^ 2 + w.2 ^ 2 ≤ (r + c) ^ 2 := by nlinarith
    have hlt : r + c ≤ 3 * (g : ℝ) + 2 - 3 / 5 := by linarith
    nlinarith
  · simp [factor]
    set d : ℝ := 3 * (((k : ℕ) : ℝ) + 1) - c with hd
    have hd' : c - 3 * i ≤ |d| := by
      rcases hl k rfl with hk | hk
      · have : ((k : ℕ) : ℝ) + 1 ≤ i := mod_cast hk
        exact le_trans (by linarith) (neg_le_abs d)
      · have : (j : ℝ) ≤ (k : ℕ) := mod_cast hk
        exact le_trans (by linarith) (le_abs_self d)
    have := gap_le (d := d) (e := 8 / 5) hr (Real.sqrt_nonneg _) (by norm_num)
      (.inr (by linarith : (8 / 5 : ℝ) ≤ |d| - r))
    have e : w.1 - 3 * (((k : ℕ) : ℝ) + 1) = w.1 - c - d := by rw [hd]; ring
    rw [e]
    linarith

/-- Within the annulus the profile is the edge. -/
theorem profile_of_holesAnnulus (h : i < j) (hj : j ≤ g) {w : ℝ × ℝ}
    (h0 : holesInner i j ^ 2 ≤ sqDist i j w) (h1 : sqDist i j w ≤ holesOuter i j ^ 2) (z : ℝ) :
    profile g !₂[w.1, w.2, z] = edge := by
  refine profile_eq_edge fun l => ?_
  rcases l with _ | k
  · exact half_le_factor_of_le_outer h hj (by simp) h1 z
  · by_cases hk : i ≤ (k : ℕ) ∧ (k : ℕ) < j
    · exact half_le_factor_of_inner_le hk.1 hk.2 h0 z
    · exact half_le_factor_of_le_outer h hj (fun l hl => by cases hl; omega) h1 z

/-- Inside the inner radius one half turn permutes the bumps. -/
theorem profile_holesTurn_one (h : i < j) (hj : j ≤ g) {w : ℝ × ℝ}
    (hw : sqDist i j w < holesInner i j ^ 2) (z : ℝ) :
    profile g !₂[(holesTurn i j 1 w).1, (holesTurn i j 1 w).2, z] =
      profile g !₂[w.1, w.2, z] := by
  obtain ⟨h0, h1⟩ := holesRadius_lt h
  have hout : sqDist i j w ≤ holesOuter i j ^ 2 := by nlinarith
  have hout' : sqDist i j (holesTurn i j 1 w) ≤ holesOuter i j ^ 2 := by rwa [sqDist_holesTurn]
  simp only [profile]
  congr 1
  let σ : Option (Fin g) → Option (Fin g) := Option.map fun k : Fin g =>
    if hk : i ≤ (k : ℕ) ∧ (k : ℕ) < j then ⟨i + j - 1 - k, by omega⟩ else k
  have hσ : Function.Involutive σ := fun l => by
    rcases l with _ | k
    · rfl
    · by_cases hk : i ≤ (k : ℕ) ∧ (k : ℕ) < j
      · simp only [σ, Option.map_some, dif_pos hk, Option.some.injEq]
        rw [dif_pos (show i ≤ i + j - 1 - (k : ℕ) ∧ i + j - 1 - (k : ℕ) < j by omega)]
        exact Fin.ext (by show i + j - 1 - (i + j - 1 - (k : ℕ)) = k; omega)
      · simp [σ, dif_neg hk]
  refine Fintype.sum_equiv hσ.toPerm _ _ fun l => ?_
  show _ = bump (1 - 2 * factor g (σ l) !₂[w.1, w.2, z])
  have hzero : ∀ l' : Option (Fin g), (∀ k, l' = some k → (k : ℕ) < i ∨ j ≤ (k : ℕ)) →
      bump (1 - 2 * factor g l' !₂[(holesTurn i j 1 w).1, (holesTurn i j 1 w).2, z]) = 0 ∧
        bump (1 - 2 * factor g l' !₂[w.1, w.2, z]) = 0 := fun l' hl' =>
    ⟨bump_of_nonpos (by linarith [half_le_factor_of_le_outer h hj hl' hout' z]),
      bump_of_nonpos (by linarith [half_le_factor_of_le_outer h hj hl' hout z])⟩
  rcases l with _ | k
  · rw [show σ none = none from rfl, (hzero none (by simp)).1, (hzero none (by simp)).2]
  · by_cases hk : i ≤ (k : ℕ) ∧ (k : ℕ) < j
    · congr 2
      rw [show σ (some k) = some ⟨i + j - 1 - k, by omega⟩ by simp [σ, dif_pos hk],
        holesTurn_of_le h hw.le]
      simp [factor, centreBetween, Nat.cast_sub (show (k : ℕ) ≤ i + j - 1 by omega),
        Nat.cast_sub (show 1 ≤ i + j by omega)]
      ring
    · have hk' : ∀ l, some k = some l → (l : ℕ) < i ∨ j ≤ (l : ℕ) := fun l hl => by
        cases hl; omega
      rw [show σ (some k) = some k by simp [σ, dif_neg hk], (hzero _ hk').1, (hzero _ hk').2]

/-- The turn keeps the profile. -/
theorem profile_holesTurn (h : i < j) (hj : j ≤ g) (n : ℤ) (w : ℝ × ℝ) (z : ℝ) :
    profile g !₂[(holesTurn i j n w).1, (holesTurn i j n w).2, z] =
      profile g !₂[w.1, w.2, z] := by
  rcases le_or_gt (holesOuter i j ^ 2) (sqDist i j w) with hout | hout
  · rw [holesTurn_eq_self h n hout]
  rcases le_or_gt (holesInner i j ^ 2) (sqDist i j w) with hin | hin
  · rw [profile_of_holesAnnulus h hj hin hout.le,
      profile_of_holesAnnulus h hj (by rwa [sqDist_holesTurn])
        (by rw [sqDist_holesTurn]; exact hout.le)]
  have hp : ∀ m : ℕ, ∀ v : ℝ × ℝ, sqDist i j v < holesInner i j ^ 2 →
      profile g !₂[(holesTurn i j m v).1, (holesTurn i j m v).2, z] =
        profile g !₂[v.1, v.2, z] := by
    intro m
    induction m with
    | zero => simp [holesTurn_zero]
    | succ m ih =>
      intro v hv
      rw [Nat.cast_succ, ← holesTurn_holesTurn (i := i) (j := j) (m : ℤ) 1 v,
        ih _ (by rwa [sqDist_holesTurn]), profile_holesTurn_one h hj hv]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hp m w hin
  · rw [← hp m (holesTurn i j (-(m : ℤ)) w) (by rwa [sqDist_holesTurn]), holesTurn_holesTurn,
      add_neg_cancel, holesTurn_zero]

end Canon.StandardSurface

end
