import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Curvature
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.LineHeight
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Saddle

/-!
# The second derivatives of the terms along the contour of `7₂`

On the contour the imaginary part of each argument is affine in the real part with slope `3/4`.
Step by step on the grid, tables of sines and of the height term bound the second derivative of the
height, times `1` or, for the argument `n`, `-3`.

## Main definitions

* `VolumeConjecture.Expansion.SevenTwo.contourOffset`, `argStart`, `argStop`, `weightBound`.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.weight_mul_lineCurvature_le`
-/

open scoped Real

namespace VolumeConjecture.Expansion.SevenTwo

open GridTable

/-- A lower bound of `π` in units of `2⁻⁴⁰`. -/
def piDown : ℤ := 3454217652357

/-- An upper bound of `π` in units of `2⁻⁴⁰`. -/
def piUp : ℤ := 3454217652358

theorem pi_bounds : (piDown : ℝ) ≤ π * 2 ^ 40 ∧ π * 2 ^ 40 ≤ (piUp : ℝ) := by
  constructor <;> norm_num [piDown, piUp] <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

/-- The offsets of the contour in the coordinates, in units of `2⁻²⁰`. -/
def planeOffset (k : Fin 3) : ℤ × ℤ := (imBox k - 6 * (reBox k + 1), imBox k + 17 - 6 * reBox k)

/-- The offsets of the contour in the arguments `n - s`, `t`, `s - t`, `n`. -/
def contourOffset : Fin 4 → ℤ × ℤ :=
  ![((planeOffset 0).1 - (planeOffset 1).2, (planeOffset 0).2 - (planeOffset 1).1),
    planeOffset 2,
    ((planeOffset 1).1 - (planeOffset 2).2, (planeOffset 1).2 - (planeOffset 2).1), planeOffset 0]

/-- The first step of the four arguments on the polytope. -/
def argStart : Fin 4 → ℤ := ![-36, -36, -23, 128]

/-- The last step of the four arguments on the polytope. -/
def argStop : Fin 4 → ℤ := ![210, 210, 210, 252]

/-- The multiplicities of the heights of the four arguments. -/
def argWeight : Fin 4 → ℤ := ![1, 1, 1, -3]

/-- The bounds of the second derivatives, in tenths. -/
def weightBound : Fin 4 → ℤ := ![57, 54, -41, -107]

/-- Bounds of `sin (π i / 128)` for `-128 ≤ i ≤ 384`. -/
def sineAt (i : ℤ) : ℤ × ℤ :=
  if i < 0 then (-(sinValue (-i).toNat).2, -(sinValue (-i).toNat).1)
  else if i ≤ 128 then sinValue i.toNat
  else if i ≤ 256 then (-(sinValue (256 - i).toNat).2, -(sinValue (256 - i).toNat).1)
  else sinValue (i - 256).toNat

/-- A bound of the change of `sin (2π a)` over a step of `1/256`. -/
def sineStep : ℤ := 26353590

/-- The least product of numbers from two intervals. -/
def mulLow (I J : ℤ × ℤ) : ℤ := min (min (I.1 * J.1) (I.1 * J.2)) (min (I.2 * J.1) (I.2 * J.2))

/-- The range of the modulus of a number in an interval. -/
def absRange (I : ℤ × ℤ) : ℕ × ℕ :=
  ((max (max I.1 (-I.2)) 0).toNat, (max (-I.1) I.2).toNat)

/-- The test on the step after `i`: the bound times the denominator exceeds the numerator, the
part of the hyperbolic sine compared by squares. -/
def stepPasses (j : Fin 4) (i : ℤ) : Bool :=
  let B := weightBound j
  let c := argWeight j
  let o := contourOffset j
  let h := (o.1 + 3072 * i, o.2 + 3072 * (i + 1))
  let w := absRange h
  let s := sineAt i
  let d := sineAt (i + 64)
  match heightBounds (w.1 * 8) (w.2 * 8) with
  | none => false
  | some e =>
    let rest := mulLow (70 * c * piDown, 70 * c * piUp) (s.1 - sineStep, s.2 + sineStep) +
      min (16 * B * (piDown * e.1 + (unit - d.2 - sineStep) * 2 ^ 40))
        (16 * B * (piUp * e.2 + (unit - d.1 + sineStep) * 2 ^ 40))
    if (0 ≤ c ∧ 0 ≤ h.1) ∨ (c ≤ 0 ∧ h.2 ≤ 0) then
      decide (0 ≤ rest) || decide (rest ^ 2 * 2 ^ 80 ≤
        (240 * c * piDown) ^ 2 * (piDown * e.1 * (piDown * e.1 + 2 ^ 71)))
    else
      decide (0 ≤ rest) && decide ((240 * c * piUp) ^ 2 * (piUp * e.2 * (piUp * e.2 + 2 ^ 71)) ≤
        rest ^ 2 * 2 ^ 80)

theorem check_steps : ∀ j : Fin 4, (List.range (argStop j - argStart j).toNat).all
    (fun m => stepPasses j (argStart j + m)) = true := by
  decide +kernel

theorem sineAt_mem {i : ℤ} (hi : -128 ≤ i) (hi' : i ≤ 384) :
    Encloses (sineAt i) (Real.sin (π * i / 128)) := by
  have key : ∀ {k : ℤ}, 0 ≤ k → k ≤ 128 →
      Encloses (sinValue k.toNat) (Real.sin (π * k / 128)) := fun {k} h h' => by
    have := sinValue_mem (i := k.toNat) (by omega)
    rwa [show ((k.toNat : ℕ) : ℝ) = k by exact_mod_cast Int.toNat_of_nonneg h] at this
  rw [sineAt]
  split_ifs with h1 h2 h3
  · obtain ⟨k1, k2⟩ := key (k := -i) (by omega) (by omega)
    push_cast at k1 k2
    rw [show π * -(i : ℝ) / 128 = -(π * i / 128) by ring, Real.sin_neg] at k1 k2
    simp only [Encloses]
    push_cast
    constructor <;> linarith
  · exact key (by omega) h2
  · obtain ⟨k1, k2⟩ := key (k := 256 - i) (by omega) (by omega)
    push_cast at k1 k2
    rw [show π * (256 - (i : ℝ)) / 128 = 2 * π - π * i / 128 by ring, Real.sin_two_pi_sub] at k1 k2
    simp only [Encloses]
    push_cast
    constructor <;> linarith
  · have := key (k := i - 256) (by omega) (by omega)
    push_cast at this
    rwa [show π * ((i : ℝ) - 256) / 128 = π * i / 128 - 2 * π by ring, Real.sin_sub_two_pi] at this

theorem sine_mem_step {i : ℤ} (hi : -128 ≤ i) (hi' : i ≤ 384) {θ : ℝ}
    (h1 : π * i / 128 ≤ θ) (h2 : θ ≤ π * (i + 1) / 128) :
    ((sineAt i).1 - sineStep : ℤ) ≤ Real.sin θ * 2 ^ 30 ∧
      Real.sin θ * 2 ^ 30 ≤ ((sineAt i).2 + sineStep : ℤ) := by
  obtain ⟨a, b⟩ := sineAt_mem hi hi'
  rw [show ((GridTable.unit : ℕ) : ℝ) = 2 ^ 30 by norm_num [GridTable.unit]] at a b
  have h := abs_le.1 (Real.abs_sin_sub_sin_le θ (π * i / 128))
  have hd : |θ - π * i / 128| * 2 ^ 30 ≤ (sineStep : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    norm_num [sineStep]
    linarith [Real.pi_lt_d20]
  push_cast
  constructor <;> linarith [h.1, h.2]

theorem mulLow_le {I J : ℤ × ℤ} {a b : ℝ} (ha : (I.1 : ℝ) ≤ a ∧ a ≤ I.2 ∨ (I.2 : ℝ) ≤ a ∧ a ≤ I.1)
    (hb : (J.1 : ℝ) ≤ b ∧ b ≤ J.2) : (mulLow I J : ℝ) ≤ a * b := by
  have key : ∀ {p : ℝ}, min (p * J.1) (p * J.2) ≤ p * b := fun {p} => by
    rcases le_total 0 p with hp | hp
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hb.1 hp)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hb.2 hp)
  simp only [mulLow, Int.cast_min, Int.cast_mul]
  rcases le_total 0 b with hb0 | hb0 <;> rcases ha with h | h
  · exact (min_le_left _ _).trans (key.trans (mul_le_mul_of_nonneg_right h.1 hb0))
  · exact (min_le_right _ _).trans (key.trans (mul_le_mul_of_nonneg_right h.1 hb0))
  · exact (min_le_right _ _).trans (key.trans (mul_le_mul_of_nonpos_right h.2 hb0))
  · exact (min_le_left _ _).trans (key.trans (mul_le_mul_of_nonpos_right h.2 hb0))

/-- The numerator is bounded from the two parts, the second one by its square. -/
theorem nonneg_of_parts {R p q T u lo hi V : ℝ} (hp : 0 ≤ p) (hT : p ≤ T)
    (hT' : T ≤ q) (hlo : 0 ≤ lo) (hu : lo ≤ u) (hu' : u ≤ hi)
    (hV : V ^ 2 = T ^ 2 * (u * (u + 2 ^ 71)))
    (h : (0 ≤ V ∧ (0 ≤ R ∨ R ^ 2 ≤ p ^ 2 * (lo * (lo + 2 ^ 71)))) ∨
      (0 ≤ R ∧ q ^ 2 * (hi * (hi + 2 ^ 71)) ≤ R ^ 2)) : 0 ≤ R + V := by
  have h2 : T ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (hp.trans hT) hT' 2
  have h1 : p ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hp hT 2
  have g1 : lo * (lo + 2 ^ 71) ≤ u * (u + 2 ^ 71) :=
    mul_le_mul hu (by linarith) (by positivity) (hlo.trans hu)
  have g2 : u * (u + 2 ^ 71) ≤ hi * (hi + 2 ^ 71) :=
    mul_le_mul hu' (by linarith) (by linarith) (by linarith)
  rcases h with ⟨hV0, h | h⟩ | ⟨hR, h⟩
  · linarith
  · have := (abs_le_of_sq_le_sq (h.trans ((mul_le_mul h1 g1 (by positivity) (sq_nonneg T)).trans_eq
      hV.symm)) hV0)
    linarith [neg_abs_le R]
  · have := abs_le_of_sq_le_sq ((hV.trans_le (mul_le_mul h2 g2
      (mul_nonneg (hlo.trans hu) (by linarith)) (sq_nonneg q))).trans h) hR
    linarith [neg_abs_le V]

/-- The bounds of the second derivatives hold. -/
theorem weight_mul_lineCurvature_le (j : Fin 4) {β a : ℝ}
    (hβ : ((contourOffset j).1 : ℝ) ≤ β * 2 ^ 20 ∧ β * 2 ^ 20 ≤ (contourOffset j).2)
    (ha : (argStart j : ℝ) / 256 ≤ a) (ha' : a ≤ (argStop j : ℝ) / 256)
    (hD : 0 < Real.cosh (2 * π * (β + 3 / 4 * a)) - Real.cos (2 * π * a)) :
    (argWeight j : ℝ) * lineCurvature (3 / 4) β a ≤ (weightBound j : ℝ) / 10 := by
  obtain ⟨r1, r2, r3⟩ : -128 ≤ argStart j ∧ argStop j ≤ 256 ∧ argStart j < argStop j := by
    fin_cases j <;> norm_num [argStart, argStop]
  obtain ⟨i, hi1, hi2, hia, hia'⟩ : ∃ i : ℤ, argStart j ≤ i ∧ i < argStop j ∧
      (i : ℝ) ≤ a * 256 ∧ a * 256 ≤ i + 1 := by
    rcases lt_or_ge ⌊a * 256⌋ (argStop j) with h | h
    · exact ⟨⌊a * 256⌋, Int.le_floor.2 (by linarith), h, Int.floor_le _,
        (Int.lt_floor_add_one _).le⟩
    · have : (argStop j : ℝ) ≤ a * 256 := (Int.cast_le.2 h).trans (Int.floor_le _)
      exact ⟨argStop j - 1, by omega, by omega, by push_cast; linarith, by push_cast; linarith⟩
  have hc := check_steps j
  rw [List.all_eq_true] at hc
  have hc := hc (i - argStart j).toNat (List.mem_range.2 (by omega))
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at hc
  set b := β + 3 / 4 * a with hb
  have hb1 : ((contourOffset j).1 : ℝ) + 3072 * i ≤ b * 2 ^ 20 := by linarith [hβ.1]
  have hb2 : b * 2 ^ 20 ≤ ((contourOffset j).2 : ℝ) + 3072 * (i + 1) := by linarith [hβ.2]
  simp only [stepPasses] at hc
  set H : ℤ × ℤ := ((contourOffset j).1 + 3072 * i, (contourOffset j).2 + 3072 * (i + 1)) with hH
  have hH1 : (H.1 : ℝ) ≤ b * 2 ^ 20 := by simp only [hH]; push_cast; exact hb1
  have hH2 : b * 2 ^ 20 ≤ (H.2 : ℝ) := by simp only [hH]; push_cast; exact hb2
  split at hc
  · simp at hc
  rename_i e he
  have w1 : (((absRange H).1 * 8 : ℕ) : ℝ) ≤ |b| * heightUnit := by
    have : (((max (max H.1 (-H.2)) 0).toNat : ℕ) : ℝ) ≤ |b| * 2 ^ 20 := by
      rw [show (((max (max H.1 (-H.2)) 0).toNat : ℕ) : ℝ) = ((max (max H.1 (-H.2)) 0 : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (le_max_right _ _)]
      push_cast
      refine max_le (max_le ?_ ?_) (by positivity)
      · linarith [le_abs_self b]
      · linarith [neg_abs_le b]
    rw [show ((heightUnit : ℕ) : ℝ) = 2 ^ 20 * 8 by norm_num [heightUnit]]
    simp only [absRange]
    push_cast
    linarith
  have w2 : |b| * heightUnit ≤ (((absRange H).2 * 8 : ℕ) : ℝ) := by
    have : |b| * 2 ^ 20 ≤ ((max (-H.1) H.2 : ℤ) : ℝ) := by
      push_cast
      rcases le_total 0 b with h | h
      · rw [abs_of_nonneg h]; exact le_max_of_le_right (by linarith)
      · rw [abs_of_nonpos h]; exact le_max_of_le_left (by linarith)
    have h2 : ((max (-H.1) H.2 : ℤ) : ℝ) ≤ (((max (-H.1) H.2).toNat : ℕ) : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    rw [show ((heightUnit : ℕ) : ℝ) = 2 ^ 20 * 8 by norm_num [heightUnit]]
    simp only [absRange]
    push_cast at this h2 ⊢
    linarith
  obtain ⟨⟨e1, e2⟩, e0⟩ := heightBounds_mem he w1 w2
  rw [show ((GridTable.unit : ℕ) : ℝ) = 2 ^ 30 by norm_num [GridTable.unit]] at e1 e2
  obtain ⟨s1, s2⟩ := sine_mem_step (i := i) (θ := 2 * π * a) (by omega) (by omega)
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  obtain ⟨d1, d2⟩ := sine_mem_step (i := i + 64) (θ := 2 * π * a + π / 2) (by omega) (by omega)
    (by push_cast; nlinarith [Real.pi_pos]) (by push_cast; nlinarith [Real.pi_pos])
  rw [Real.sin_add_pi_div_two] at d1 d2
  obtain ⟨p1, p2⟩ := pi_bounds
  have hp0 : (0 : ℝ) ≤ piDown := by norm_num [piDown]
  have he0 : (0 : ℝ) ≤ e.1 := Int.cast_nonneg e0
  set S := Real.sin (2 * π * a)
  set C := Real.cos (2 * π * a)
  set W := Real.cosh (2 * π * b)
  set Z := Real.sinh (2 * π * b)
  have hW : W - 1 = π * heightTerm b := by
    simp only [heightTerm, W]
    field_simp
  -- the scaled difference of the hyperbolic and the circular cosine
  have g1 : ((piDown * e.1 + (GridTable.unit - (sineAt (i + 64)).2 - sineStep) * 2 ^ 40 : ℤ) : ℝ) ≤
      (W - C) * 2 ^ 70 := by
    push_cast [show ((GridTable.unit : ℕ) : ℤ) = 2 ^ 30 by norm_num [GridTable.unit]]
    have := mul_le_mul p1 e1 he0 (by positivity)
    push_cast at d2
    linarith
  have g2 : (W - C) * 2 ^ 70 ≤
      ((piUp * e.2 + (GridTable.unit - (sineAt (i + 64)).1 + sineStep) * 2 ^ 40 : ℤ) : ℝ) := by
    push_cast [show ((GridTable.unit : ℕ) : ℤ) = 2 ^ 30 by norm_num [GridTable.unit]]
    have := mul_le_mul p2 e2 (mul_nonneg (heightTerm_nonneg b) (by positivity))
      (hp0.trans (p1.trans p2))
    push_cast at d1
    linarith
  set c : ℤ := argWeight j
  set B : ℤ := weightBound j
  set R : ℤ := mulLow (70 * c * piDown, 70 * c * piUp)
      ((sineAt i).1 - sineStep, (sineAt i).2 + sineStep) +
    min (16 * B * (piDown * e.1 + (GridTable.unit - (sineAt (i + 64)).2 - sineStep) * 2 ^ 40))
      (16 * B * (piUp * e.2 + (GridTable.unit - (sineAt (i + 64)).1 + sineStep) * 2 ^ 40))
  have hR : (R : ℝ) ≤ (70 * (c : ℝ) * π * S + 16 * B * (W - C)) * 2 ^ 70 := by
    have k1 := mulLow_le (I := (70 * c * piDown, 70 * c * piUp))
      (J := ((sineAt i).1 - sineStep, (sineAt i).2 + sineStep)) (a := 70 * (c : ℝ) * (π * 2 ^ 40))
      (by
        push_cast
        rcases le_total 0 (c : ℝ) with h | h
        · exact .inl ⟨mul_le_mul_of_nonneg_left p1 (by positivity),
            mul_le_mul_of_nonneg_left p2 (by positivity)⟩
        · exact .inr ⟨mul_le_mul_of_nonpos_left p2 (by linarith),
            mul_le_mul_of_nonpos_left p1 (by linarith)⟩) ⟨s1, s2⟩
    simp only [R]
    rw [Int.cast_add, Int.cast_min]
    rw [Int.cast_mul (16 * B), Int.cast_mul (16 * B)]
    rcases le_total (0 : ℝ) ((16 * B : ℤ) : ℝ) with h | h
    · have k2 := (min_le_left _ (((16 * B : ℤ) : ℝ) *
        ((piUp * e.2 + (GridTable.unit - (sineAt (i + 64)).1 + sineStep) * 2 ^ 40 : ℤ) : ℝ))).trans
        (mul_le_mul_of_nonneg_left g1 h)
      push_cast at k1 k2 ⊢
      linarith
    · have k2 := (min_le_right (((16 * B : ℤ) : ℝ) *
        ((piDown * e.1 + (GridTable.unit - (sineAt (i + 64)).2 - sineStep) * 2 ^ 40 : ℤ) : ℝ))
          _).trans (mul_le_mul_of_nonpos_left g2 h)
      push_cast at k1 k2 ⊢
      linarith
  have hZ : (Z * 2 ^ 70) ^ 2 =
      π * heightTerm b * 2 ^ 70 * (π * heightTerm b * 2 ^ 70 + 2 ^ 71) := by
    have := Real.cosh_sq_sub_sinh_sq (2 * π * b)
    have hW2 : W = 1 + π * heightTerm b := by linarith
    simp only [W] at hW2
    rw [hW2] at this
    linear_combination (-(2 : ℝ) ^ 140) * this
  set u := π * heightTerm b * 2 ^ 70
  have u1 : ((piDown * e.1 : ℤ) : ℝ) ≤ u := by
    push_cast
    linarith [mul_le_mul p1 e1 he0 (by positivity : (0 : ℝ) ≤ π * 2 ^ 40)]
  have u2 : u ≤ ((piUp * e.2 : ℤ) : ℝ) := by
    push_cast
    linarith [mul_le_mul p2 e2 (mul_nonneg (heightTerm_nonneg b) (by positivity))
      (hp0.trans (p1.trans p2))]
  have u0 : 0 ≤ ((piDown * e.1 : ℤ) : ℝ) := by push_cast; positivity
  set V := 240 * (c : ℝ) * (π * 2 ^ 40) * (Z * 2 ^ 70) with hVdef
  have hV2 : V ^ 2 = (240 * |(c : ℝ)| * (π * 2 ^ 40)) ^ 2 * (u * (u + 2 ^ 71)) := by
    rw [← hZ, hVdef]
    simp only [mul_pow, sq_abs]
  have hsq : (240 * |(c : ℝ)| * (piDown : ℝ)) ^ 2 = (((240 * c * piDown) ^ 2 : ℤ) : ℝ) ∧
      (240 * |(c : ℝ)| * (piUp : ℝ)) ^ 2 = (((240 * c * piUp) ^ 2 : ℤ) : ℝ) := by
    constructor <;> push_cast <;> simp only [mul_pow, sq_abs]
  have key : 0 ≤ (R : ℝ) * 2 ^ 40 + V := by
    refine nonneg_of_parts (p := 240 * |(c : ℝ)| * piDown) (q := 240 * |(c : ℝ)| * piUp)
      (lo := ((piDown * e.1 : ℤ) : ℝ)) (hi := ((piUp * e.2 : ℤ) : ℝ))
      (by positivity)
      (mul_le_mul_of_nonneg_left p1 (by positivity)) (mul_le_mul_of_nonneg_left p2 (by positivity))
      u0 u1 u2 hV2 ?_
    rw [hsq.1, hsq.2]
    split_ifs at hc with hsign
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      refine .inl ⟨?_, hc.imp (fun h => ?_) fun h => ?_⟩
      · have hP : 0 ≤ 240 * (π * 2 ^ 40) := by positivity
        have hZ0 : 0 ≤ (c : ℝ) * Z := by
          rcases hsign with ⟨hc0, h0⟩ | ⟨hc0, h0⟩
          · have h0' : (0 : ℝ) ≤ H.1 := Int.cast_nonneg h0
            have : 0 ≤ b := by linarith
            exact mul_nonneg (Int.cast_nonneg hc0) (Real.sinh_nonneg_iff.2 (by positivity))
          · have h0' : (H.2 : ℝ) ≤ 0 := Int.cast_nonpos.2 h0
            exact mul_nonneg_of_nonpos_of_nonpos (Int.cast_nonpos.2 hc0)
              (Real.sinh_nonpos_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity)
                (by linarith)))
        rw [hVdef, show 240 * (c : ℝ) * (π * 2 ^ 40) * (Z * 2 ^ 70) =
          240 * (π * 2 ^ 40) * (c * Z) * 2 ^ 70 by ring]
        positivity
      · exact mul_nonneg (Int.cast_nonneg h) (by positivity)
      · have := (Int.cast_le (R := ℝ)).2 h
        push_cast at this ⊢
        rw [mul_pow, ← pow_mul]
        norm_num at this ⊢
        exact this
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine .inr ⟨mul_nonneg (Int.cast_nonneg hc.1) (by positivity), ?_⟩
      have := (Int.cast_le (R := ℝ)).2 hc.2
      push_cast at this ⊢
      rw [mul_pow (R : ℝ), ← pow_mul]
      norm_num at this ⊢
      exact this
  rw [lineCurvature, ← hb, mul_div_assoc', div_le_div_iff₀ hD (by norm_num)]
  have key' := add_le_add (mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ 2 ^ 40))
    (le_refl V)
  rw [hVdef] at key key'
  have := key.trans key'
  rw [show 1 - (3 / 4 : ℝ) ^ 2 = 7 / 16 by norm_num]
  simp only [S, C, W, Z, B, c] at this ⊢
  linarith

end VolumeConjecture.Expansion.SevenTwo
