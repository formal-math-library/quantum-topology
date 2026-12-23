import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CapStack
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Picture
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The unit circle moved round the stack

The flat circle round the lines of the stack of cubes in the collar is seen beside the unit
circle as a circle to which the unit circle, run clockwise, is moved by a motion fixed near
whatever meets the shell at these radii only in the radial lines. The straight deformation works:
the stereographic coordinates of the flat circle increase with those of the disc it bounds.

## Main results

* `Canon.CircleSurgery.exists_ambientIsotopy_capCircle`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.CircleSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The length of `(σ, -1, η)`. -/
private def dirLen (σ η : ℝ) : ℝ := √(1 + σ ^ 2 + η ^ 2)

/-- The denominator of the stereographic projection of the direction of `(σ, -1, η)`. -/
private def dirDen (σ η : ℝ) : ℝ := dirLen σ η + η

private lemma dirLen_pos (σ η : ℝ) : 0 < dirLen σ η := sqrt_pos.2 (by positivity)

private lemma sq_dirLen (σ η : ℝ) : dirLen σ η ^ 2 = 1 + σ ^ 2 + η ^ 2 :=
  sq_sqrt (by positivity)

private lemma one_le_dirLen (σ η : ℝ) : 1 ≤ dirLen σ η :=
  one_le_sqrt.2 (by nlinarith [sq_nonneg σ, sq_nonneg η])

private lemma dirDen_pos (σ η : ℝ) : 0 < dirDen σ η := by
  have h : |η| < dirLen σ η := by
    rw [dirLen, ← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg η) (by nlinarith [sq_nonneg σ])
  rw [dirDen]
  linarith [neg_abs_le η]

private lemma quad_bound {k k' A B m : ℝ} (hk0 : 0 < k') (hkk : k' ≤ k) (hm : 19 / 20 ≤ m)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    k' / 2 * (A ^ 2 + B ^ 2) ≤
      k * (A * A) * m - 1 / 20 * (k' * (11 / 10 * (1 / 20) * A + 21 / 20 * B)) * A +
        (k' * (B * B) + -(1 / 20 * (k' * (11 / 10 * A + B))) * B) := by
  have q : k' * (A * A) * (19 / 20) ≤ k * (A * A) * m :=
    mul_le_mul (mul_le_mul_of_nonneg_right hkk (mul_nonneg hA hA)) hm (by norm_num)
      (mul_nonneg (hk0.le.trans hkk) (mul_nonneg hA hA))
  nlinarith [mul_nonneg hk0.le (sq_nonneg (A - B)), mul_nonneg hk0.le (mul_nonneg hA hA),
    mul_nonneg hk0.le (mul_nonneg hB hB)]

/-- The stereographic coordinates of the direction increase with the pair that gives it. -/
private lemma dir_monotone {k k' : ℝ} (hk : k' ∈ Ioc (0 : ℝ) k) (hk2 : k ≤ 1 / 20)
    (hk3 : k ≤ 11 / 10 * k') {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ^ 2 + b₁ ^ 2 ≤ 1)
    (h₂ : a₂ ^ 2 + b₂ ^ 2 ≤ 1) :
    k' / 4 * ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) ≤
      (k * a₁ / dirDen (k * a₁) (k' * b₁) - k * a₂ / dirDen (k * a₂) (k' * b₂)) * (a₁ - a₂) +
        (-(1 / dirDen (k * a₁) (k' * b₁)) - -(1 / dirDen (k * a₂) (k' * b₂))) * (b₁ - b₂) := by
  obtain ⟨hk0, hkk⟩ := hk
  have hkp : 0 < k := hk0.trans_le hkk
  have hb : ∀ {K a b : ℝ}, 0 ≤ K → K ≤ 1 / 20 → a ^ 2 + b ^ 2 ≤ 1 →
      |K * a| ≤ 1 / 20 ∧ |K * b| ≤ 1 / 20 := by
    intro K a b hK hK' hab
    have ha : |a| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hb : |b| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [abs_mul, abs_mul, abs_of_nonneg hK]
    exact ⟨le_trans (mul_le_of_le_one_right hK ha) hK', le_trans (mul_le_of_le_one_right hK hb) hK'⟩
  set σ₁ := k * a₁ with hσ₁
  set σ₂ := k * a₂ with hσ₂
  set η₁ := k' * b₁ with hη₁
  set η₂ := k' * b₂ with hη₂
  have s₁ : |σ₁| ≤ 1 / 20 := (hb hkp.le hk2 h₁).1
  have s₂ : |σ₂| ≤ 1 / 20 := (hb hkp.le hk2 h₂).1
  have t₁ : |η₁| ≤ 1 / 20 := (hb hk0.le (hkk.trans hk2) h₁).2
  have t₂ : |η₂| ≤ 1 / 20 := (hb hk0.le (hkk.trans hk2) h₂).2
  set da := a₁ - a₂ with hda
  set db := b₁ - b₂ with hdb
  set m₁ := dirDen σ₁ η₁ with hm₁
  set m₂ := dirDen σ₂ η₂ with hm₂
  have hup : ∀ {σ η : ℝ}, |σ| ≤ 1 / 20 → |η| ≤ 1 / 20 →
      19 / 20 ≤ dirDen σ η ∧ dirDen σ η ≤ 11 / 10 := by
    intro σ η hσ hη
    have := one_le_dirLen σ η
    obtain ⟨e1, e2⟩ := abs_le.1 hη
    refine ⟨by rw [dirDen]; linarith, ?_⟩
    have : dirLen σ η ≤ 21 / 20 := by
      rw [dirLen, sqrt_le_left (by norm_num)]
      nlinarith [sq_abs σ, sq_abs η, abs_nonneg σ, abs_nonneg η]
    rw [dirDen]; linarith
  obtain ⟨l₁, u₁⟩ := hup s₁ t₁
  obtain ⟨l₂, u₂⟩ := hup s₂ t₂
  -- the difference of the lengths
  set dR := dirLen σ₁ η₁ - dirLen σ₂ η₂ with hdR
  have hR : |dR| ≤ 1 / 20 * (k * |da| + k' * |db|) := by
    have hsum : 2 ≤ dirLen σ₁ η₁ + dirLen σ₂ η₂ := by
      linarith [one_le_dirLen σ₁ η₁, one_le_dirLen σ₂ η₂]
    have e : dR * (dirLen σ₁ η₁ + dirLen σ₂ η₂) =
        (σ₁ + σ₂) * (k * da) + (η₁ + η₂) * (k' * db) := by
      linear_combination sq_dirLen σ₁ η₁ - sq_dirLen σ₂ η₂
    have h : |dR| * (dirLen σ₁ η₁ + dirLen σ₂ η₂) ≤ 1 / 10 * (k * |da| + k' * |db|) := by
      rw [← abs_of_nonneg (show 0 ≤ dirLen σ₁ η₁ + dirLen σ₂ η₂ by linarith), ← abs_mul, e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hkp, abs_of_pos hk0, mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exacts [(abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg dR)]
  have hdm : m₁ - m₂ = k' * db + dR := by
    simp only [hm₁, hm₂, hdR, dirDen, hη₁, hη₂, hdb]; ring
  -- the cross terms
  have hA := abs_nonneg da
  have hB := abs_nonneg db
  have hm : |m₁ - m₂| ≤ k' * (11 / 10 * (1 / 20) * |da| + 21 / 20 * |db|) := by
    rw [hdm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hk0]
    nlinarith [mul_le_mul_of_nonneg_right hk3 hA]
  have key : k' / 2 * (da ^ 2 + db ^ 2) ≤
      (σ₁ * m₂ - σ₂ * m₁) * da + (m₁ - m₂) * db := by
    have e : (σ₁ * m₂ - σ₂ * m₁) * da + (m₁ - m₂) * db =
        k * (da * da) * m₂ - σ₂ * (m₁ - m₂) * da + (k' * (db * db) + dR * db) := by
      linear_combination db * hdm
    have c₁ : σ₂ * (m₁ - m₂) * da ≤ 1 / 20 * (k' * (11 / 10 * (1 / 20) * |da| + 21 / 20 * |db|)) *
        |da| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul s₂ hm (abs_nonneg _) (by norm_num)) hA
    have c₂ : -(1 / 20 * (k' * (11 / 10 * |da| + |db|))) * |db| ≤ dR * db := by
      refine le_trans ?_ (neg_abs_le _)
      rw [abs_mul, neg_mul, neg_le_neg_iff]
      refine mul_le_mul_of_nonneg_right (hR.trans ?_) hB
      nlinarith [mul_le_mul_of_nonneg_right hk3 hA]
    have q := quad_bound hk0 hkk l₂ hA hB
    rw [abs_mul_abs_self da, abs_mul_abs_self db, sq_abs, sq_abs] at q
    linarith
  have hp : 0 < m₁ * m₂ := mul_pos (by linarith) (by linarith)
  have heq : (σ₁ / m₁ - σ₂ / m₂) * da + (-(1 / m₁) - -(1 / m₂)) * db =
      ((σ₁ * m₂ - σ₂ * m₁) * da + (m₁ - m₂) * db) / (m₁ * m₂) := by
    have : m₁ ≠ 0 := by linarith
    have : m₂ ≠ 0 := by linarith
    field_simp
    ring
  rw [heq, le_div_iff₀ hp]
  refine le_trans ?_ key
  have : m₁ * m₂ ≤ 2 := (mul_le_mul u₁ u₂ (by linarith) (by norm_num)).trans (by norm_num)
  calc k' / 4 * (da ^ 2 + db ^ 2) * (m₁ * m₂) ≤ k' / 4 * (da ^ 2 + db ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = k' / 2 * (da ^ 2 + db ^ 2) := by ring

/-- The coordinates across of a point of the window. -/
private lemma boxShell_coord (x : E3) :
    boxShell x 0 = x 0 * (‖boxShell x‖ + boxShell x 2) ∧
      boxShell x 1 = x 1 * (‖boxShell x‖ + boxShell x 2) := by
  have hN : (1 + (x 0 * x 0 + x 1 * x 1) : ℝ) ≠ 0 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  rw [norm_boxShell]
  constructor <;>
    simp [boxShell, polarVec, sphereVec, windowPoint, Complex.normSq_apply] <;>
    field_simp <;> ring

section Target

/-- The factor of the circle round the stack across, and along the depth. -/
private def depthScale (c : ℝ) : ℝ := c / stackDepth 0

private lemma lt_stackDepth_zero : 27 / 25 < stackDepth 0 := by
  have h : Skein.Torus.squash (-3) < -(21 / 10) := by
    have hw : Skein.Torus.squashWeight (-3) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    have hs : √(1 + (-3 : ℝ) ^ 2) < 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
    simp only [Skein.Torus.squash, hw, zero_mul, sub_zero, one_mul, zero_add,
      Skein.Torus.squashTail]
    rw [div_lt_iff₀ (by positivity)]
    norm_num at hs ⊢
    linarith
  simp only [stackDepth, profileDepth, zero_sub]
  linarith

private lemma depthScale_mem {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 20)) :
    depthScale c ∈ Ioc 0 c ∧ c ≤ 11 / 10 * depthScale c := by
  obtain ⟨-, hu⟩ := stackDepth_mem 0
  have hl := lt_stackDepth_zero
  have h0 : 0 < stackDepth 0 := by linarith
  refine ⟨⟨div_pos hc.1 h0, div_le_self hc.1.le (by linarith)⟩, ?_⟩
  rw [depthScale, ← mul_div_assoc, le_div_iff₀ h0]
  nlinarith [hc.1]

/-- The angle of the radius at a point of the circle round the stack. -/
private def circleAngle (c a b : ℝ) : ℝ :=
  log (11 / 10 * stackDepth 0 * dirLen (c * a) (depthScale c * b))

/-- The first stereographic coordinate of a point of the circle round the stack. -/
private def targetRe (c a b : ℝ) : ℝ := c * a / dirDen (c * a) (depthScale c * b)

/-- The second stereographic coordinate of a point of the circle round the stack. -/
private def targetIm (c a b : ℝ) : ℝ := -(1 / dirDen (c * a) (depthScale c * b))

/-- The height in the window of a point of the circle round the stack. -/
private def targetTime (c a b : ℝ) : ℝ := tan (circleAngle c a b / 2 - π / 2)

private lemma circleAngle_mem {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 20)) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 ≤ 1) : circleAngle c a b ∈ Ioo 0 π ∧
      27 / 25 * (11 / 10) < exp (circleAngle c a b) ∧ exp (circleAngle c a b) < 3 / 2 := by
  obtain ⟨⟨hk0, hkk⟩, -⟩ := depthScale_mem hc
  obtain ⟨-, hu⟩ := stackDepth_mem 0
  have hl := lt_stackDepth_zero
  set k' := depthScale c
  have h1 := one_le_dirLen (c * a) (k' * b)
  have h2 : dirLen (c * a) (k' * b) ≤ 21 / 20 := by
    have hkc : k' ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hk0.le hkk 2
    have hc2 : c ^ 2 ≤ (1 / 20) ^ 2 := pow_le_pow_left₀ hc.1.le hc.2 2
    rw [dirLen, sqrt_le_left (by norm_num), mul_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hkc (sq_nonneg b),
      mul_le_mul_of_nonneg_left hab (sq_nonneg c)]
  have hlo : 27 / 25 * (11 / 10) < 11 / 10 * stackDepth 0 * dirLen (c * a) (k' * b) := by
    nlinarith
  have hhi : 11 / 10 * stackDepth 0 * dirLen (c * a) (k' * b) < 3 / 2 := by nlinarith
  have hp : 0 < 11 / 10 * stackDepth 0 * dirLen (c * a) (k' * b) := by linarith
  rw [circleAngle, exp_log hp]
  refine ⟨⟨log_pos (by linarith), ?_⟩, hlo, hhi⟩
  linarith [log_le_sub_one_of_pos hp, two_le_pi]

private lemma angle_windowTime {θ : ℝ} (h : θ ∈ Ioo 0 π) :
    2 * π * windowTime (tan (θ / 2 - π / 2)) = θ := by
  rw [windowTime, arctan_tan (by linarith [h.1]) (by linarith [h.2, pi_pos])]
  field_simp
  ring

private lemma boxShell_target {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 20)) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 ≤ 1) :
    boxShell !₂[targetRe c a b, targetIm c a b, targetTime c a b] =
      capStack (4 / 3 * c) !₂[3 / 4 * a, 0, 3 / 4 * b] := by
  obtain ⟨hθ, hlo, -⟩ := circleAngle_mem hc hab
  have hD : 0 < stackDepth 0 := by linarith [lt_stackDepth_zero]
  have hd := dirDen_pos (c * a) (depthScale c * b)
  have hR := dirLen_pos (c * a) (depthScale c * b)
  have hsq := sq_dirLen (c * a) (depthScale c * b)
  have h34 : |3 / 4 * a| ≤ 1 ∧ |3 / 4 * b| ≤ 1 :=
    ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  have hexp : exp (2 * π * windowTime (targetTime c a b)) =
      11 / 10 * stackDepth 0 * dirLen (c * a) (depthScale c * b) := by
    rw [targetTime, angle_windowTime hθ, circleAngle, exp_log]
    positivity
  rw [capStack_apply]
  set σ := c * a with hσ
  set η := depthScale c * b with hη
  have hn : 1 + (targetRe c a b * targetRe c a b + targetIm c a b * targetIm c a b) =
      2 * dirLen σ η / dirDen σ η := by
    simp only [targetRe, targetIm, ← hσ, ← hη]
    field_simp
    rw [dirDen]
    linear_combination (-1 : ℝ) * hsq
  have hb' : stackDepth 0 * η = c * b := by
    simp only [hη, depthScale]
    field_simp
  ext i
  fin_cases i <;>
    simp [boxShell, polarVec, sphereVec, windowPoint, Complex.normSq_apply, hexp, hn,
      Skein.Torus.squash_eq_self h34.1, Skein.Torus.squash_eq_self h34.2]
  · simp only [targetRe, ← hσ, ← hη]
    field_simp
    rw [hσ]; ring
  · simp only [targetIm, ← hσ, ← hη]
    field_simp
    ring
  · rw [show 1 - (targetRe c a b * targetRe c a b + targetIm c a b * targetIm c a b) =
      2 - 2 * dirLen σ η / dirDen σ η by linarith [hn]]
    field_simp
    rw [dirDen]
    linear_combination (10 : ℝ) * hb'

end Target

section Family

/-- The first coordinate over the height of the moving circle. -/
private def circleRe (c τ a b : ℝ) : ℝ := (1 - τ) * a + τ * targetRe c a b

/-- The second coordinate over the height of the moving circle. -/
private def circleIm (c τ a b : ℝ) : ℝ := (1 - τ) * b + τ * targetIm c a b

/-- The denominator of the moving circle. -/
private def circleDen (c τ a b : ℝ) : ℝ :=
  √(τ ^ 2 + circleRe c τ a b ^ 2 + circleIm c τ a b ^ 2) - τ * cos (circleAngle c a b)

/-- The circle moving from the unit circle round the stack, at the point `(a, b)`. -/
private def circlePoint (c τ a b : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (circleDen c τ a b)⁻¹ •
    !₂[circleRe c τ a b, circleIm c τ a b, -(τ * sin (circleAngle c a b))]

/-- The moving circle. -/
private def circlePath (c τ u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  circlePoint c τ (cos (2 * π * u)) (-sin (2 * π * u))

variable {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 20))

include hc in
private lemma circle_monotone {τ a₁ b₁ a₂ b₂ : ℝ} (h0 : 0 ≤ τ) (h₁ : a₁ ^ 2 + b₁ ^ 2 ≤ 1)
    (h₂ : a₂ ^ 2 + b₂ ^ 2 ≤ 1) :
    ((1 - τ) + τ * (depthScale c / 4)) * ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) ≤
      (circleRe c τ a₁ b₁ - circleRe c τ a₂ b₂) * (a₁ - a₂) +
        (circleIm c τ a₁ b₁ - circleIm c τ a₂ b₂) * (b₁ - b₂) := by
  obtain ⟨hk, hk3⟩ := depthScale_mem hc
  have h := mul_le_mul_of_nonneg_left (dir_monotone hk hc.2 hk3 h₁ h₂) h0
  simp only [circleRe, circleIm, targetRe, targetIm]
  linarith

include hc in
private lemma factor_pos {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    0 < (1 - τ) + τ * (depthScale c / 4) := by
  rcases h0.eq_or_lt with rfl | h
  · norm_num
  · nlinarith [(depthScale_mem hc).1.1]

private lemma sq_circle (u : ℝ) : cos (2 * π * u) ^ 2 + (-sin (2 * π * u)) ^ 2 ≤ 1 := by
  rw [neg_sq, cos_sq_add_sin_sq]

private lemma circlePath_zero (c u : ℝ) :
    circlePath c 0 u = !₂[cos (2 * π * u), -sin (2 * π * u), 0] := by
  simp [circlePath, circlePoint, circleDen, circleRe, circleIm]

private lemma circle_sq_pos (c τ u : ℝ) :
    0 < τ ^ 2 + circleRe c τ (cos (2 * π * u)) (-sin (2 * π * u)) ^ 2 +
      circleIm c τ (cos (2 * π * u)) (-sin (2 * π * u)) ^ 2 := by
  rcases eq_or_ne τ 0 with rfl | h
  · simp [circleRe, circleIm]
  · positivity

include hc in
private lemma circleDen_pos {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) :
    0 < circleDen c τ (cos (2 * π * u)) (-sin (2 * π * u)) := by
  rcases hτ.eq_or_lt with rfl | hτ
  · simp [circleDen, circleRe, circleIm]
  · obtain ⟨hθ, -⟩ := circleAngle_mem hc (sq_circle u)
    have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    set θ := circleAngle c (cos (2 * π * u)) (-sin (2 * π * u)) with hθd
    have hcos : cos θ < 1 := by nlinarith [sin_sq_add_cos_sq θ]
    have hle : τ ≤ √(τ ^ 2 + circleRe c τ (cos (2 * π * u)) (-sin (2 * π * u)) ^ 2 +
        circleIm c τ (cos (2 * π * u)) (-sin (2 * π * u)) ^ 2) :=
      le_sqrt_of_sq_le (by
        nlinarith [sq_nonneg (circleRe c τ (cos (2 * π * u)) (-sin (2 * π * u))),
          sq_nonneg (circleIm c τ (cos (2 * π * u)) (-sin (2 * π * u)))])
    rw [circleDen, ← hθd]
    nlinarith

include hc in
private lemma circlePoint_eq_boxSpace {τ a b : ℝ} (hτ : 0 < τ) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    circlePoint c τ a b =
      boxSpace !₂[circleRe c τ a b / τ, circleIm c τ a b / τ, targetTime c a b] := by
  obtain ⟨hθ, -⟩ := circleAngle_mem hc hab
  have hw : 2 * π * windowTime (targetTime c a b) = circleAngle c a b := angle_windowTime hθ
  set U := circleRe c τ a b
  set W := circleIm c τ a b
  have hs : √(τ ^ 2 + U ^ 2 + W ^ 2) = τ * √(1 + (U / τ * (U / τ) + W / τ * (W / τ))) := by
    conv_rhs => rw [← sqrt_sq hτ.le, ← sqrt_mul (sq_nonneg τ), sqrt_sq hτ.le]
    congr 1
    field_simp
    ring
  rw [circlePoint, circleDen, hs, ← mul_sub, mul_inv, boxSpace, windowSpace]
  ext i
  fin_cases i <;> simp [windowPoint, Complex.normSq_apply, hw, U, W] <;> field_simp

include hc in
private lemma contDiff_circlePath :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => circlePath c (smoothTransition p.1) p.2 := by
  set τ := fun p : ℝ × ℝ => smoothTransition p.1
  have hτ : ContDiff ℝ ∞ τ := smoothTransition.contDiff.comp contDiff_fst
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * π * p.2 := contDiff_const.mul contDiff_snd
  set A := fun p : ℝ × ℝ => cos (2 * π * p.2)
  set B := fun p : ℝ × ℝ => -sin (2 * π * p.2)
  have hA : ContDiff ℝ ∞ A := hw.cos
  have hB : ContDiff ℝ ∞ B := hw.sin.neg
  have hσ : ContDiff ℝ ∞ fun p => c * A p := contDiff_const.mul hA
  have hη : ContDiff ℝ ∞ fun p => depthScale c * B p := contDiff_const.mul hB
  have hR : ContDiff ℝ ∞ fun p => dirLen (c * A p) (depthScale c * B p) :=
    ((contDiff_const.add (hσ.pow 2)).add (hη.pow 2)).sqrt fun p => by positivity
  have hD : ContDiff ℝ ∞ fun p => dirDen (c * A p) (depthScale c * B p) := hR.add hη
  have hD0 : ∀ p, dirDen (c * A p) (depthScale c * B p) ≠ 0 := fun p => (dirDen_pos _ _).ne'
  have hθ : ContDiff ℝ ∞ fun p => circleAngle c (A p) (B p) :=
    (contDiff_const.mul hR).log fun p =>
      (mul_pos (mul_pos (by norm_num) (by linarith [lt_stackDepth_zero])) (dirLen_pos _ _)).ne'
  have hU : ContDiff ℝ ∞ fun p => circleRe c (τ p) (A p) (B p) :=
    ((contDiff_const.sub hτ).mul hA).add (hτ.mul (hσ.div hD hD0))
  have hW : ContDiff ℝ ∞ fun p => circleIm c (τ p) (A p) (B p) :=
    ((contDiff_const.sub hτ).mul hB).add (hτ.mul (contDiff_const.div hD hD0).neg)
  have hden : ContDiff ℝ ∞ fun p => circleDen c (τ p) (A p) (B p) :=
    ((((hτ.pow 2).add (hU.pow 2)).add (hW.pow 2)).sqrt fun p => (circle_sq_pos c _ _).ne').sub
      (hτ.mul hθ.cos)
  refine (hden.inv fun p => (circleDen_pos hc (smoothTransition.nonneg _) _).ne').smul
    (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  exacts [hU, hW, (hτ.mul hθ.sin).neg]

include hc in
private lemma circlePath_eq_imp {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {s t : ℝ}
    (h : circlePath c τ s = circlePath c τ t) : (s : UnitAddCircle) = t := by
  have hab : cos (2 * π * s) = cos (2 * π * t) ∧ sin (2 * π * s) = sin (2 * π * t) := by
    rcases h0.eq_or_lt with rfl | hτ
    · rw [circlePath_zero, circlePath_zero] at h
      exact ⟨by simpa using congrArg (fun q : E3 => q 0) h,
        by simpa using congrArg (fun q : E3 => q 1) h⟩
    rw [circlePath, circlePath, circlePoint_eq_boxSpace hc hτ (sq_circle s),
      circlePoint_eq_boxSpace hc hτ (sq_circle t)] at h
    have e := boxSpace_injective h
    have e0 := congrArg (fun q : E3 => q 0) e
    have e1 := congrArg (fun q : E3 => q 1) e
    simp [hτ.ne'] at e0 e1
    have hm := circle_monotone hc h0 (sq_circle s) (sq_circle t)
    rw [e0, e1] at hm
    simp only [sub_self, zero_mul, add_zero] at hm
    have hz := nonpos_of_mul_nonpos_right hm (factor_pos hc h0 h1)
    constructor <;> nlinarith [sq_nonneg (cos (2 * π * s) - cos (2 * π * t)),
      sq_nonneg (-sin (2 * π * s) - -sin (2 * π * t))]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hab.1 hab.2)
  refine (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩)
  have : s - t = k := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
  simp
  linarith

include hc in
private lemma deriv_circlePath_ne_zero {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (t : ℝ) :
    deriv (circlePath c τ) t ≠ 0 := by
  have hw : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  set A := fun u : ℝ => cos (2 * π * u) with hA
  set B := fun u : ℝ => -sin (2 * π * u) with hB
  have hA' : HasDerivAt A (-sin (2 * π * t) * (2 * π)) t := hw.cos
  have hB' : HasDerivAt B (-(cos (2 * π * t) * (2 * π))) t := hw.sin.neg
  set U := fun u => circleRe c τ (A u) (B u)
  set W := fun u => circleIm c τ (A u) (B u)
  have hσ : DifferentiableAt ℝ (fun u => c * A u) t := hA'.differentiableAt.const_mul c
  have hη : DifferentiableAt ℝ (fun u => depthScale c * B u) t :=
    hB'.differentiableAt.const_mul _
  have hD : DifferentiableAt ℝ (fun u => dirDen (c * A u) (depthScale c * B u)) t :=
    ((((differentiableAt_const _).add (hσ.pow 2)).add (hη.pow 2)).sqrt (by
      simp only [Pi.add_apply, Pi.pow_apply]; positivity)).add hη
  have hD0 : dirDen (c * A t) (depthScale c * B t) ≠ 0 := (dirDen_pos _ _).ne'
  have hU : DifferentiableAt ℝ U t :=
    (hA'.differentiableAt.const_mul _).add ((hσ.div hD hD0).const_mul τ)
  have hW : DifferentiableAt ℝ W t :=
    (hB'.differentiableAt.const_mul _).add ((((differentiableAt_const _).div hD hD0).neg).const_mul
      τ)
  -- the velocity of the coordinates increases along that of the circle
  have hpos : 0 < deriv U t * (-sin (2 * π * t) * (2 * π)) +
      deriv W t * -(cos (2 * π * t) * (2 * π)) := by
    have hp := factor_pos hc h0 h1
    refine lt_of_lt_of_le (mul_pos hp (show (0 : ℝ) < (-sin (2 * π * t) * (2 * π)) ^ 2 +
      (-(cos (2 * π * t) * (2 * π))) ^ 2 by
        rw [show (-sin (2 * π * t) * (2 * π)) ^ 2 + (-(cos (2 * π * t) * (2 * π))) ^ 2 =
          (2 * π) ^ 2 * (sin (2 * π * t) ^ 2 + cos (2 * π * t) ^ 2) by ring, sin_sq_add_cos_sq]
        positivity)) ?_
    have sA := hasDerivAt_iff_tendsto_slope.1 hA'
    have sB := hasDerivAt_iff_tendsto_slope.1 hB'
    refine le_of_tendsto_of_tendsto (((sA.pow 2).add (sB.pow 2)).const_mul _)
      (((hasDerivAt_iff_tendsto_slope.1 hU.hasDerivAt).mul sA).add
        ((hasDerivAt_iff_tendsto_slope.1 hW.hasDerivAt).mul sB)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - t ≠ 0 := sub_ne_zero.2 hs
    have hm := circle_monotone hc h0 (sq_circle s) (sq_circle t)
    have := mul_le_mul_of_nonneg_right hm (sq_nonneg (s - t)⁻¹)
    simp only [slope_def_field, U, W, A, B]
    linear_combination this
  intro hzero
  rcases h0.eq_or_lt with rfl | hτ
  · have hz : HasDerivAt (circlePath c 0)
        !₂[-sin (2 * π * t) * (2 * π), -(cos (2 * π * t) * (2 * π)), 0] t := by
      rw [show circlePath c 0 = fun u => !₂[A u, B u, 0] from funext (circlePath_zero c)]
      exact Skein.Encircled.hasDerivAt_coords hA' hB' (hasDerivAt_const t (0 : ℝ))
    rw [hz.deriv] at hzero
    have e0 := congrArg (fun q : E3 => q 0) hzero
    have e1 := congrArg (fun q : E3 => q 1) hzero
    simp [pi_ne_zero] at e0 e1
    simpa [e0, e1] using sin_sq_add_cos_sq (2 * π * t)
  have hθ : DifferentiableAt ℝ (fun u => targetTime c (A u) (B u)) t := by
    obtain ⟨hθ, -⟩ := circleAngle_mem hc (sq_circle t)
    have hR : DifferentiableAt ℝ (fun u => dirLen (c * A u) (depthScale c * B u)) t :=
      (((differentiableAt_const _).add (hσ.pow 2)).add (hη.pow 2)).sqrt (by
        simp only [Pi.add_apply, Pi.pow_apply]; positivity)
    have hlog : DifferentiableAt ℝ (fun u => circleAngle c (A u) (B u)) t :=
      (hR.const_mul _).log
        (mul_pos (mul_pos (by norm_num) (by linarith [lt_stackDepth_zero])) (dirLen_pos _ _)).ne'
    exact (differentiableAt_tan.2 (cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1], by linarith [hθ.2, pi_pos]⟩).ne').comp t
        ((hlog.div_const 2).sub_const _)
  set X := fun u => (!₂[U u / τ, W u / τ, targetTime c (A u) (B u)] : E3) with hX
  have hX' : HasDerivAt X
      !₂[deriv U t / τ, deriv W t / τ, deriv (fun u => targetTime c (A u) (B u)) t] t :=
    Skein.Encircled.hasDerivAt_coords (hU.hasDerivAt.div_const τ)
      (hW.hasDerivAt.div_const τ) hθ.hasDerivAt
  have hH : circlePath c τ = fun u => boxSpace (X u) :=
    funext fun u => circlePoint_eq_boxSpace hc hτ (sq_circle u)
  rw [hH] at hzero
  have hB2 := ((contDiff_boxSpace.differentiable (by simp) (X t)).hasFDerivAt.comp_hasDerivAt t
    hX').deriv
  rw [show boxSpace ∘ X = fun u => boxSpace (X u) from rfl, hzero] at hB2
  have hinj : Injective (fderiv ℝ boxSpace (X t)) := by
    have h := (bijective_differential (isLocalDiffeomorphAt_boxSpace (X t)) (by simp)).1
    rwa [Skein.Closure.differential_eq_fderiv] at h
  have hv := hinj (hB2.symm.trans (map_zero _).symm)
  have e0 := congrArg (fun q : E3 => q 0) hv
  have e1 := congrArg (fun q : E3 => q 1) hv
  simp [hτ.ne'] at e0 e1
  rw [e0, e1] at hpos
  simp at hpos

include hc in
private lemma circlePoint_notMem_ray {τ a b x : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1)
    (hab : a ^ 2 + b ^ 2 = 1) (hx : |x| < 1) {y s : ℝ} (hs : 0 < s) :
    boxShell !₂[circleRe c τ a b / τ, circleIm c τ a b / τ, y] ≠ s • !₂[c * x, -1, 0] := fun h => by
  obtain ⟨q0, q1⟩ := boxShell_coord !₂[circleRe c τ a b / τ, circleIm c τ a b / τ, y]
  rw [h] at q0 q1
  have hn : ‖s • (!₂[c * x, -1, 0] : E3)‖ = s * dirDen (c * x) (depthScale c * 0) := by
    rw [norm_smul, norm_of_nonneg hs.le, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, dirDen, dirLen, add_comm, sq_abs]
  simp [hn] at q0 q1
  set m := dirDen (c * x) 0 with hm
  have hm0 : 0 < m := dirDen_pos _ _
  have hU : circleRe c τ a b = τ * targetRe c x 0 := by
    rw [targetRe, mul_zero, ← hm]
    field_simp at q0 ⊢
    linarith
  have hW : circleIm c τ a b = τ * targetIm c x 0 := by
    rw [targetIm, mul_zero, ← hm]
    field_simp at q1 ⊢
    linarith
  obtain ⟨hk, hk3⟩ := depthScale_mem hc
  have hxb : x ^ 2 + (0 : ℝ) ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have hmono : depthScale c / 4 * ((a - x) ^ 2 + (b - 0) ^ 2) ≤
      (targetRe c a b - targetRe c x 0) * (a - x) + (targetIm c a b - targetIm c x 0) * (b - 0) :=
    dir_monotone hk hc.2 hk3 hab.le hxb
  have hax : a * x < 1 := by
    have : |a| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    calc a * x ≤ |a| * |x| := (le_abs_self _).trans (abs_mul a x).le
      _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ < 1 := by rwa [one_mul]
  have key : (1 - τ) * (1 - a * x) + τ * ((targetRe c a b - targetRe c x 0) * (a - x) +
      (targetIm c a b - targetIm c x 0) * (b - 0)) = 0 := by
    rw [circleRe] at hU
    rw [circleIm] at hW
    linear_combination (a - x) * hU + b * hW - (1 - τ) * hab
  have hsq : 0 < (a - x) ^ 2 + (b - 0) ^ 2 := by
    rcases eq_or_ne b 0 with rfl | hb
    · rcases eq_or_ne a x with he | hne
      · rw [he] at hab
        nlinarith [sq_abs x, abs_nonneg x]
      · have := sub_ne_zero.2 hne
        positivity
    · rw [sub_zero]; positivity
  have := mul_pos h0 (mul_pos (div_pos hk.1 (by norm_num : (0 : ℝ) < 4)) hsq)
  nlinarith [mul_le_mul_of_nonneg_left hmono h0.le,
    mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hax).le]

include hc in
/-- A motion fixed near a closed set off the unit circle, meeting the shell at the radii of the
stack only in the rays at the places, carries that circle, run backwards, onto the flat circle
round the stack. -/
theorem exists_ambientIsotopy_capCircle {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, |x j| < 1)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F)
    (hpage : ∀ v ∈ range boxShell, 2 * (27 / 25 * (11 / 10)) < ‖v‖ → ‖v‖ < 3 → windowMap v ∈ F →
      ∃ (j : Fin n) (s : ℝ), 0 < s ∧ v = s • !₂[c * x j, -1, 0])
    (hcirc : Disjoint F (Link.unlink 1).image) :
    ∃ Φ : AmbientIsotopy, (∀ z ∈ F, ∀ᶠ w in 𝓝 z, Φ.toFun 1 w = w) ∧
      ∀ u : ℝ, Φ.toFun 1 !₂[cos (2 * π * u), -sin (2 * π * u), 0] =
        windowMap (capStack (4 / 3 * c)
          !₂[3 / 4 * cos (2 * π * u), 0, -(3 / 4 * sin (2 * π * u))]) := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ → E3, ∀ T, H T = circlePath c (smoothTransition T) :=
    ⟨_, fun _ => rfl⟩
  have hHs : ContDiff ℝ ∞ (uncurry H) := by
    rw [show uncurry H = fun p : ℝ × ℝ => circlePath c (smoothTransition p.1) p.2 from
      funext fun p => congrFun (hH p.1) p.2]
    exact contDiff_circlePath hc
  have hper : ∀ T, Periodic (H T) 1 := fun T u => by
    simp only [hH, circlePath, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  have hoff : ∀ T u, H T u ∉ F := fun T u hm => by
    rcases (smoothTransition.nonneg T).eq_or_lt with h | h
    · refine disjoint_left.1 hcirc hm ?_
      simp only [hH, ← h, circlePath_zero, Link.image]
      refine mem_iUnion.2 ⟨⟨0, Nat.zero_lt_one⟩, -u, ?_⟩
      simp [Link.unlink, Link.unitCircleAt]
    · simp only [hH, circlePath, circlePoint_eq_boxSpace hc h (sq_circle u),
        ← windowMap_boxShell] at hm
      obtain ⟨hθ, hlo, hhi⟩ := circleAngle_mem hc (sq_circle u)
      have hn : ∀ U W, ‖boxShell !₂[U, W, targetTime c (cos (2 * π * u)) (-sin (2 * π * u))]‖ =
          2 * exp (circleAngle c (cos (2 * π * u)) (-sin (2 * π * u))) := fun U W => by
        rw [norm_boxShell]
        simp [targetTime, angle_windowTime hθ]
      obtain ⟨j, s, hs, he⟩ := hpage _ (mem_range_self _) (by rw [hn]; linarith)
        (by rw [hn]; linarith) hm
      exact circlePoint_notMem_ray hc h (smoothTransition.le_one T)
        (by rw [neg_sq, cos_sq_add_sin_sq]) (hx j) hs he
  obtain ⟨K, hKd⟩ : ∃ K, K = uncurry H '' Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨_, rfl⟩
  have hK : IsCompact K := hKd ▸ (isCompact_Icc.prod isCompact_Icc).image hHs.continuous
  have hlink : ∀ T, ∃ (L : Link) (e : Fin 1 ≃ Fin L.numComponents),
      ∀ i, L.curve (e i) = H T := fun T => by
    refine ⟨(Knot.ofCurve (H T) (hHs.comp (contDiff_const.prodMk contDiff_id)) (hper T)
      (fun u => ?_) fun a b hab => ?_).1, Equiv.refl (Fin 1), fun _ => rfl⟩
    · rw [hH]
      exact deriv_circlePath_ne_zero hc (smoothTransition.nonneg T) (smoothTransition.le_one T) u
    · exact circlePath_eq_imp hc (smoothTransition.nonneg T) (smoothTransition.le_one T)
        (by simpa [hH] using hab)
  have hKF : F ⊆ Kᶜ := fun z hz => by
    rw [hKd]
    rintro ⟨⟨T, u⟩, -, rfl⟩
    exact hoff T u hz
  have hmem : ∀ T ∈ uIcc (0 : ℝ) 1, ∀ u, H T u ∈ K := fun T hT u => by
    rw [uIcc_of_le (zero_le_one' ℝ)] at hT
    have hm : (T, Int.fract u) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hT, Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    have hp := (hper T).int_mul ⌊u⌋ (Int.fract u)
    rw [mul_one, Int.fract_add_floor] at hp
    rw [hp, hKd]
    exact mem_image_of_mem (uncurry H) hm
  obtain ⟨O, hO, hFO, hcl⟩ := normal_exists_closure_subset hF hK.isClosed.isOpen_compl hKF
  obtain ⟨Φ, hΦ, hΦF⟩ := Link.exists_ambientIsotopy_of_family_fixing (n := 1) (H := fun _ => H)
    (fun _ => hHs) (fun T _ => hlink T) isClosed_closure hK.isClosed.isOpen_compl hcl
    (a := 0) (b := 1) fun _ T hT u hu => absurd (hmem T hT u) hu
  refine ⟨Φ, fun z hz => ?_, fun u => ?_⟩
  · filter_upwards [hO.mem_nhds (hFO hz)] with w hw using hΦF w (subset_closure hw)
  have h := hΦ 0 u
  simp only [hH, smoothTransition.zero, smoothTransition.one, circlePath_zero] at h
  rw [h, circlePath, circlePoint_eq_boxSpace hc one_pos (sq_circle u), ← windowMap_boxShell,
    show -(3 / 4 * sin (2 * π * u)) = 3 / 4 * -sin (2 * π * u) by ring,
    ← boxShell_target hc (sq_circle u)]
  simp [circleRe, circleIm]

end Family

end Canon.CircleSurgery

end
