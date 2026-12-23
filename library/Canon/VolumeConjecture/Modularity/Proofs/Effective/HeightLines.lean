import Canon.VolumeConjecture.Modularity.Proofs.Effective.HeightTable
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.BoxBounds

/-!
# Affine bounds of the height from the table

On an interval of grid steps in the real part and an interval of heights, the table gives affine
bounds of the height: a tangent in the real part and a chord in the height from above, a chord in
the real part and a tangent in the height from below.  Signed numbers are pairs `(pos, neg)` of
natural numbers, the bodies use the functions of `Nat` that the kernel computes with binary
numbers, and the results are handed to a continuation once they are computed.

Real parts are in units of `1/256`, heights in units of `2⁻²⁰`, values in units of `2⁻⁴⁶`.

## Main definitions

* `VolumeConjecture.ModularityAux.LineCont`: what takes an affine bound of one term.
* `VolumeConjecture.ModularityAux.upperLine`, `lowerLine`, `middleLine`: the bounds.

## Main results

* `VolumeConjecture.ModularityAux.upperLine_spec`, `lowerLine_spec`, `middleLine_spec`.
-/

open Set VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

open HeightTable (up slack)

/-- The lower entry of the table. -/
def low (i j : ℕ) : ℕ := Nat.sub (up i j) slack

/-- A minimum of natural numbers for the kernel. -/
noncomputable def natMin (a b : ℕ) : ℕ := Bool.rec b a (Nat.ble a b)

/-- A maximum of natural numbers for the kernel. -/
noncomputable def natMax (a b : ℕ) : ℕ := Bool.rec a b (Nat.ble a b)

/-- The table, interpolated in the height. -/
noncomputable def upAt (i y : ℕ) : ℕ :=
  natForce (natMin (Nat.div y 16384) 39) fun j =>
    Nat.mul 4 (Nat.add (Nat.mul (up i j) (Nat.sub 16384 (Nat.sub y (Nat.mul j 16384))))
      (Nat.mul (up i (Nat.add j 1)) (Nat.sub y (Nat.mul j 16384))))

/-- The grid step of the height above `y`. -/
def stepAbove (y : ℕ) : ℕ := Nat.div (Nat.add y 16383) 16384

/-- A continuation taking the value `gPos - gNeg`, the slope `mPos - mNeg` in the real part and
the slope `θ` in the height. -/
abbrev LineCont (α : Type) : Type := ℕ → ℕ → ℕ → ℕ → ℕ → α

variable {α : Type}

/-- An upper affine bound of the height on `[p, q]`, `q ≤ 128`, at heights in `[y₁, y₂]`, with its
value at the real part `aPos - aNeg` and the height `y₁`. -/
noncomputable def upperLine (p q aPos aNeg y₁ y₂ : ℕ) (exact : Bool) (k : LineCont α) : α :=
  natForce (natMax 1 (natMin 127 (Bool.rec (Nat.div (Nat.add p q) 2) q
    (Nat.ble (Nat.sub q p) 4)))) fun i =>
  natForce (Nat.div y₁ 16384) fun j₁ => natForce (stepAbove y₂) fun j₂ =>
  natForce (upAt i y₁) fun h₁ => natForce (Nat.sub (upAt i y₂) h₁) fun d =>
  natForce (Bool.rec 0 (Nat.div d (Nat.sub y₂ y₁)) exact) fun θ =>
  natForce (Bool.rec
    (Nat.div (Nat.add 1 (Nat.sub (Nat.add (up i j₁) (up i j₂))
      (Nat.add (low (Nat.sub i 1) j₁) (low (Nat.add i 1) j₂)))) 2)
    0 (Nat.ble q i)) fun D =>
  natForce (Nat.mul 65536 (Nat.add (low (Nat.add i 1) j₂) D)) fun mPos =>
  natForce (Nat.mul 65536 (up i j₂)) fun mNeg =>
  k (Nat.add (Nat.sub (Nat.add h₁ d) (Nat.mul θ (Nat.sub y₂ y₁)))
      (Nat.add (Nat.mul 65536 (Nat.mul D (natMax (Nat.sub i p) (Nat.sub q i))))
        (Nat.add (Nat.mul mPos aPos) (Nat.mul mNeg (Nat.add i aNeg)))))
    (Nat.add (Nat.mul mPos (Nat.add i aNeg)) (Nat.mul mNeg aPos)) mPos mNeg θ

/-- A lower affine bound of the height on `[p, q]`, `q ≤ 128`, at heights in `[y₁, y₂]`, with its
value at the real part `aPos - aNeg` and the height `y₁`; without `exact` the value on the real
line. -/
noncomputable def lowerLine (p q aPos aNeg y₁ y₂ : ℕ) (exact : Bool) (k : LineCont α) : α :=
  natForce (Bool.rec 0 (natMin (Nat.div (Nat.add y₁ y₂) 32768) 39) exact) fun j =>
  natForce (Nat.mul 65536 (low p j)) fun hp => natForce (Nat.mul 65536 (low q j)) fun hq =>
  natForce (Nat.div (Nat.sub hq hp) (Nat.sub q p)) fun mPos =>
  natForce (Nat.div (Nat.sub (Nat.add (Nat.sub hp hq) (Nat.sub q p)) 1) (Nat.sub q p))
    fun mNeg =>
  natForce (Bool.rec (Nat.mul 4 (Nat.sub (low q j) (up q (Nat.sub j 1)))) 0 (Nat.ble j 0)) fun s =>
  natForce (Bool.rec (Nat.mul 4 (Nat.sub (up p (Nat.add j 1)) (low p j))) 0 (Nat.ble j 0)) fun t =>
  natForce (Nat.div (Nat.add s t) 2) fun θ =>
  k (Nat.add hp (Nat.add (Nat.mul θ y₁)
      (Nat.add (Nat.mul mPos aPos) (Nat.mul mNeg (Nat.add p aNeg)))))
    (Nat.add (Nat.mul (Bool.rec (Nat.add (Nat.div (Nat.sub t s) 2) 1) 0 (Nat.ble j 0))
        (natMax (Nat.sub y₂ (Nat.mul j 16384)) (Nat.sub (Nat.mul j 16384) y₁)))
      (Nat.add (Nat.mul θ (Nat.mul j 16384))
        (Nat.add (Nat.mul mPos (Nat.add p aNeg)) (Nat.mul mNeg aPos)))) mPos mNeg θ

/-- An upper affine bound of the height on `[p, q]`, `p < 128 < q`, at heights in `[y₁, y₂]`, with
its value at the real part `aPos - aNeg`. -/
noncomputable def middleLine (p q aPos aNeg y₁ y₂ : ℕ) (k : LineCont α) : α :=
  natForce (natMax 1 (Nat.div (Nat.add p 128) 2)) fun i =>
  natForce (Nat.div y₁ 16384) fun j₁ => natForce (stepAbove y₂) fun j₂ =>
  natForce (Nat.div (Nat.add 1 (Nat.sub (Nat.add (up i j₁) (up i j₂))
    (Nat.add (low (Nat.sub i 1) j₁) (low (Nat.add i 1) j₂)))) 2) fun D =>
  natForce (Nat.mul 65536 (Nat.add (low (Nat.add i 1) j₂) D)) fun mPos =>
  natForce (Nat.mul 65536 (up i j₂)) fun mNeg =>
  natForce (Nat.mul 65536 (Nat.add (up i j₂)
    (Nat.mul D (natMax (Nat.sub i p) (Nat.sub 128 i))))) fun h =>
  natForce (Nat.sub (Nat.mul mNeg (Nat.sub 128 i))
    (Nat.add h (Nat.mul mPos (Nat.sub 128 i)))) fun u =>
  natForce (Nat.add h u) fun h =>
  natForce (Nat.sub (Nat.mul mNeg (Nat.sub q i)) (Nat.add h (Nat.add (Nat.mul mPos (Nat.sub q i))
    (Nat.mul 65536 (low (Nat.sub 256 q) j₁))))) fun u =>
  k (Nat.add (Nat.add h u) (Nat.add (Nat.mul mPos aPos) (Nat.mul mNeg (Nat.add i aNeg))))
    (Nat.add (Nat.mul mPos (Nat.add i aNeg)) (Nat.mul mNeg aPos)) mPos mNeg 0

/-- The height is even, convex and so monotone in a nonnegative imaginary part. -/
theorem termHeight_mono {a b c : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) (hb : 0 ≤ b) (hbc : b ≤ c) :
    termHeight a b ≤ termHeight a c := by
  have h := (convexOn_termHeight ha).le_max_of_mem_Icc (mem_univ (-c)) (mem_univ c)
    ⟨by linarith, hbc⟩
  rwa [termHeight_neg ⟨ha.1, by linarith [ha.2]⟩, max_self] at h

/-- Over `[0, 1/2]` the height is concave in the real part. -/
theorem concaveOn_termHeight (b : ℝ) :
    ConcaveOn ℝ (Icc 0 (1 / 2)) fun a => termHeight a b := by
  have h := (WRT.FigureEightAsymptotics.strictConcaveOn_height (π * b)).concaveOn.comp_linearMap
    (LinearMap.mul ℝ ℝ π)
  refine ((h.subset (fun a ha => ?_) (convex_Icc _ _)).smul
    (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * π))).congr fun a _ => ?_
  · simp only [mem_preimage, LinearMap.mul_apply', mem_Icc]
    exact ⟨mul_nonneg Real.pi_pos.le ha.1, by nlinarith [Real.pi_pos, ha.2]⟩
  · simp [termHeight, div_eq_inv_mul]

/-- The height vanishes at `1/2`. -/
theorem termHeight_half (b : ℝ) : termHeight (1 / 2) b = 0 := by
  have h := termHeight_one_sub (a := 1 / 2) (by norm_num) b
  norm_num at h ⊢
  linarith

/-- Over `[0, 1/2]` the height is not negative. -/
theorem termHeight_nonneg {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) (b : ℝ) : 0 ≤ termHeight a b := by
  refine le_trans ?_ ((concaveOn_termHeight b).ge_on_segment (left_mem_Icc.2 (by norm_num))
    (right_mem_Icc.2 (by norm_num)) ((segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm ▸ ha))
  refine le_min ?_ (termHeight_half b).ge
  simp only [termHeight, mul_zero, WRT.FigureEightAsymptotics.height_zero_left]
  positivity

/-- The increase of the height between two imaginary parts falls with the real part. -/
theorem antitoneOn_termHeight_sub {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    AntitoneOn (fun a => termHeight a d - termHeight a c) (Icc 0 (1 / 2)) := by
  have hder : ∀ b : ℝ, ∀ a ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun a => termHeight a b)
      (-Real.log (4 * (Real.sin (π * a) ^ 2 + Real.sinh (π * b) ^ 2)) * π / (2 * π)) a := by
    intro b a ha
    refine (((WRT.FigureEightAsymptotics.hasDerivAt_height_fst (mul_pos Real.pi_pos ha.1)
      (mul_lt_of_lt_one_right Real.pi_pos (by linarith [ha.2])) (π * b)).comp a ?_).div_const _)
    simpa using (hasDerivAt_id a).const_mul π
  have hcont : ∀ b : ℝ, ContinuousOn (fun a => termHeight a b) (Icc 0 (1 / 2)) := fun b =>
    continuousOn_termHeight.comp (f := fun a => (a, b)) (by fun_prop) fun a ha =>
      ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, mem_univ _⟩
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) ((hcont d).sub (hcont c))
    (fun a ha => ((hder d a (interior_Icc.subset ha)).sub
      (hder c a (interior_Icc.subset ha))).hasDerivWithinAt) fun a ha => ?_
  have ha := interior_Icc.subset ha
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1)
    (mul_lt_of_lt_one_right Real.pi_pos (by linarith [ha.2]))
  have h : Real.log (4 * (Real.sin (π * a) ^ 2 + Real.sinh (π * c) ^ 2)) ≤
      Real.log (4 * (Real.sin (π * a) ^ 2 + Real.sinh (π * d) ^ 2)) := by
    refine Real.log_le_log (by positivity) ?_
    have := pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (mul_nonneg Real.pi_pos.le hc))
      (Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left hcd Real.pi_pos.le)) 2
    linarith
  rw [← sub_div, div_nonpos_iff]
  exact Or.inr ⟨by nlinarith [Real.pi_pos], by positivity⟩

/-- The height in the units of the lines. -/
noncomputable def scaledHeight (A B : ℝ) : ℝ := termHeight (A / 256) (B / 2 ^ 20) * 2 ^ 46

theorem mem_half {A : ℝ} (h₀ : 0 ≤ A) (h₁ : A ≤ 128) : A / 256 ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨by positivity, by linarith⟩

theorem scaledHeight_mono {A B B' : ℝ} (h₀ : 0 ≤ A) (h₁ : A ≤ 128) (hB : 0 ≤ B) (h : B ≤ B') :
    scaledHeight A B ≤ scaledHeight A B' :=
  mul_le_mul_of_nonneg_right (termHeight_mono (mem_half h₀ h₁) (by positivity)
    (div_le_div_of_nonneg_right h (by positivity))) (by positivity)

theorem convexOn_scaledHeight {A : ℝ} (h₀ : 0 ≤ A) (h₁ : A ≤ 128) :
    ConvexOn ℝ univ (scaledHeight A) := by
  refine (((convexOn_termHeight (mem_half h₀ h₁)).comp_linearMap
    (LinearMap.mul ℝ ℝ ((2 : ℝ) ^ 20)⁻¹)).smul (show (0 : ℝ) ≤ 2 ^ 46 by norm_num)).congr
    fun B _ => ?_
  simp [scaledHeight, div_eq_inv_mul, mul_comm]

theorem concaveOn_scaledHeight (B : ℝ) :
    ConcaveOn ℝ (Icc 0 128) fun A => scaledHeight A B := by
  refine ((((concaveOn_termHeight (B / 2 ^ 20)).comp_linearMap
    (LinearMap.mul ℝ ℝ (256 : ℝ)⁻¹)).subset (fun A hA => ?_) (convex_Icc _ _)).smul
    (show (0 : ℝ) ≤ 2 ^ 46 by norm_num)).congr fun A _ => ?_
  · have := mem_half hA.1 hA.2
    simpa [div_eq_inv_mul] using this
  · simp [scaledHeight, div_eq_inv_mul, mul_comm]

/-- A concave function on an interval lies above its chord. -/
theorem le_of_concaveOn {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f) {p q x c m : ℝ}
    (hp : p ∈ s) (hq : q ∈ s) (hx : x ∈ Icc p q) (h₁ : c + m * p ≤ f p) (h₂ : c + m * q ≤ f q) :
    c + m * x ≤ f x := by
  rcases (hx.1.trans hx.2).eq_or_lt with h | h
  · rwa [le_antisymm (hx.2.trans h.ge) hx.1]
  · have hl : 0 < q - p := sub_pos.2 h
    have key := hf.2 hp hq (div_nonneg (sub_nonneg.2 hx.2) hl.le)
      (div_nonneg (sub_nonneg.2 hx.1) hl.le) (by field_simp; ring)
    simp only [smul_eq_mul] at key
    rw [show (q - x) / (q - p) * p + (x - p) / (q - p) * q = x by field_simp; ring] at key
    refine le_trans ?_ key
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hl]
    nlinarith [sub_nonneg.2 hx.1, sub_nonneg.2 hx.2]

/-- A convex function on an interval lies below its chord. -/
theorem le_of_convexOn {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f) {p q x c m : ℝ}
    (hp : p ∈ s) (hq : q ∈ s) (hx : x ∈ Icc p q) (h₁ : f p ≤ c + m * p) (h₂ : f q ≤ c + m * q) :
    f x ≤ c + m * x := by
  have := le_of_concaveOn hf.neg hp hq hx (c := -c) (m := -m)
    (by simp only [Pi.neg_apply]; linarith)
    (by simp only [Pi.neg_apply]; linarith)
  simp only [Pi.neg_apply] at this
  linarith

/-- An upper entry bounds the height. -/
theorem scaledHeight_le_up {i j : ℕ} (hi : i ≤ 128) (hj : j ≤ 40) :
    scaledHeight i (16384 * j) ≤ 65536 * up i j := by
  have h := HeightTable.le_up hi hj
  rw [scaledHeight, show (16384 * (j : ℝ)) / 2 ^ 20 = j / 64 by ring]
  linarith

/-- A lower entry bounds the height. -/
theorem low_le_scaledHeight {i j : ℕ} (hi : i ≤ 128) (hj : j ≤ 40) :
    (65536 * low i j : ℝ) ≤ scaledHeight i (16384 * j) := by
  have h := HeightTable.sub_slack_le hi hj
  rw [scaledHeight, show (16384 * (j : ℝ)) / 2 ^ 20 = j / 64 by ring, low, Nat.sub_eq]
  rcases le_total slack (up i j) with hs | hs
  · rw [Nat.cast_sub hs]
    linarith
  · rw [Nat.sub_eq_zero_of_le hs]
    have := termHeight_nonneg (mem_half (Nat.cast_nonneg i) (by exact_mod_cast hi : (i : ℝ) ≤ 128))
      ((j : ℝ) / 64)
    simp only [Nat.cast_zero, mul_zero]
    positivity

theorem natDiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl

theorem natMax_eq (a b : ℕ) : natMax a b = max a b := by
  rcases h : Nat.ble a b with _ | _
  · rw [natMax, h, max_eq_left (Nat.le_of_lt (Nat.not_le.1 fun h' => by
      rw [Nat.ble_eq_true_of_le h'] at h; simp at h))]
  · rw [natMax, h, max_eq_right (Nat.le_of_ble_eq_true h)]

theorem natMin_eq (a b : ℕ) : natMin a b = min a b := by
  rcases h : Nat.ble a b with _ | _
  · rw [natMin, h, min_eq_right (Nat.le_of_lt (Nat.not_le.1 fun h' => by
      rw [Nat.ble_eq_true_of_le h'] at h; simp at h))]
  · rw [natMin, h, min_eq_left (Nat.le_of_ble_eq_true h)]

theorem le_cast_sub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    simp only [Nat.cast_zero, sub_nonpos]
    exact_mod_cast h

/-- The interpolated entry bounds the height. -/
theorem scaledHeight_le_upAt {i y : ℕ} (hi : i ≤ 128) (hy : y ≤ 655360) :
    scaledHeight i y ≤ upAt i y := by
  simp only [upAt, natForce_eq, natMin_eq, Nat.sub_eq, Nat.mul_eq, Nat.add_eq, natDiv_eq]
  set j := min (y / 16384) 39 with hj
  have h₁ : 16384 * j ≤ y := by omega
  have h₂ : y - j * 16384 ≤ 16384 := by omega
  have e : ((y - j * 16384 : ℕ) : ℝ) = y - 16384 * j := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hu₂ := scaledHeight_le_up hi (show j + 1 ≤ 40 by omega)
  push_cast [Nat.cast_sub h₂] at hu₂ ⊢
  rw [e]
  have h := le_of_convexOn (convexOn_scaledHeight (A := (i : ℝ)) (Nat.cast_nonneg i)
      (by exact_mod_cast hi)) (mem_univ (16384 * (j : ℝ))) (mem_univ (16384 * (j : ℝ) + 16384))
    (x := y) ⟨by exact_mod_cast h₁, by
      have : y ≤ j * 16384 + 16384 := by omega
      have : (y : ℝ) ≤ j * 16384 + 16384 := by exact_mod_cast this
      linarith⟩
    (c := 65536 * up i j - 4 * ((up i (j + 1) : ℝ) - up i j) * (16384 * j))
    (m := 4 * ((up i (j + 1) : ℝ) - up i j))
    (by linarith [scaledHeight_le_up hi (show j ≤ 40 by omega)])
    (by rw [show (16384 * (j : ℝ) + 16384) = 16384 * ((j : ℝ) + 1) by ring]; linarith)
  linarith

/-- The tangent at a grid point in the real part majorises the height on heights up to the step
`j₂` from the step `j₁` on. -/
theorem scaledHeight_le_tangent {i j₁ j₂ D : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 127) (hj : j₂ ≤ 40)
    {A B : ℝ} (hA₀ : 0 ≤ A) (hA₁ : A ≤ 128) (hB₁ : 16384 * (j₁ : ℝ) ≤ B)
    (hB₂ : B ≤ 16384 * j₂)
    (hD : A ≤ i ∧ D = 0 ∨
      (up i j₁ + up i j₂ : ℝ) - (low (i - 1) j₁ + low (i + 1) j₂) ≤ 2 * D) :
    scaledHeight A B ≤ scaledHeight i B +
      65536 * ((low (i + 1) j₂ + D : ℝ) - up i j₂) * (A - i) + 65536 * D * |A - i| := by
  have hj₁ : j₁ ≤ j₂ := by
    have : (16384 : ℝ) * j₁ ≤ 16384 * j₂ := hB₁.trans hB₂
    exact_mod_cast le_of_mul_le_mul_left this (by norm_num : (0 : ℝ) < 16384)
  have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hi₂ : (i : ℝ) ≤ 127 := by exact_mod_cast hi'
  set p : ℝ := (i : ℝ) / 256
  have hp : p ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by positivity, by simp only [p]; linarith⟩
  set σ : ℝ → ℝ := fun b =>
    -Real.log (4 * (Real.sin (π * p) ^ 2 + Real.sinh (π * (b / 2 ^ 20)) ^ 2)) / 2 * 2 ^ 38 with hσ
  have htan : ∀ A' b : ℝ, 0 ≤ A' → A' ≤ 128 →
      scaledHeight A' b ≤ scaledHeight i b + σ b * (A' - i) := by
    intro A' b h₀ h₁
    have h := termHeight_le_tangent hp (mem_half h₀ h₁) (b / 2 ^ 20)
    simp only [scaledHeight, hσ, p] at h ⊢
    linarith
  have hmono : ∀ b b' : ℝ, 0 ≤ b → b ≤ b' → σ b' ≤ σ b := by
    intro b b' hb hbb
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp.1)
      (mul_lt_of_lt_one_right Real.pi_pos (by linarith [hp.2]))
    simp only [hσ]
    have := Real.log_le_log (x := 4 * (Real.sin (π * p) ^ 2 + Real.sinh (π * (b / 2 ^ 20)) ^ 2))
      (by positivity) (y := 4 * (Real.sin (π * p) ^ 2 + Real.sinh (π * (b' / 2 ^ 20)) ^ 2)) (by
        have := pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by positivity))
          (Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hbb (show (0 : ℝ) ≤ 2 ^ 20 by positivity))
            Real.pi_pos.le)) 2
        linarith)
    linarith
  have hB₀ : 0 ≤ B := le_trans (by positivity) hB₁
  have hlo : 65536 * ((low (i + 1) j₂ : ℝ) - up i j₂) ≤ σ B := by
    have h := htan ((i + 1 : ℕ) : ℝ) (16384 * j₂) (Nat.cast_nonneg _)
      (by exact_mod_cast (show i + 1 ≤ 128 by omega))
    push_cast at h
    have h1 := low_le_scaledHeight (show i + 1 ≤ 128 by omega) hj
    push_cast at h1
    linarith [scaledHeight_le_up (show i ≤ 128 by omega) hj, hmono B _ hB₀ hB₂]
  have hhi : σ B ≤ 65536 * ((up i j₁ : ℝ) - low (i - 1) j₁) := by
    have h := htan ((i - 1 : ℕ) : ℝ) (16384 * j₁) (Nat.cast_nonneg _)
      (by exact_mod_cast (show i - 1 ≤ 128 by omega))
    have e : ((i - 1 : ℕ) : ℝ) - i = -1 := by rw [Nat.cast_sub hi]; push_cast; ring
    rw [e] at h
    linarith [low_le_scaledHeight (show i - 1 ≤ 128 by omega) (hj₁.trans hj),
      scaledHeight_le_up (show i ≤ 128 by omega) (hj₁.trans hj),
      hmono _ B (by positivity) hB₁]
  refine (htan A B hA₀ hA₁).trans ?_
  rw [add_assoc]
  gcongr
  rcases hD with ⟨hA, rfl⟩ | hD
  · push_cast
    nlinarith
  · rcases abs_cases (A - i) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith

/-- The error of the slope of the upper lines. -/
theorem le_two_mul_slopeError (u v : ℕ) :
    (u : ℝ) - v ≤ 2 * (((1 + (u - v)) / 2 : ℕ) : ℝ) := by
  have h : u ≤ v + 2 * ((1 + (u - v)) / 2) := by omega
  have h' : (u : ℝ) ≤ (v + 2 * ((1 + (u - v)) / 2) : ℕ) := Nat.cast_le.2 h
  push_cast at h'
  linarith

theorem abs_sub_le_natMax {p q i : ℕ} {A : ℝ} (hp : (p : ℝ) ≤ A) (hq : A ≤ q) :
    |A - i| ≤ (max (i - p) (q - i) : ℕ) := by
  push_cast
  rw [abs_le]
  constructor
  · linarith [le_max_left (((i - p : ℕ) : ℝ)) ((q - i : ℕ) : ℝ), le_cast_sub i p]
  · linarith [le_max_right (((i - p : ℕ) : ℝ)) ((q - i : ℕ) : ℝ), le_cast_sub q i]

theorem stepAbove_spec (y : ℕ) :
    y ≤ 16384 * stepAbove y ∧ (y ≤ 655360 → stepAbove y ≤ 40) := by
  simp only [stepAbove, natDiv_eq, Nat.add_eq]
  omega

variable {p q aPos aNeg y₁ y₂ : ℕ}

/-- The upper line holds. -/
theorem upperLine_spec (hq : q ≤ 128) (hy₂ : y₂ ≤ 655360) (exact : Bool) (k : LineCont α) :
    ∃ gPos gNeg mPos mNeg θ : ℕ,
      upperLine p q aPos aNeg y₁ y₂ exact k = k gPos gNeg mPos mNeg θ ∧
      (exact = false → θ = 0) ∧
      ∀ A B : ℝ, (p : ℝ) ≤ A → A ≤ q → (y₁ : ℝ) ≤ B → B ≤ y₂ →
        termHeight (A / 256) (B / 2 ^ 20) * 2 ^ 46 ≤ (gPos : ℝ) - gNeg +
          ((mPos : ℝ) - mNeg) * (A - ((aPos : ℝ) - aNeg)) + θ * (B - y₁) := by
  simp only [upperLine, natForce_eq, natMax_eq, natMin_eq, natDiv_eq, Nat.sub_eq, Nat.mul_eq,
    Nat.add_eq]
  set i := max 1 (min 127 (Bool.rec ((p + q) / 2) q (Nat.ble (q - p) 4)))
  set j₁ := y₁ / 16384
  set j₂ := stepAbove y₂
  set h₁ := upAt i y₁
  set d := upAt i y₂ - h₁ with hd
  set θ : ℕ := Bool.rec 0 (d / (y₂ - y₁)) exact with hθ
  set D : ℕ := Bool.rec ((1 + (up i j₁ + up i j₂ - (low (i - 1) j₁ + low (i + 1) j₂))) / 2) 0
    (Nat.ble q i) with hD
  refine ⟨_, _, _, _, θ, rfl, fun h => by simp [hθ, h], fun A B hA hA' hB hB' => ?_⟩
  show scaledHeight A B ≤ _
  have hi : 1 ≤ i ∧ i ≤ 127 := by omega
  have hA₀ : 0 ≤ A := (Nat.cast_nonneg p).trans hA
  have hA₁ : A ≤ 128 := hA'.trans (by exact_mod_cast hq)
  have hy : y₁ ≤ y₂ := by exact_mod_cast hB.trans hB'
  have hj₁ : (16384 : ℝ) * j₁ ≤ B :=
    le_trans (by exact_mod_cast (show 16384 * j₁ ≤ y₁ by omega)) hB
  have hj₂ : B ≤ 16384 * j₂ := hB'.trans (by exact_mod_cast (stepAbove_spec y₂).1)
  have ht := scaledHeight_le_tangent (D := D) hi.1 hi.2 ((stepAbove_spec y₂).2 hy₂) hA₀ hA₁
    hj₁ hj₂ (by
      rcases hb : Nat.ble q i with _ | _
      · refine Or.inr ?_
        simp only [hD, hb]
        exact_mod_cast le_two_mul_slopeError (up i j₁ + up i j₂) _
      · exact Or.inl ⟨hA'.trans (Nat.cast_le.2 (Nat.le_of_ble_eq_true hb)), by simp [hD, hb]⟩)
  have hθd : θ * (y₂ - y₁) ≤ d := by
    cases exact
    · simp [hθ]
    · exact Nat.div_mul_le_self d (y₂ - y₁)
  have hh₁ := scaledHeight_le_upAt (show i ≤ 128 by omega) (hy.trans hy₂)
  have hh₂ := scaledHeight_le_upAt (show i ≤ 128 by omega) hy₂
  have hd' := le_cast_sub (upAt i y₂) h₁
  have hθd' : (θ : ℝ) * ((y₂ : ℝ) - y₁) ≤ d := by
    rw [← Nat.cast_sub hy]
    exact_mod_cast hθd
  have hc := le_of_convexOn (convexOn_scaledHeight (A := (i : ℝ)) (Nat.cast_nonneg i)
      (by exact_mod_cast (show i ≤ 128 by omega))) (mem_univ (y₁ : ℝ)) (mem_univ (y₂ : ℝ))
    (x := B) ⟨hB, hB'⟩ (c := (h₁ : ℝ) + d - θ * ((y₂ : ℝ) - y₁) - θ * y₁) (m := θ)
    (by linarith) (by rw [← hd] at hd'; linarith)
  have he := mul_le_mul_of_nonneg_left (abs_sub_le_natMax (i := i) hA hA')
    (show (0 : ℝ) ≤ 65536 * D by positivity)
  push_cast [Nat.cast_sub hy] at he ⊢
  rw [Nat.cast_sub (show θ * (y₂ - y₁) ≤ h₁ + d by omega)]
  push_cast [Nat.cast_sub hy]
  linarith

/-- A chord from quotients in natural numbers: the slope `⌊(v - u)⁺ / w⌋ - ⌈(u - v)⁺ / w⌉`. -/
theorem chordSlope_mul_le (u v w : ℕ) (hw : 0 < w) :
    ((((v - u) / w : ℕ) : ℝ) - (((u - v + w - 1) / w : ℕ) : ℝ)) * w ≤ (v : ℝ) - u := by
  have h₁ := Nat.div_mul_le_self (v - u) w
  have h₂ : u - v ≤ (u - v + w - 1) / w * w := by
    have h := Nat.div_add_mod (u - v + w - 1) w
    have h' := Nat.mod_lt (u - v + w - 1) hw
    rw [Nat.mul_comm w] at h
    omega
  have h : (v - u) / w * w + u ≤ v + (u - v + w - 1) / w * w := by
    rcases le_total u v with huv | huv
    · omega
    · have e : (v - u) / w = 0 := by rw [Nat.sub_eq_zero_of_le huv, Nat.zero_div]
      rw [e, Nat.zero_mul]
      omega
  have h' : (((v - u) / w * w + u : ℕ) : ℝ) ≤ ((v + (u - v + w - 1) / w * w : ℕ) : ℝ) :=
    Nat.cast_le.2 h
  push_cast at h'
  linarith

/-- The lower line holds. -/
theorem lowerLine_spec (hq : q ≤ 128) (exact : Bool) (k : LineCont α) :
    ∃ gPos gNeg mPos mNeg θ : ℕ,
      lowerLine p q aPos aNeg y₁ y₂ exact k = k gPos gNeg mPos mNeg θ ∧
      (exact = false → θ = 0) ∧
      ∀ A B : ℝ, (p : ℝ) ≤ A → A ≤ q → 0 ≤ B → (exact = false ∨ (y₁ : ℝ) ≤ B ∧ B ≤ y₂) →
        (gPos : ℝ) - gNeg + ((mPos : ℝ) - mNeg) * (A - ((aPos : ℝ) - aNeg)) + θ * (B - y₁) ≤
          termHeight (A / 256) (B / 2 ^ 20) * 2 ^ 46 := by
  simp only [lowerLine, natForce_eq, natMax_eq, natMin_eq, natDiv_eq, Nat.sub_eq, Nat.mul_eq,
    Nat.add_eq]
  set j : ℕ := Bool.rec 0 (min ((y₁ + y₂) / 32768) 39) exact with hj
  set hP := 65536 * low p j with hhP
  set hQ := 65536 * low q j with hhQ
  set s : ℕ := Bool.rec (4 * (low q j - up q (j - 1))) 0 (Nat.ble j 0) with hs
  set t : ℕ := Bool.rec (4 * (up p (j + 1) - low p j)) 0 (Nat.ble j 0) with ht
  set D : ℕ := Bool.rec ((t - s) / 2 + 1) 0 (Nat.ble j 0) with hD
  refine ⟨_, _, _, _, (s + t) / 2, rfl, fun h => by
      simp [hj, hs, ht, h, show Nat.ble 0 0 = true from rfl],
    fun A B hA hA' hB₀ hB => ?_⟩
  show _ ≤ scaledHeight A B
  have hpq : p ≤ q := by exact_mod_cast hA.trans hA'
  have hA₀ : 0 ≤ A := (Nat.cast_nonneg p).trans hA
  have hA₁ : A ≤ 128 := hA'.trans (by exact_mod_cast hq)
  have hj₃₉ : j ≤ 39 := by cases exact <;> simp [hj]
  set m : ℝ := (((hQ - hP) / (q - p) : ℕ) : ℝ) - (((hP - hQ + (q - p) - 1) / (q - p) : ℕ) : ℝ)
    with hm
  have hchord : (hP : ℝ) + m * (A - p) ≤ scaledHeight A (16384 * j) := by
    have h₁ := low_le_scaledHeight (show p ≤ 128 by omega) (show j ≤ 40 by omega)
    rcases hpq.eq_or_lt with h | h
    · obtain rfl : A = p := le_antisymm (hA'.trans (by rw [h])) hA
      rw [sub_self, mul_zero, add_zero, hhP]
      push_cast
      exact h₁
    · have h₂ := low_le_scaledHeight (show q ≤ 128 by omega) (show j ≤ 40 by omega)
      have hmw := chordSlope_mul_le hP hQ (q - p) (by omega)
      rw [← hm, Nat.cast_sub hpq] at hmw
      have hP' : (hP : ℝ) = 65536 * low p j := by rw [hhP]; push_cast; ring
      have hQ' : (hQ : ℝ) = 65536 * low q j := by rw [hhQ]; push_cast; ring
      have := le_of_concaveOn (concaveOn_scaledHeight (16384 * (j : ℝ)))
        (p := (p : ℝ)) (q := (q : ℝ)) ⟨Nat.cast_nonneg p, by exact_mod_cast (by omega : p ≤ 128)⟩
        ⟨Nat.cast_nonneg q, by exact_mod_cast hq⟩ ⟨hA, hA'⟩
        (c := (hP : ℝ) - m * p) (m := m) (by linarith) (by linarith)
      linarith
  have key : (hP : ℝ) + m * (A - p) + ((s + t) / 2 : ℕ) * (B - 16384 * j) -
      D * (max (y₂ - j * 16384) (j * 16384 - y₁) : ℕ) ≤ scaledHeight A B := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · have hb : Nat.ble 0 0 = true := rfl
      have hd : D = 0 := by simp [hD, hj0, hb]
      have he : (s + t) / 2 = 0 := by simp [hs, ht, hj0, hb]
      rw [hd, he]
      have := scaledHeight_mono hA₀ hA₁ le_rfl hB₀
      rw [hj0] at hchord
      simp only [Nat.cast_zero, mul_zero, zero_mul] at hchord ⊢
      linarith
    obtain ⟨hB₁, hB₂⟩ := hB.resolve_left fun he => by simp [hj, he] at hj0
    have hble : Nat.ble j 0 = false := by
      rcases h : Nat.ble j 0 with _ | _
      · rfl
      · have := Nat.le_of_ble_eq_true h
        omega
    simp only [hble] at hs ht hD
    set y : ℝ := 16384 * (j : ℝ)
    have hy : (16384 : ℝ) ≤ y := le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.2 hj0)
    have hcv := convexOn_scaledHeight hA₀ hA₁
    have hstep : ∀ {a a' c : ℝ}, 0 ≤ a → a ≤ a' → a' ≤ 128 → 0 ≤ c →
        scaledHeight a' (c + 16384) - scaledHeight a' c ≤
          scaledHeight a (c + 16384) - scaledHeight a c := by
      intro a a' c h₀ h h' hc
      have := antitoneOn_termHeight_sub (c := c / 2 ^ 20) (d := (c + 16384) / 2 ^ 20)
        (by positivity) (by gcongr; linarith) (mem_half h₀ (h.trans h'))
        (mem_half (h₀.trans h) h') (show a / 256 ≤ a' / 256 by gcongr)
      simp only [scaledHeight]
      simp only at this
      linarith
    have hsle : (s : ℝ) * 16384 ≤ scaledHeight A y - scaledHeight A (y - 16384) := by
      have h₁ := hstep hA₀ hA' (show (q : ℝ) ≤ 128 by exact_mod_cast hq) (sub_nonneg.2 hy)
      have h₂ := low_le_scaledHeight (show q ≤ 128 by omega) (show j ≤ 40 by omega)
      have h₃ := scaledHeight_le_up (show q ≤ 128 by omega) (show j - 1 ≤ 40 by omega)
      rw [sub_add_cancel] at h₁
      rw [Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one, mul_sub, mul_one] at h₃
      rw [hs]
      rcases le_total (low q j) (up q (j - 1)) with h | h
      · rw [Nat.sub_eq_zero_of_le h]
        have := scaledHeight_mono hA₀ hA₁ (sub_nonneg.2 hy) (show y - 16384 ≤ y by linarith)
        simp only [mul_zero, Nat.cast_zero, zero_mul]
        linarith
      · push_cast [Nat.cast_sub h]
        linarith
    have htle : scaledHeight A (y + 16384) - scaledHeight A y ≤ (t : ℝ) * 16384 := by
      have h₁ := hstep (Nat.cast_nonneg p) hA hA₁ (show (0 : ℝ) ≤ y by linarith)
      have h₂ := low_le_scaledHeight (show p ≤ 128 by omega) (show j ≤ 40 by omega)
      have h₃ := scaledHeight_le_up (show p ≤ 128 by omega) (show j + 1 ≤ 40 by omega)
      have h₄ := le_cast_sub (up p (j + 1)) (low p j)
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h₃
      rw [ht]
      push_cast
      linarith
    have hd : (((s + t) / 2 : ℕ) : ℝ) ≤ s + D ∧ (t : ℝ) ≤ ((s + t) / 2 : ℕ) + D := by
      have h₁ : (s + t) / 2 ≤ s + D ∧ t ≤ (s + t) / 2 + D := by omega
      exact ⟨by exact_mod_cast h₁.1, by exact_mod_cast h₁.2⟩
    have hsec : scaledHeight A y + (((s + t) / 2 : ℕ) : ℝ) * (B - y) - D * |B - y| ≤
        scaledHeight A B := by
      rcases lt_trichotomy B y with h | h | h
      · have h₁ := hcv.secant_mono (a := y) (x := B) (y := y + 16384) (mem_univ _) (mem_univ _)
          (mem_univ _) h.ne (by linarith) (by linarith)
        rw [add_sub_cancel_left, le_div_iff₀ (by norm_num : (0 : ℝ) < 16384)] at h₁
        have hle : (scaledHeight A B - scaledHeight A y) / (B - y) ≤ t := by linarith
        rw [div_le_iff_of_neg (sub_neg.2 h)] at hle
        rw [abs_of_neg (sub_neg.2 h)]
        linarith [mul_le_mul_of_nonpos_right hd.2 (sub_nonpos.2 h.le)]
      · simp [h]
      · have h₁ := hcv.secant_mono (a := y) (x := y - 16384) (y := B) (mem_univ _) (mem_univ _)
          (mem_univ _) (by linarith) h.ne' (by linarith)
        rw [sub_sub_cancel_left, div_le_iff_of_neg (by norm_num : -(16384 : ℝ) < 0)] at h₁
        have hle : (s : ℝ) ≤ (scaledHeight A B - scaledHeight A y) / (B - y) := by linarith
        rw [le_div_iff₀ (sub_pos.2 h)] at hle
        rw [abs_of_pos (sub_pos.2 h)]
        linarith [mul_le_mul_of_nonneg_right hd.1 (sub_nonneg.2 h.le)]
    have hmax : |B - y| ≤ ((max (y₂ - j * 16384) (j * 16384 - y₁) : ℕ) : ℝ) := by
      push_cast
      have e₁ := le_cast_sub y₂ (j * 16384)
      have e₂ := le_cast_sub (j * 16384) y₁
      push_cast at e₁ e₂
      rw [abs_le]
      constructor
      · linarith [le_max_right (((y₂ - j * 16384 : ℕ) : ℝ)) ((j * 16384 - y₁ : ℕ) : ℝ)]
      · linarith [le_max_left (((y₂ - j * 16384 : ℕ) : ℝ)) ((j * 16384 - y₁ : ℕ) : ℝ)]
    linarith [mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  push_cast at key ⊢
  linarith

/-- The line across `1/2` holds. -/
theorem middleLine_spec (hp : p < 128) (hq : 128 < q) (hq' : q ≤ 256) (hy₂ : y₂ ≤ 655360)
    (k : LineCont α) :
    ∃ gPos gNeg mPos mNeg : ℕ, middleLine p q aPos aNeg y₁ y₂ k = k gPos gNeg mPos mNeg 0 ∧
      ∀ A B : ℝ, (p : ℝ) ≤ A → A ≤ q → (y₁ : ℝ) ≤ B → B ≤ y₂ →
        termHeight (A / 256) (B / 2 ^ 20) * 2 ^ 46 ≤ (gPos : ℝ) - gNeg +
          ((mPos : ℝ) - mNeg) * (A - ((aPos : ℝ) - aNeg)) := by
  simp only [middleLine, natForce_eq, natMax_eq, natDiv_eq, Nat.sub_eq, Nat.mul_eq, Nat.add_eq]
  set i := max 1 ((p + 128) / 2)
  set j₁ := y₁ / 16384
  set j₂ := stepAbove y₂
  set D := (1 + (up i j₁ + up i j₂ - (low (i - 1) j₁ + low (i + 1) j₂))) / 2
  set mP := 65536 * (low (i + 1) j₂ + D)
  set mN := 65536 * up i j₂
  set g₀ := 65536 * (up i j₂ + D * max (i - p) (128 - i))
  set u₁ := mN * (128 - i) - (g₀ + mP * (128 - i))
  set u₂ := mN * (q - i) - (g₀ + u₁ + (mP * (q - i) + 65536 * low (256 - q) j₁))
  refine ⟨_, _, _, _, rfl, fun A B hA hA' hB hB' => ?_⟩
  show scaledHeight A B ≤ _
  have hi : 1 ≤ i ∧ i ≤ 127 := by omega
  have hj := stepAbove_spec y₂
  have hy : y₁ ≤ y₂ := by exact_mod_cast hB.trans hB'
  have hj₁ : (16384 : ℝ) * j₁ ≤ B :=
    le_trans (by exact_mod_cast (show 16384 * j₁ ≤ y₁ by omega)) hB
  have hj₂ : B ≤ 16384 * j₂ := hB'.trans (by exact_mod_cast hj.1)
  have hB₀ : 0 ≤ B := (Nat.cast_nonneg y₁).trans hB
  have hmP : (mP : ℝ) = 65536 * ((low (i + 1) j₂ : ℝ) + D) := by
    simp only [mP]; push_cast; ring
  have hmN : (mN : ℝ) = 65536 * (up i j₂ : ℝ) := by simp only [mN]; push_cast; ring
  set m : ℝ := (mP : ℝ) - mN with hm
  suffices h : scaledHeight A B ≤ ((g₀ + u₁ + u₂ : ℕ) : ℝ) + m * (A - i) by
    push_cast at h ⊢
    rw [hm] at h
    linarith
  have hz : (0 : ℝ) ≤ ((g₀ + u₁ + u₂ : ℕ) : ℝ) + m * (128 - i) := by
    have e : ((128 - i : ℕ) : ℝ) = 128 - i := by rw [Nat.cast_sub (by omega)]; norm_num
    have h : mN * (128 - i) ≤ g₀ + u₁ + u₂ + mP * (128 - i) := by omega
    have h' : ((mN * (128 - i) : ℕ) : ℝ) ≤ ((g₀ + u₁ + u₂ + mP * (128 - i) : ℕ) : ℝ) :=
      Nat.cast_le.2 h
    push_cast [e] at h' ⊢
    rw [hm]
    linarith
  rcases le_total A 128 with hA₁ | hA₁
  · have hA₀ : 0 ≤ A := (Nat.cast_nonneg p).trans hA
    have ht := scaledHeight_le_tangent (D := D) hi.1 hi.2 (hj.2 hy₂) hA₀ hA₁ hj₁ hj₂
      (Or.inr (by
        have hD' := le_two_mul_slopeError (up i j₁ + up i j₂) (low (i - 1) j₁ + low (i + 1) j₂)
        push_cast at hD'
        exact hD'))
    have hu := (scaledHeight_mono (Nat.cast_nonneg i)
      (show (i : ℝ) ≤ 128 by exact_mod_cast (by omega : i ≤ 128)) hB₀ hj₂).trans
      (scaledHeight_le_up (show i ≤ 128 by omega) (hj.2 hy₂))
    have he := mul_le_mul_of_nonneg_left
      (abs_sub_le_natMax (q := 128) (i := i) hA (by exact_mod_cast hA₁))
      (show (0 : ℝ) ≤ 65536 * D by positivity)
    have hg₀ : (g₀ : ℝ) = 65536 * ((up i j₂ : ℝ) + D * (max (i - p) (128 - i) : ℕ)) := by
      simp only [g₀]; push_cast; ring
    rw [hm, hmP, hmN]
    push_cast at he hg₀ ⊢
    linarith [(Nat.cast_nonneg u₁ : (0 : ℝ) ≤ u₁), (Nat.cast_nonneg u₂ : (0 : ℝ) ≤ u₂)]
  · set r := 256 - q
    have hr : r < 128 := by omega
    have hr' : (r : ℝ) = 256 - q := by simp [r, Nat.cast_sub hq']
    have hlow := (low_le_scaledHeight (show r ≤ 128 by omega)
      (show j₁ ≤ 40 by omega)).trans (scaledHeight_mono (Nat.cast_nonneg r)
      (show (r : ℝ) ≤ 128 by exact_mod_cast hr.le) (by positivity) hj₁)
    have hend : -(65536 * (low r j₁ : ℝ)) ≤ ((g₀ + u₁ + u₂ : ℕ) : ℝ) + m * (q - i) := by
      have h : mN * (q - i) ≤ g₀ + u₁ + u₂ + (mP * (q - i) + 65536 * low r j₁) := by
        simp only [u₂, r]
        omega
      have h' : ((mN * (q - i) : ℕ) : ℝ) ≤
          ((g₀ + u₁ + u₂ + (mP * (q - i) + 65536 * low r j₁) : ℕ) : ℝ) := Nat.cast_le.2 h
      push_cast [Nat.cast_sub (show i ≤ q by omega)] at h' ⊢
      rw [hm]
      linarith
    have hsym : scaledHeight A B = -scaledHeight (256 - A) B := by
      have hq256 : (q : ℝ) ≤ 256 := by exact_mod_cast hq'
      have e := termHeight_one_sub (a := A / 256) ⟨by linarith, by linarith⟩ (B / 2 ^ 20)
      rw [show 1 - A / 256 = (256 - A) / 256 by ring] at e
      simp only [scaledHeight]
      rw [e]
      ring
    have h128 : scaledHeight 128 B = 0 := by
      rw [scaledHeight, show (128 : ℝ) / 256 = 1 / 2 by norm_num, termHeight_half, zero_mul]
    have hc := le_of_concaveOn (concaveOn_scaledHeight B) (p := (r : ℝ)) (q := 128)
      ⟨Nat.cast_nonneg r, by exact_mod_cast hr.le⟩ ⟨by norm_num, le_rfl⟩
      (x := 256 - A) ⟨by rw [hr']; linarith, by linarith⟩
      (c := -(((g₀ + u₁ + u₂ : ℕ) : ℝ) + m * (256 - i))) (m := m)
      (by rw [hr'] at hlow ⊢; linarith) (by simp only [h128]; linarith)
    rw [hsym]
    linarith

end VolumeConjecture.ModularityAux
