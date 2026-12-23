import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.BoxBounds
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.HeightBound
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Majorant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds.Curvature
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Bounds.Majorant

/-!
# An integer test of upper bounds of the majorant of `7₂`

A box bounds the four arguments on the grid of step `1/256`; the imaginary parts are affine in the
real ones.  On a box each term of the majorant has an affine bound from the tables and so has the
bilinear part, so that the corners decide.  Boxes are halved until they pass.  Numbers are
evaluated before they are passed on, so that the kernel meets the same closed calls again.

## Main definitions

* `VolumeConjecture.Expansion.SevenTwo.BoundCase`: the data; `BoundCase.check`: the test.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.BoundCase.majorant_lt`
-/

open scoped Real

namespace VolumeConjecture.Expansion.SevenTwo

open GridTable

/-- A pair of integers handed on after its evaluation. -/
def evalPair {α : Type*} (I : ℤ × ℤ) (k : ℤ × ℤ → α) : α :=
  forceInt I.1 fun a => forceInt I.2 fun b => k (a, b)

@[simp] theorem evalPair_eq {α : Type*} (I : ℤ × ℤ) (k : ℤ × ℤ → α) : evalPair I k = k I := by
  simp [evalPair, forceInt_eq]

/-- Bounds of the arguments `n - s`, `t`, `s - t`, `n`, in steps of the grid. -/
structure ArgBox where
  /-- Bounds of `n - s`. -/
  first : ℤ × ℤ
  /-- Bounds of `t`. -/
  second : ℤ × ℤ
  /-- Bounds of `s - t`. -/
  third : ℤ × ℤ
  /-- Bounds of `n`. -/
  total : ℤ × ℤ

/-- A real number lies between integer bounds. -/
def Within (I : ℤ × ℤ) (a : ℝ) : Prop := (I.1 : ℝ) ≤ a ∧ a ≤ I.2

/-- A box handed on after its evaluation. -/
noncomputable def ArgBox.eval {α : Type*} (b : ArgBox) (k : ArgBox → α) : α :=
  evalPair b.first fun p => evalPair b.second fun q => evalPair b.third fun r =>
    evalPair b.total fun n => k ⟨p, q, r, n⟩

@[simp] theorem ArgBox.eval_eq {α : Type*} (b : ArgBox) (k : ArgBox → α) : b.eval k = k b := by
  simp [ArgBox.eval]

/-- The point lies in the box. -/
def ArgBox.Mem (b : ArgBox) (x : Fin 3 → ℝ) : Prop :=
  Within b.first ((x 0 - x 1) * 256) ∧ Within b.second (x 2 * 256) ∧
    Within b.third ((x 1 - x 2) * 256) ∧ Within b.total (x 0 * 256)

/-- An affine function of the four arguments. -/
structure ArgForm where
  /-- The constant. -/
  const : ℤ
  /-- The coefficient of `n - s`. -/
  first : ℤ
  /-- The coefficient of `t`. -/
  second : ℤ
  /-- The coefficient of `s - t`. -/
  third : ℤ
  /-- The coefficient of `n`. -/
  total : ℤ

namespace ArgForm

/-- The value at a point in steps of the grid. -/
noncomputable def eval (f : ArgForm) (x : Fin 3 → ℝ) : ℝ :=
  f.const + f.first * ((x 0 - x 1) * 256) + f.second * (x 2 * 256) +
    f.third * ((x 1 - x 2) * 256) + f.total * (x 0 * 256)

/-- The largest value of a multiple on an interval. -/
def topOf (c : ℤ) (I : ℤ × ℤ) : ℤ := max (c * I.1) (c * I.2)

/-- An upper bound of the values on a box, `n` being the sum, with the multiplier `m`. -/
def upperWith (f : ArgForm) (b : ArgBox) (m : ℤ) : ℤ :=
  f.const + topOf (f.first + f.total - m) b.first + topOf (f.second + f.total - m) b.second +
    topOf (f.third + f.total - m) b.third + topOf m b.total

/-- The least of these bounds for the multipliers that kill one coefficient. -/
def upper (f : ArgForm) (b : ArgBox) : ℤ :=
  min (min (f.upperWith b f.total) (f.upperWith b (f.first + f.total)))
    (min (f.upperWith b (f.second + f.total)) (f.upperWith b (f.third + f.total)))

theorem le_topOf (c : ℤ) {I : ℤ × ℤ} {a : ℝ} (h : Within I a) : (c : ℝ) * a ≤ (topOf c I : ℤ) := by
  rw [topOf, Int.cast_max, Int.cast_mul, Int.cast_mul]
  rcases le_total (0 : ℝ) c with hc | hc
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left h.2 hc)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left h.1 hc)

theorem eval_le_upperWith (f : ArgForm) {b : ArgBox} {x : Fin 3 → ℝ} (h : b.Mem x) (m : ℤ) :
    f.eval x ≤ (f.upperWith b m : ℤ) := by
  have h1 := le_topOf (f.first + f.total - m) h.1
  have h2 := le_topOf (f.second + f.total - m) h.2.1
  have h3 := le_topOf (f.third + f.total - m) h.2.2.1
  have h4 := le_topOf m h.2.2.2
  simp only [eval, upperWith, Int.cast_add]
  push_cast at h1 h2 h3
  linarith

theorem eval_le_upper (f : ArgForm) {b : ArgBox} {x : Fin 3 → ℝ} (h : b.Mem x) :
    f.eval x ≤ (f.upper b : ℤ) := by
  simp only [upper, Int.cast_min]
  exact le_min (le_min (f.eval_le_upperWith h _) (f.eval_le_upperWith h _))
    (le_min (f.eval_le_upperWith h _) (f.eval_le_upperWith h _))

end ArgForm

/-! ### Bounds of the terms on intervals -/

/-- A bound of the modulus of an imaginary part, in units of `2⁻²³`. -/
def absHeight (o : ℤ × ℤ) (σ : ℤ) (I : ℤ × ℤ) : ℕ :=
  (max (-(o.1 + σ * I.1)) (o.2 + σ * I.2) * 8).toNat

/-- The chord left of the axis, `lo` being the end and `e` the affine bound there. -/
def negLine (lo : ℤ) (e : ℤ × ℤ) (w : ℕ) : ℤ × ℤ :=
  let u := -(-(piUp * w * 64) / 2 ^ 40)
  let v := e.1 + -(-(e.2 * w) / 2 ^ 23)
  let m := (u - v) / -lo
  (max u (v - m * lo), m)

/-- The affine bound of the height of one of the arguments `n - s`, `t`, `s - t`. -/
noncomputable def argLine (lo : ℤ) (e : ℤ × ℤ) (w : ℕ) (I : ℤ × ℤ) : Option (ℤ × ℤ) :=
  if lo ≤ I.1 ∧ I.2 ≤ 0 ∧ 0 ≤ e.2 ∧ lo < 0 then some (negLine lo e w)
  else if 0 ≤ I.1 ∧ I.2 ≤ 128 then
    forceNat (max 1 (min 127 ((I.1 + I.2) / 2).toNat)) fun i => forceNat w fun w =>
      heightLine i w I.1.toNat I.2.toNat
  else if 128 ≤ I.1 ∧ I.2 ≤ 256 then lobLine 1 I.1.toNat I.2.toNat
  else none

/-- The affine bound of the height of `n`, counted `-3` times. -/
noncomputable def numLine (w : ℕ) (I : ℤ × ℤ) : Option (ℤ × ℤ) :=
  if 0 ≤ I.1 ∧ I.2 ≤ 128 then lobLine (-3) I.1.toNat I.2.toNat
  else if 128 ≤ I.1 ∧ I.2 ≤ 256 then
    forceNat (max 1 (min 127 ((512 - I.1 - I.2) / 2).toNat)) fun i => forceNat w fun w =>
      (heightLine i w (256 - I.2).toNat (256 - I.1).toNat).map fun gm =>
        (3 * (gm.1 + 256 * gm.2), -(3 * gm.2))
  else none

/-! ### The test of a box -/

/-- The data of a bound. -/
structure BoundCase where
  /-- The offsets of the imaginary parts of the four arguments, in units of `2⁻²⁰`. -/
  offset : Fin 4 → ℤ × ℤ
  /-- The slope of the imaginary parts, in units of `2⁻²⁰` per step. -/
  slope : ℤ
  /-- The affine bounds at the least arguments, in units of `2⁻³⁰`. -/
  edge : Fin 3 → ℤ × ℤ
  /-- The height whose multiple by `2π` is subtracted, in units of `2⁻²⁰`. -/
  extra : ℤ
  /-- The level, in units of `2⁻³⁰`. -/
  level : ℤ

namespace BoundCase

variable (C : BoundCase)

/-- The largest modulus on a box of the factor of an imaginary part in the bilinear part. -/
def factorMax (lo hi : ℤ) : ℤ := max (-lo) hi

/-- An affine bound on a box of twice the bilinear part, in units of `2⁻²⁸`. -/
def linForm (b : ArgBox) : ArgForm :=
  let p := (C.offset 0).1 + (C.offset 0).2
  let q := (C.offset 1).1 + (C.offset 1).2
  let r := (C.offset 2).1 + (C.offset 2).2
  let m := (b.second.1 + b.second.2) / 2
  let k := (b.second.1 + b.second.2 + b.third.1 + b.third.2) / 2
  let l := (b.total.1 + b.total.2) / 2
  { const := p * 768 + q * 1792 + r * 1280 +
      ((C.offset 0).2 - (C.offset 0).1) *
        factorMax (b.first.1 - 3 * b.total.2 + 768) (b.first.2 - 3 * b.total.1 + 768) +
      ((C.offset 1).2 - (C.offset 1).1) *
        factorMax (-7 * b.second.2 - 4 * b.third.2 - 3 * b.total.2 + 1792)
          (-7 * b.second.1 - 4 * b.third.1 - 3 * b.total.1 + 1792) +
      ((C.offset 2).2 - (C.offset 2).1) *
        factorMax (-3 * b.third.2 - 4 * b.second.2 - 3 * b.total.2 + 1280)
          (-3 * b.third.1 - 4 * b.second.1 - 3 * b.total.1 + 1280) +
      2 * C.slope * (-(b.first.1 * b.first.2) - b.third.1 * b.third.2 + 3 * m ^ 2 + 4 * k ^ 2 +
        3 * l ^ 2)
    first := p + 2 * C.slope * (b.first.1 + b.first.2 + 768)
    second := -7 * q - 4 * r + 2 * C.slope * (-6 * m - 8 * k + 1792)
    third := -4 * q - 3 * r + 2 * C.slope * (b.third.1 + b.third.2 - 8 * k + 1280)
    total := -3 * p - 3 * q - 3 * r + 2 * C.slope * (-6 * l) }

/-- The affine bounds of the four terms on a box. -/
noncomputable def termLines (b : ArgBox) : Option ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  (argLine (-36) (C.edge 0) (absHeight (C.offset 0) C.slope b.first) b.first).bind fun u =>
  (argLine (-36) (C.edge 1) (absHeight (C.offset 1) C.slope b.second) b.second).bind fun v =>
  (argLine (-23) (C.edge 2) (absHeight (C.offset 2) C.slope b.third) b.third).bind fun w =>
  (numLine (absHeight (C.offset 3) C.slope b.total) b.total).map fun z => (u, v, w, z)

/-- The affine bound of the majorant on a box from the bounds of the terms, at the value `P` of `π`,
in units of `2⁻⁷⁰`. -/
def boxForm (b : ArgBox) (L : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) (P : ℤ) : ArgForm :=
  let f := C.linForm b
  { const := (L.1.1 + L.2.1.1 + L.2.2.1.1 + L.2.2.2.1) * 2 ^ 40 +
      P * (2 * f.const - 2048 * C.extra)
    first := L.1.2 * 2 ^ 40 + P * (2 * f.first)
    second := L.2.1.2 * 2 ^ 40 + P * (2 * f.second)
    third := L.2.2.1.2 * 2 ^ 40 + P * (2 * f.third)
    total := L.2.2.2.2 * 2 ^ 40 + P * (2 * f.total) }

/-- The bound holds on the box by one affine bound. -/
noncomputable def boxPasses (b : ArgBox) : Bool :=
  decide (0 ≤ C.slope) &&
    ((C.termLines b).map fun L =>
      evalPair L.1 fun u => evalPair L.2.1 fun v => evalPair L.2.2.1 fun w =>
        evalPair L.2.2.2 fun z =>
          decide ((C.boxForm b (u, v, w, z) piDown).upper b < C.level * 2 ^ 40) &&
          decide ((C.boxForm b (u, v, w, z) piUp).upper b < C.level * 2 ^ 40)).getD false

/-- The box shrunk by the equation of the sum. -/
def tighten (b : ArgBox) : ArgBox where
  first := (max b.first.1 (b.total.1 - b.second.2 - b.third.2),
    min b.first.2 (b.total.2 - b.second.1 - b.third.1))
  second := (max b.second.1 (b.total.1 - b.first.2 - b.third.2),
    min b.second.2 (b.total.2 - b.first.1 - b.third.1))
  third := (max b.third.1 (b.total.1 - b.first.2 - b.second.2),
    min b.third.2 (b.total.2 - b.first.1 - b.second.1))
  total := (max b.total.1 (b.first.1 + b.second.1 + b.third.1),
    min b.total.2 (b.first.2 + b.second.2 + b.third.2))

/-- A box without points. -/
def isVoid (b : ArgBox) : Bool :=
  decide (b.first.2 < b.first.1) || decide (b.second.2 < b.second.1) ||
    decide (b.third.2 < b.third.1) || decide (b.total.2 < b.total.1)

/-- An interval with `c` strictly inside. -/
def holds (c : ℤ) (I : ℤ × ℤ) : Bool := decide (I.1 < c) && decide (c < I.2)

/-- Where to halve: an argument, by number, and a step. -/
def cutAt (b : ArgBox) : ℕ × ℤ :=
  if holds 0 b.first then (0, 0) else if holds 0 b.second then (1, 0)
  else if holds 0 b.third then (2, 0) else if holds 128 b.first then (0, 128)
  else if holds 128 b.second then (1, 128) else if holds 128 b.third then (2, 128)
  else if holds 128 b.total then (3, 128)
  else
    let u := b.first.2 - b.first.1
    let v := b.second.2 - b.second.1
    let w := b.third.2 - b.third.1
    let z := b.total.2 - b.total.1
    if max (max v w) z ≤ u then (0, (b.first.1 + b.first.2) / 2)
    else if max w z ≤ v then (1, (b.second.1 + b.second.2) / 2)
    else if z ≤ w then (2, (b.third.1 + b.third.2) / 2)
    else (3, (b.total.1 + b.total.2) / 2)

/-- The part of the box below a step of one argument. -/
def below (b : ArgBox) : ℕ × ℤ → ArgBox
  | (0, c) => { b with first := (b.first.1, c) }
  | (1, c) => { b with second := (b.second.1, c) }
  | (2, c) => { b with third := (b.third.1, c) }
  | (_, c) => { b with total := (b.total.1, c) }

/-- The part of the box above a step of one argument. -/
def above (b : ArgBox) : ℕ × ℤ → ArgBox
  | (0, c) => { b with first := (c, b.first.2) }
  | (1, c) => { b with second := (c, b.second.2) }
  | (2, c) => { b with third := (c, b.third.2) }
  | (_, c) => { b with total := (c, b.total.2) }

/-- The test: halving until every part passes. -/
noncomputable def check : ℕ → ArgBox → Bool
  | 0, _ => false
  | k + 1, b =>
    (tighten b).eval fun t =>
      isVoid t || C.boxPasses t ||
        (check k (below t (cutAt t)) && check k (above t (cutAt t)))

/-! ### Soundness -/

variable {C} {x y : Fin 3 → ℝ} {b : ArgBox}

/-- The affine bounds at the least arguments, as real numbers. -/
noncomputable def edgeBound (C : BoundCase) (j : Fin 3) : ℝ × ℝ :=
  ((C.edge j).1 / 2 ^ 30, (C.edge j).2 / 2 ^ 30)

/-- The imaginary parts are those of the case. -/
def Fits (C : BoundCase) (x y : Fin 3 → ℝ) : Prop :=
  (∀ j : Fin 3,
    Within (C.offset j.castSucc) (argMap y j * 2 ^ 20 - C.slope * (argMap x j * 256))) ∧
  Within (C.offset (Fin.last 3)) (y 0 * 2 ^ 20 - C.slope * (x 0 * 256))

theorem abs_le_absHeight {o I : ℤ × ℤ} {σ : ℤ} (hσ : 0 ≤ σ) {a c : ℝ} (ha : Within I a)
    (hc : Within o (c * 2 ^ 20 - σ * a)) :
    |c| * heightUnit ≤ (absHeight o σ I : ℕ) := by
  have hσ' : (0 : ℝ) ≤ σ := Int.cast_nonneg hσ
  have h1 := mul_le_mul_of_nonneg_left ha.1 hσ'
  have h2 := mul_le_mul_of_nonneg_left ha.2 hσ'
  have h : |c| * 2 ^ 20 ≤ ((max (-(o.1 + σ * I.1)) (o.2 + σ * I.2) : ℤ) : ℝ) := by
    push_cast
    rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h]; exact le_max_of_le_right (by linarith [hc.2])
    · rw [abs_of_nonpos h]; exact le_max_of_le_left (by linarith [hc.1])
  have h8 : ((max (-(o.1 + σ * I.1)) (o.2 + σ * I.2) * 8 : ℤ) : ℝ) ≤
      (absHeight o σ I : ℕ) := by
    exact_mod_cast Int.self_le_toNat _
  push_cast at h h8
  rw [show ((heightUnit : ℕ) : ℝ) = 2 ^ 20 * 8 by norm_num [heightUnit]]
  linarith

theorem le_negLine {lo : ℤ} {e : ℤ × ℤ} {w : ℕ} (hlo : lo < 0) (he : 0 ≤ e.2) {A c : ℝ}
    (hA : (lo : ℝ) ≤ A) (hA0 : A ≤ 0) (hc : |c| * heightUnit ≤ w) :
    (A / lo * ((e.1 : ℝ) / 2 ^ 30 + (e.2 : ℝ) / 2 ^ 30 * |c|) +
      (1 - A / lo) * (π * |c| / 2)) * (unit : ℕ) ≤
      ((negLine lo e w).1 : ℝ) + (negLine lo e w).2 * A := by
  simp only [negLine]
  set u := -(-(piUp * w * 64) / 2 ^ 40) with hu
  set v := e.1 + -(-(e.2 * w) / 2 ^ 23) with hv
  set m := (u - v) / -lo
  have hlo' : (lo : ℝ) < 0 := by exact_mod_cast hlo
  have he' : (0 : ℝ) ≤ e.2 := Int.cast_nonneg he
  rw [show ((heightUnit : ℕ) : ℝ) = 2 ^ 23 by norm_num [heightUnit]] at hc
  have hU : π * |c| / 2 * (unit : ℕ) ≤ u := by
    have h : ((-(piUp * w * 64) / 2 ^ 40 : ℤ) : ℝ) * 2 ^ 40 ≤ -((piUp : ℝ) * w * 64) := by
      exact_mod_cast Int.ediv_mul_le (-(piUp * w * 64)) (by norm_num : (2 : ℤ) ^ 40 ≠ 0)
    have h1 := mul_le_mul pi_bounds.2 hc (by positivity) (Real.pi_pos.le.trans (by
      linarith [pi_bounds.2, Real.pi_pos]))
    rw [hu, Int.cast_neg, show ((unit : ℕ) : ℝ) = 2 ^ 30 by norm_num [unit]]
    linarith
  have hV : ((e.1 : ℝ) / 2 ^ 30 + (e.2 : ℝ) / 2 ^ 30 * |c|) * (unit : ℕ) ≤ v := by
    have h : ((-(e.2 * w) / 2 ^ 23 : ℤ) : ℝ) * 2 ^ 23 ≤ -((e.2 : ℝ) * w) := by
      exact_mod_cast Int.ediv_mul_le (-(e.2 * w)) (by norm_num : (2 : ℤ) ^ 23 ≠ 0)
    have h1 := mul_le_mul_of_nonneg_left hc he'
    rw [hv, Int.cast_add, Int.cast_neg, show ((unit : ℕ) : ℝ) = 2 ^ 30 by norm_num [unit]]
    linarith
  have hθ : 0 ≤ A / lo := div_nonneg_of_nonpos hA0 hlo'.le
  have hθ' : A / lo ≤ 1 := (div_le_one_of_neg hlo').2 hA
  have hg0 : ((u : ℤ) : ℝ) ≤ (max u (v - m * lo) : ℤ) := Int.cast_le.2 (le_max_left _ _)
  have hg1 : ((v - m * lo : ℤ) : ℝ) ≤ (max u (v - m * lo) : ℤ) := Int.cast_le.2 (le_max_right _ _)
  push_cast at hg0 hg1 ⊢
  have k1 := mul_le_mul_of_nonneg_left hV hθ
  have k2 := mul_le_mul_of_nonneg_left hU (sub_nonneg.2 hθ')
  have k3 := mul_le_mul_of_nonneg_left hg1 hθ
  have k4 := mul_le_mul_of_nonneg_left hg0 (sub_nonneg.2 hθ')
  have e1 : (m : ℝ) * lo * (A / lo) = m * A := by
    rw [mul_assoc, mul_div_cancel₀ _ hlo'.ne]
  linarith

theorem le_lobLine {c : ℤ} {I : ℤ × ℤ} {gm : ℤ × ℤ} (h0 : 0 ≤ I.1) (h256 : I.2 ≤ 256)
    (h : lobLine c I.1.toNat I.2.toNat = some gm) {A : ℝ} (hA : Within I A) :
    c * termHeight (A / 256) 0 * (unit : ℕ) ≤ gm.1 + gm.2 * A := by
  have h12 : I.1 ≤ I.2 := by exact_mod_cast hA.1.trans hA.2
  have e1 : ((I.1.toNat : ℕ) : ℝ) = I.1 := by exact_mod_cast Int.toNat_of_nonneg h0
  have e2 : ((I.2.toNat : ℕ) : ℝ) = I.2 := by exact_mod_cast Int.toNat_of_nonneg (h0.trans h12)
  have h := lobLine_spec h (a := A) (by omega) (by rw [e1]; exact hA.1) (by rw [e2]; exact hA.2)
  rwa [lobFun, mul_div_assoc π A, ← termHeight_zero_right] at h

theorem le_argLine {lo : ℤ} {e : ℤ × ℤ} {w : ℕ} {I gm : ℤ × ℤ}
    (h : argLine lo e w I = some gm) {A c : ℝ} (hA : Within I A)
    (hc : |c| * heightUnit ≤ w) :
    argBound (lo / 256) ((e.1 : ℝ) / 2 ^ 30, (e.2 : ℝ) / 2 ^ 30) (A / 256) c * (unit : ℕ) ≤
      gm.1 + gm.2 * A := by
  have hcast : ∀ {k : ℤ}, 0 ≤ k → ((k.toNat : ℕ) : ℝ) = k := fun hk => by
    exact_mod_cast Int.toNat_of_nonneg hk
  simp only [argLine, forceNat_eq] at h
  split_ifs at h with h1 h2 h3
  · obtain ⟨h11, h12, h13, h14⟩ := h1
    obtain rfl := Option.some_inj.1 h
    have hA0 : A ≤ 0 := hA.2.trans (by exact_mod_cast h12)
    rw [argBound]
    split_ifs with hneg hhalf
    · rw [div_div_div_cancel_right₀ (by norm_num : (256 : ℝ) ≠ 0)]
      exact le_negLine h14 h13 (le_trans (by exact_mod_cast h11) hA.1) hA0 hc
    · obtain rfl : A = 0 := by linarith
      have := le_negLine (e := e) h14 h13 (by exact_mod_cast h14.le) le_rfl hc
      simpa [termHeight_zero_left] using this
    · linarith
  · obtain ⟨h21, h22⟩ := h2
    have h12 : I.1 ≤ I.2 := by exact_mod_cast hA.1.trans hA.2
    have hA1 : 0 ≤ A := le_trans (by exact_mod_cast h21) hA.1
    have hA2 : A ≤ 128 := hA.2.trans (by exact_mod_cast h22)
    have := heightLine_spec h (a := A) (by rw [hcast h21]; exact hA.1)
      (by rw [hcast (h21.trans h12)]; exact hA.2) hc
    rw [argBound, if_neg (by linarith)]
    split_ifs with hhalf
    · exact this
    · obtain rfl : A = 128 := by linarith
      refine le_trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) (Nat.cast_nonneg _)) this
      rw [show (128 : ℝ) / 256 = 1 / 2 by norm_num]
      have := termHeight_zero_le (a := 1 / 2) (by norm_num) c
      have := termHeight_le_zero_right (a := 1 / 2) (by norm_num) c
      linarith
  · obtain ⟨h31, h32⟩ := h3
    have hA1 : 128 ≤ A := le_trans (by exact_mod_cast h31) hA.1
    have := le_lobLine (by omega) h32 h hA
    rw [argBound, if_neg (by linarith), if_neg (by linarith)]
    simpa using this

theorem le_numLine {w : ℕ} {I gm : ℤ × ℤ} (h : numLine w I = some gm) {A c : ℝ}
    (hA : Within I A) (hc : |c| * heightUnit ≤ w) :
    numBound (A / 256) c * (unit : ℕ) ≤ gm.1 + gm.2 * A := by
  have h12 : I.1 ≤ I.2 := by exact_mod_cast hA.1.trans hA.2
  have hhalf : ∀ v : ℝ, termHeight (1 / 2) v = 0 := fun v => by
    have := termHeight_one_sub (a := 1 / 2) (by norm_num) v
    norm_num at this
    linarith
  simp only [numLine, forceNat_eq] at h
  split_ifs at h with h1 h2
  · have hA2 : A ≤ 128 := hA.2.trans (by exact_mod_cast h1.2)
    have := le_lobLine h1.1 (by omega) h hA
    rw [numBound]
    split_ifs with hlt
    · simpa using this
    · obtain rfl : A = 128 := by linarith
      rw [show (128 : ℝ) / 256 = 1 / 2 by norm_num, hhalf] at this
      rw [show 1 - (128 : ℝ) / 256 = 1 / 2 by norm_num, hhalf]
      simpa using this
  · obtain ⟨h21, h22⟩ := h2
    obtain ⟨gm', h', rfl⟩ := Option.map_eq_some_iff.1 h
    have hA1 : 128 ≤ A := le_trans (by exact_mod_cast h21) hA.1
    have e1 : (((256 - I.2).toNat : ℕ) : ℝ) = 256 - I.2 := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ 256 - I.2)
    have e2 : (((256 - I.1).toNat : ℕ) : ℝ) = 256 - I.1 := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ 256 - I.1)
    have := heightLine_spec h' (a := 256 - A) (by rw [e1]; linarith [hA.2])
      (by rw [e2]; linarith [hA.1]) hc
    rw [sub_div, div_self (by norm_num : (256 : ℝ) ≠ 0)] at this
    rw [numBound, if_neg (by linarith)]
    push_cast
    linarith

theorem lin_le_linForm (hσ : 0 ≤ C.slope) (hb : b.Mem x) (hy : C.Fits x y) :
    2 * (linPart (argMap x) (argMap y) * 2 ^ 28) ≤ (C.linForm b).eval x := by
  obtain ⟨hf, hs, ht, hn⟩ := hb
  set A := (x 0 - x 1) * 256 with hA
  set B := x 2 * 256 with hB
  set D := (x 1 - x 2) * 256 with hD
  set N := x 0 * 256 with hN
  have hsum : N = A + B + D := by rw [hA, hB, hD, hN]; ring
  have hW : ∀ {I : ℤ × ℤ} {r W : ℝ} {lo hi : ℤ}, Within I r → (lo : ℝ) ≤ W → W ≤ hi →
      2 * (r * W) ≤ ((I.1 + I.2 : ℤ) : ℝ) * W + ((I.2 - I.1 : ℤ) : ℝ) * factorMax lo hi := by
    intro I r W lo hi hr hlo hhi
    have hm : |W| ≤ ((factorMax lo hi : ℤ) : ℝ) := by
      rw [factorMax, Int.cast_max, abs_le']
      push_cast
      exact ⟨le_max_of_le_right hhi, le_max_of_le_left (by linarith)⟩
    have hd : |2 * r - ((I.1 + I.2 : ℤ) : ℝ)| ≤ ((I.2 - I.1 : ℤ) : ℝ) := by
      rw [abs_le]; push_cast; constructor <;> linarith [hr.1, hr.2]
    have := (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul hd hm (abs_nonneg W) ((abs_nonneg _).trans hd)))
    nlinarith
  have h0 := hy.1 0
  have h1 := hy.1 1
  have h2 := hy.1 2
  simp [argMap] at h0 h1 h2
  have w1 := hW h0 (W := A - 3 * N + 768) (lo := b.first.1 - 3 * b.total.2 + 768)
    (hi := b.first.2 - 3 * b.total.1 + 768) (by push_cast; linarith [hf.1, hn.2])
    (by push_cast; linarith [hf.2, hn.1])
  have w2 := hW h1 (W := -7 * B - 4 * D - 3 * N + 1792)
    (lo := -7 * b.second.2 - 4 * b.third.2 - 3 * b.total.2 + 1792)
    (hi := -7 * b.second.1 - 4 * b.third.1 - 3 * b.total.1 + 1792)
    (by push_cast; linarith [hs.2, ht.2, hn.2]) (by push_cast; linarith [hs.1, ht.1, hn.1])
  have w3 := hW h2 (W := -3 * D - 4 * B - 3 * N + 1280)
    (lo := -3 * b.third.2 - 4 * b.second.2 - 3 * b.total.2 + 1280)
    (hi := -3 * b.third.1 - 4 * b.second.1 - 3 * b.total.1 + 1280)
    (by push_cast; linarith [hs.2, ht.2, hn.2]) (by push_cast; linarith [hs.1, ht.1, hn.1])
  have hσ' : (0 : ℝ) ≤ C.slope := Int.cast_nonneg hσ
  have sq1 : A ^ 2 ≤ (b.first.1 + b.first.2 : ℝ) * A - b.first.1 * b.first.2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hf.1) (sub_nonneg.2 hf.2)]
  have sq3 : D ^ 2 ≤ (b.third.1 + b.third.2 : ℝ) * D - b.third.1 * b.third.2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)]
  simp only [linForm, ArgForm.eval, ← hA, ← hB, ← hD, ← hN]
  push_cast at w1 w2 w3 ⊢
  set m : ℝ := (((b.second.1 + b.second.2) / 2 : ℤ) : ℝ)
  set k : ℝ := (((b.second.1 + b.second.2 + b.third.1 + b.third.2) / 2 : ℤ) : ℝ)
  set l : ℝ := (((b.total.1 + b.total.2) / 2 : ℤ) : ℝ)
  have q := mul_le_mul_of_nonneg_left
    (show A ^ 2 + D ^ 2 - 3 * B ^ 2 - 4 * (B + D) ^ 2 - 3 * N ^ 2 ≤
      (b.first.1 + b.first.2 : ℝ) * A - b.first.1 * b.first.2 +
        ((b.third.1 + b.third.2 : ℝ) * D - b.third.1 * b.third.2) - 3 * (2 * m * B - m ^ 2) -
          4 * (2 * k * (B + D) - k ^ 2) - 3 * (2 * l * N - l ^ 2) by
    nlinarith [sq_nonneg (B - m), sq_nonneg (B + D - k), sq_nonneg (N - l)])
    (mul_nonneg two_pos.le hσ')
  have key : 2 * (linPart (argMap x) (argMap y) * 2 ^ 28) =
      2 * (((x 0 - x 1) * 0 + ((y 0 - y 1) * 2 ^ 20 - C.slope * A)) * (A - 3 * N + 768)) +
      2 * ((y 2 * 2 ^ 20 - C.slope * B) * (-7 * B - 4 * D - 3 * N + 1792)) +
      2 * (((y 1 - y 2) * 2 ^ 20 - C.slope * D) * (-3 * D - 4 * B - 3 * N + 1280)) +
      2 * C.slope * (A ^ 2 + D ^ 2 - 3 * B ^ 2 - 4 * (B + D) ^ 2 - 3 * N ^ 2 +
        768 * A + 1792 * B + 1280 * D) := by
    simp [linPart, argMap]
    rw [hsum, hA, hB, hD]
    ring
  rw [mul_zero, zero_add] at key
  linarith

theorem majorant_lt_of_boxPasses (h : C.boxPasses b = true) (hb : b.Mem x) (hy : C.Fits x y) :
    majorant C.edgeBound x y - 2 * π * (C.extra / 2 ^ 20) < C.level / 2 ^ 30 := by
  simp only [boxPasses, evalPair_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hσ, hpass⟩ := h
  simp only [termLines, Option.map_bind, Function.comp_def, Option.map_map,
    Option.getD_eq_iff, Option.bind_eq_some_iff, Option.map_eq_some_iff, or_false,
    Bool.false_eq_true, and_false, Bool.and_eq_true, decide_eq_true_eq] at hpass
  obtain ⟨u, hu, v, hv, w, hw, z, hz, hlo, hhi⟩ := hpass
  simp only [boxForm] at hlo hhi
  have hl := lin_le_linForm hσ hb hy
  obtain ⟨hf, hs, ht, hn⟩ := hb
  have e : ∀ r : ℝ, r * 256 / 256 = r := fun r => by ring
  have g1 := le_argLine hu hf (c := y 0 - y 1)
    (abs_le_absHeight hσ hf (by simpa [argMap] using hy.1 0))
  have g2 := le_argLine hv hs (c := y 2)
    (abs_le_absHeight hσ hs (by simpa [argMap] using hy.1 1))
  have g3 := le_argLine hw ht (c := y 1 - y 2)
    (abs_le_absHeight hσ ht (by simpa [argMap] using hy.1 2))
  have g4 := le_numLine hz hn (c := y 0) (abs_le_absHeight hσ hn hy.2)
  simp only [e] at g1 g2 g3 g4
  set f := C.linForm b
  set F : ℤ → ArgForm := fun P =>
    { const := (u.1 + v.1 + w.1 + z.1) * 2 ^ 40 + P * (2 * f.const - 2048 * C.extra)
      first := u.2 * 2 ^ 40 + P * (2 * f.first)
      second := v.2 * 2 ^ 40 + P * (2 * f.second)
      third := w.2 * 2 ^ 40 + P * (2 * f.third)
      total := z.2 * 2 ^ 40 + P * (2 * f.total) }
  have hFl := ((F piDown).eval_le_upper ⟨hf, hs, ht, hn⟩).trans_lt (Int.cast_lt.2 hlo)
  have hFh := ((F piUp).eval_le_upper ⟨hf, hs, ht, hn⟩).trans_lt (Int.cast_lt.2 hhi)
  set G : ℝ := (u.1 + v.1 + w.1 + z.1 : ℤ) + u.2 * ((x 0 - x 1) * 256) + v.2 * (x 2 * 256) +
    w.2 * ((x 1 - x 2) * 256) + z.2 * (x 0 * 256) with hG
  have eF : ∀ P : ℤ, (F P).eval x = G * 2 ^ 40 + P * (2 * f.eval x - 2048 * C.extra) := fun P => by
    simp only [F, ArgForm.eval, hG]
    push_cast
    ring
  rw [eF] at hFl hFh
  obtain ⟨p1, p2⟩ := pi_bounds
  have hπ : G * 2 ^ 40 + π * 2 ^ 40 * (2 * f.eval x - 2048 * C.extra) <
      ((C.level * 2 ^ 40 : ℤ) : ℝ) := by
    rcases le_total 0 (2 * f.eval x - 2048 * (C.extra : ℝ)) with h | h
    · linarith [mul_le_mul_of_nonneg_right p2 h]
    · linarith [mul_le_mul_of_nonpos_right p1 h]
  have hpl := mul_le_mul_of_nonneg_left hl Real.pi_pos.le
  rw [show ((unit : ℕ) : ℝ) = 2 ^ 30 by norm_num [unit]] at g1 g2 g3 g4
  have e3 : ∀ j, lowEnd j = ((![-36, -36, -23] j : ℤ) : ℝ) / 256 := fun j => by
    fin_cases j <;> norm_num [lowEnd]
  rw [lt_div_iff₀ (by positivity), majorant, Fin.sum_univ_three, e3 0, e3 1, e3 2]
  simp [argMap, edgeBound] at g1 g2 g3 ⊢
  push_cast [hG] at hπ
  simp only [argMap] at hpl
  nlinarith

theorem mem_tighten (hb : b.Mem x) : (tighten b).Mem x := by
  obtain ⟨⟨f1, f2⟩, ⟨s1, s2⟩, ⟨t1, t2⟩, ⟨n1, n2⟩⟩ := hb
  simp only [ArgBox.Mem, Within, tighten, Int.cast_max, Int.cast_min, Int.cast_sub, Int.cast_add,
    max_le_iff, le_min_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem not_isVoid (hb : b.Mem x) : isVoid b = false := by
  obtain ⟨hf, hs, ht, hn⟩ := hb
  have h : ∀ {I : ℤ × ℤ} {a : ℝ}, Within I a → I.1 ≤ I.2 := fun h => by
    exact_mod_cast h.1.trans h.2
  simp [isVoid, h hf, h hs, h ht, h hn]

theorem mem_below_or_above (hb : b.Mem x) (p : ℕ × ℤ) :
    (below b p).Mem x ∨ (above b p).Mem x := by
  obtain ⟨hf, hs, ht, hn⟩ := hb
  obtain ⟨i, c⟩ := p
  match i with
  | 0 =>
    rcases le_total ((x 0 - x 1) * 256) (c : ℝ) with h | h
    · exact .inl ⟨⟨hf.1, h⟩, hs, ht, hn⟩
    · exact .inr ⟨⟨h, hf.2⟩, hs, ht, hn⟩
  | 1 =>
    rcases le_total (x 2 * 256) (c : ℝ) with h | h
    · exact .inl ⟨hf, ⟨hs.1, h⟩, ht, hn⟩
    · exact .inr ⟨hf, ⟨h, hs.2⟩, ht, hn⟩
  | 2 =>
    rcases le_total ((x 1 - x 2) * 256) (c : ℝ) with h | h
    · exact .inl ⟨hf, hs, ⟨ht.1, h⟩, hn⟩
    · exact .inr ⟨hf, hs, ⟨h, ht.2⟩, hn⟩
  | _ + 3 =>
    rcases le_total (x 0 * 256) (c : ℝ) with h | h
    · exact .inl ⟨hf, hs, ht, ⟨hn.1, h⟩⟩
    · exact .inr ⟨hf, hs, ht, ⟨h, hn.2⟩⟩

/-- A passed test bounds the majorant on the box. -/
theorem majorant_lt : ∀ {k : ℕ} {b : ArgBox}, C.check k b = true → b.Mem x → C.Fits x y →
    majorant C.edgeBound x y - 2 * π * (C.extra / 2 ^ 20) < C.level / 2 ^ 30
  | 0, _, h, _, _ => by simp [check] at h
  | k + 1, b, h, hb, hy => by
    simp only [check, ArgBox.eval_eq, Bool.or_eq_true, Bool.and_eq_true,
      not_isVoid (mem_tighten hb), Bool.false_eq_true, false_or] at h
    rcases h with h | ⟨h1, h2⟩
    · exact majorant_lt_of_boxPasses h (mem_tighten hb) hy
    · exact (mem_below_or_above (mem_tighten hb) _).elim (majorant_lt h1 · hy)
        (majorant_lt h2 · hy)

end BoundCase

end VolumeConjecture.Expansion.SevenTwo
