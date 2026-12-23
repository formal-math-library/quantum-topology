import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Other.Proofs.Lemmas.Analysis.SinTaylorBounds
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Lobachevsky
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Enclosures of Lobachevsky's function and of trigonometric functions on a grid

On the grid of step `1 / 256` integer tables enclose, in units of `2⁻³⁰`, the values of
`Λ (π x) / π`, of `π cot (π x)` and of `sin (2π x)` for `x ≤ 1/2`.  They are checked by rational
arithmetic: series for logarithms, sines and cosines, and for `x > 1/4` the duplication formula
`Λ θ = Λ (π/2 - θ) - Λ (π - 2θ) / 2`.

## Main results

* `VolumeConjecture.Expansion.GridTable.lobValue_mem`
* `VolumeConjecture.Expansion.GridTable.cotValue_mem`
* `VolumeConjecture.Expansion.GridTable.sinValue_mem`
-/

open Finset
open scoped Real

namespace VolumeConjecture.Expansion

/-- Continues with the value of `n`, computed first. -/
def forceNat {α : Type*} : ℕ → (ℕ → α) → α
  | 0, f => f 0
  | k + 1, f => f (k + 1)

theorem forceNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  rcases n with - | k <;> rfl

namespace GridTable

/-- A real number lies between rational bounds. -/
def Between (I : ℚ × ℚ) (x : ℝ) : Prop := (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)

/-! ### Logarithms -/

/-- Bounds of `log c` for `1 ≤ c` by the series in `(c - 1) / (c + 1)`. -/
def logSeries (c : ℚ) : ℚ × ℚ :=
  let x := (c - 1) / (c + 1)
  let s := ∑ i ∈ range 12, x ^ (2 * i + 1) / (2 * i + 1)
  (2 * s, 2 * (s + x ^ 25 / (1 - x ^ 2)))

/-- Bounds of `log c` for `0 < c`, doubling small numbers. -/
def logBounds : ℕ → ℚ → ℚ × ℚ
  | 0, c => if 1 ≤ c then logSeries c else (1 - 1 / c, c - 1)
  | k + 1, c =>
    if 1 ≤ c then logSeries c
    else ((logBounds k (2 * c)).1 - 6931471808 / 10000000000,
      (logBounds k (2 * c)).2 - 6931471803 / 10000000000)

theorem between_logSeries {c : ℚ} (hc : 1 ≤ c) : Between (logSeries c) (Real.log c) := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set x : ℝ := ((c : ℝ) - 1) / (c + 1) with hx
  have h0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have h1 : x < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have e : (1 + x) / (1 - x) = c := by
    rw [hx]; field_simp; ring
  have hlo := Real.sum_range_le_log_div h0 h1 12
  have hhi := Real.log_div_le_sum_range_add h0 h1 12
  rw [e] at hlo hhi
  simp only [Between, logSeries]
  push_cast
  rw [← hx]
  constructor <;> linarith

theorem between_logBounds : ∀ k {c : ℚ}, 0 < c → Between (logBounds k c) (Real.log c)
  | 0, c, hc => by
    rw [logBounds]
    split_ifs with h
    · exact between_logSeries h
    · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      simp only [Between]
      push_cast
      exact ⟨by simpa [one_div] using Real.one_sub_inv_le_log_of_pos hc',
        Real.log_le_sub_one_of_pos hc'⟩
  | k + 1, c, hc => by
    rw [logBounds]
    split_ifs with h
    · exact between_logSeries h
    · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      obtain ⟨h1, h2⟩ := between_logBounds k (mul_pos two_pos hc)
      push_cast [Real.log_mul two_ne_zero hc'.ne'] at h1 h2
      simp only [Between]
      push_cast
      constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-! ### Lobachevsky's function -/

/-- A lower bound of `π`. -/
def piLower : ℚ := 314159265358979323846 / 100000000000000000000

/-- An upper bound of `π`. -/
def piUpper : ℚ := 314159265358979323847 / 100000000000000000000

theorem between_pi : Between (piLower, piUpper) π := by
  simp only [Between, piLower, piUpper]
  push_cast
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

/-- Bounds of `Λ (π i / 256) / π` from the expansion at the origin. -/
def lobDirect (i : ℕ) : ℚ × ℚ :=
  let a := piLower * i / 256
  let b := piUpper * i / 256
  let l := (logBounds 8 (2 * a)).1
  let h := (logBounds 8 (2 * b)).2
  let lo := min (a * (1 - h)) (b * (1 - h)) + a ^ 3 / 18 + a ^ 5 / 900 - b ^ 7 / 4200
  let hi := max (a * (1 - l)) (b * (1 - l)) + b ^ 3 / 18 + b ^ 5 / 900 + b ^ 7 / 1260
  (min (lo / piLower) (lo / piUpper), max (hi / piLower) (hi / piUpper))

/-- Bounds of `Λ (π i / 256) / π`, through the duplication formula above `1/4`.  The indices are
computed first, so that the kernel computes each value once. -/
def lobBounds : ℕ → ℕ → Option (ℚ × ℚ)
  | 0, _ => none
  | k + 1, i =>
    if i = 0 then some (0, 0)
    else if i ≤ 64 then forceNat i fun i => some (lobDirect i)
    else if i ≤ 128 then
      forceNat (128 - i) fun a => forceNat (256 - 2 * i) fun b =>
      (lobBounds k a).bind fun P => (lobBounds k b).map fun Q =>
        (P.1 - Q.2 / 2, P.2 - Q.1 / 2)
    else none

theorem le_mul_of_mem {a b t c : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) :
    min (a * c) (b * c) ≤ t * c ∧ t * c ≤ max (a * c) (b * c) := by
  rcases le_total 0 c with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 h),
      (mul_le_mul_of_nonneg_right h2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 h),
      (mul_le_mul_of_nonpos_right h1 h).trans (le_max_left _ _)⟩

/-- A quotient by `π` lies between the quotients by its bounds. -/
theorem between_div_pi {I : ℚ × ℚ} {x : ℝ} (h : Between I x) :
    Between (min (I.1 / piLower) (I.1 / piUpper), max (I.2 / piLower) (I.2 / piUpper)) (x / π) := by
  obtain ⟨hl, hu⟩ := between_pi
  simp only at hl hu
  have hl0 : (0 : ℝ) < (piLower : ℝ) := by
    have : (0 : ℚ) < piLower := by norm_num [piLower]
    exact_mod_cast this
  have hi1 := inv_anti₀ hl0 hl
  have hi2 := inv_anti₀ Real.pi_pos hu
  simp only [Between, Rat.cast_min, Rat.cast_max, Rat.cast_mul, Rat.cast_inv, div_eq_mul_inv]
  constructor
  · calc min ((I.1 : ℝ) * (piLower : ℝ)⁻¹) (I.1 * (piUpper : ℝ)⁻¹)
        = min ((piUpper : ℝ)⁻¹ * I.1) ((piLower : ℝ)⁻¹ * I.1) := by
          rw [min_comm, mul_comm, mul_comm (I.1 : ℝ)]
      _ ≤ π⁻¹ * I.1 := (le_mul_of_mem hi2 hi1).1
      _ = I.1 * π⁻¹ := mul_comm _ _
      _ ≤ x * π⁻¹ := mul_le_mul_of_nonneg_right h.1 (inv_nonneg.2 Real.pi_pos.le)
  · calc x * π⁻¹ ≤ I.2 * π⁻¹ := mul_le_mul_of_nonneg_right h.2 (inv_nonneg.2 Real.pi_pos.le)
      _ = π⁻¹ * I.2 := mul_comm _ _
      _ ≤ max ((piUpper : ℝ)⁻¹ * I.2) ((piLower : ℝ)⁻¹ * I.2) := (le_mul_of_mem hi2 hi1).2
      _ = max ((I.2 : ℝ) * (piLower : ℝ)⁻¹) (I.2 * (piUpper : ℝ)⁻¹) := by
          rw [max_comm, mul_comm, mul_comm (piUpper : ℝ)⁻¹]

theorem between_lobDirect {i : ℕ} (hi : 0 < i) (hi' : i ≤ 64) :
    Between (lobDirect i) (Canon.lobachevsky (π * i / 256) / π) := by
  refine between_div_pi (I := (_, _)) ?_
  set θ : ℝ := π * i / 256 with hθ
  obtain ⟨hl, hu⟩ := between_pi
  simp only at hl hu
  set a : ℚ := piLower * i / 256 with ha
  set b : ℚ := piUpper * i / 256 with hb
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.2 hi
  have haθ : (a : ℝ) ≤ θ := by
    rw [ha, hθ]; push_cast
    gcongr
  have hbθ : θ ≤ (b : ℝ) := by
    rw [hb, hθ]; push_cast
    gcongr
  have ha0 : 0 < a := by
    have : (0 : ℚ) < piLower := by norm_num [piLower]
    positivity
  have hb0 : 0 < b := by
    have : (0 : ℚ) < piUpper := by norm_num [piUpper]
    positivity
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hθ1 : θ ≤ 1 := by
    have : (i : ℝ) ≤ 64 := by exact_mod_cast hi'
    rw [hθ]; nlinarith [Real.pi_lt_d2]
  obtain ⟨hlo, hhi⟩ := Hyperbolic.lobachevsky_bounds (ha0'.trans_le haθ) hθ1
  have hL : Canon.lobachevsky θ = Hyperbolic.lobachevsky θ := rfl
  rw [← hL] at hlo hhi
  have l1 := (between_logBounds 8 (mul_pos two_pos ha0)).1
  have l2 := (between_logBounds 8 (mul_pos two_pos hb0)).2
  push_cast at l1 l2
  have m1 : Real.log (2 * (a : ℝ)) ≤ Real.log (2 * θ) := Real.log_le_log (by linarith) (by linarith)
  have m2 : Real.log (2 * θ) ≤ Real.log (2 * (b : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hθ0 : 0 ≤ θ := (ha0'.trans_le haθ).le
  have p3 := pow_le_pow_left₀ ha0'.le haθ 3
  have p5 := pow_le_pow_left₀ ha0'.le haθ 5
  have q3 := pow_le_pow_left₀ hθ0 hbθ 3
  have q5 := pow_le_pow_left₀ hθ0 hbθ 5
  have q7 := pow_le_pow_left₀ hθ0 hbθ 7
  simp only [Between]
  push_cast
  constructor
  · have := (le_mul_of_mem (c := 1 - ((logBounds 8 (2 * b)).2 : ℝ)) haθ hbθ).1
    nlinarith [mul_le_mul_of_nonneg_left (m2.trans l2) hθ0]
  · have := (le_mul_of_mem (c := 1 - ((logBounds 8 (2 * a)).1 : ℝ)) haθ hbθ).2
    nlinarith [mul_le_mul_of_nonneg_left (l1.trans m1) hθ0]

theorem between_lobBounds : ∀ k {i : ℕ} {I : ℚ × ℚ}, lobBounds k i = some I →
    Between I (Canon.lobachevsky (π * i / 256) / π)
  | 0, i, I, h => by simp [lobBounds] at h
  | k + 1, i, I, h => by
    rw [lobBounds] at h
    simp only [forceNat_eq] at h
    split_ifs at h with h0 h64 h128
    · obtain rfl := Option.some_inj.1 h
      simp [h0, Between, Canon.lobachevsky]
    · obtain rfl := Option.some_inj.1 h
      exact between_lobDirect (Nat.pos_of_ne_zero h0) h64
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P, hP, Q, hQ, rfl⟩ := h
      obtain ⟨p1, p2⟩ := between_lobBounds k hP
      obtain ⟨q1, q2⟩ := between_lobBounds k hQ
      rw [Nat.cast_sub h128] at p1 p2
      rw [Nat.cast_sub (by omega), Nat.cast_mul] at q1 q2
      push_cast at q1 q2 p1 p2
      set θ : ℝ := π * i / 256 with hθ
      have e : Canon.lobachevsky θ = Canon.lobachevsky (π / 2 - θ) -
          Canon.lobachevsky (π - 2 * θ) / 2 := by
        have h := Canon.lobachevsky_two_mul (π / 2 - θ)
        rw [show π / 2 - θ + π / 2 = π - θ by ring, Canon.lobachevsky_pi_sub,
          show 2 * (π / 2 - θ) = π - 2 * θ by ring] at h
        linarith
      have e1 : π * (128 - i) / 256 = π / 2 - θ := by rw [hθ]; ring
      have e2 : π * (256 - 2 * i) / 256 = π - 2 * θ := by rw [hθ]; ring
      rw [e1] at p1 p2
      rw [e2] at q1 q2
      simp only [Between, e, sub_div]
      push_cast
      rw [div_right_comm _ (2 : ℝ)]
      constructor <;> linarith

/-! ### Sine and cosine -/

/-- Bounds of sine and cosine of `π i / 1024` by Taylor polynomials. -/
def quarterSinCos (i : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let a := piLower * i / 1024
  let b := piUpper * i / 1024
  ((a - b ^ 3 / 6 + a ^ 5 / 120 - b ^ 7 / 5040, b - a ^ 3 / 6 + b ^ 5 / 120),
    (1 - b ^ 2 / 2 + a ^ 4 / 24 - b ^ 6 / 720,
      1 - a ^ 2 / 2 + b ^ 4 / 24 - a ^ 6 / 720 + b ^ 8 / 40320))

/-- Bounds of sine and cosine of the double angle. -/
def double (P : (ℚ × ℚ) × (ℚ × ℚ)) : (ℚ × ℚ) × (ℚ × ℚ) :=
  ((2 * P.1.1 * P.2.1, 2 * P.1.2 * P.2.2), (1 - 2 * P.1.2 ^ 2, 1 - 2 * P.1.1 ^ 2))

/-- Bounds of sine and cosine of `π i / 256`. -/
def sinCos (i : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) := double (double (quarterSinCos i))

/-- Bounds of `π cot (π i / 256)`. -/
def cotBounds (i : ℕ) : ℚ × ℚ :=
  if i = 128 then (0, 0)
  else
    let P := sinCos i
    (piLower * max P.2.1 0 / P.1.2, piUpper * P.2.2 / P.1.1)

/-- Bounds of `sin (π i / 128)`. -/
def sinBounds (i : ℕ) : ℚ × ℚ :=
  if i = 0 ∨ i = 128 then (0, 0)
  else
    let P := sinCos i
    (2 * P.1.1 * max P.2.1 0, 2 * P.1.2 * P.2.2)

theorem between_double {P : (ℚ × ℚ) × (ℚ × ℚ)} {θ : ℝ} (hs : Between P.1 (Real.sin θ))
    (hc : Between P.2 (Real.cos θ)) (h0 : 0 ≤ P.1.1) (h1 : 0 ≤ P.2.1) :
    Between (double P).1 (Real.sin (2 * θ)) ∧ Between (double P).2 (Real.cos (2 * θ)) := by
  have a0 : (0 : ℝ) ≤ P.1.1 := by exact_mod_cast h0
  have b0 : (0 : ℝ) ≤ P.2.1 := by exact_mod_cast h1
  have s0 := a0.trans hs.1
  have c0 := b0.trans hc.1
  simp only [double, Between, Real.sin_two_mul, Real.cos_two_mul']
  push_cast
  have hsq := Real.sin_sq_add_cos_sq θ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · nlinarith [mul_le_mul hs.1 hc.1 b0 s0]
  · nlinarith [mul_le_mul hs.2 hc.2 c0 (s0.trans hs.2)]
  · nlinarith [pow_le_pow_left₀ s0 hs.2 2]
  · nlinarith [pow_le_pow_left₀ a0 hs.1 2]

theorem between_sinCos {i : ℕ} (h0 : 0 ≤ (quarterSinCos i).1.1)
    (h1 : 0 ≤ (double (quarterSinCos i)).1.1) (h2 : 0 ≤ (quarterSinCos i).2.1)
    (h3 : 0 ≤ (double (quarterSinCos i)).2.1) :
    Between (sinCos i).1 (Real.sin (π * i / 256)) ∧
      Between (sinCos i).2 (Real.cos (π * i / 256)) := by
  obtain ⟨hl, hu⟩ := between_pi
  simp only at hl hu
  set x : ℝ := π * i / 1024 with hx
  set a : ℚ := piLower * i / 1024 with ha
  set b : ℚ := piUpper * i / 1024 with hb
  have hax : (a : ℝ) ≤ x := by rw [ha, hx]; push_cast; gcongr
  have hxb : x ≤ (b : ℝ) := by rw [hb, hx]; push_cast; gcongr
  have ha0 : (0 : ℝ) ≤ a := by
    rw [ha]; push_cast
    have : (0 : ℚ) ≤ piLower := by norm_num [piLower]
    have : (0 : ℝ) ≤ (piLower : ℝ) := by exact_mod_cast this
    positivity
  have hx0 := ha0.trans hax
  have p := fun k => pow_le_pow_left₀ ha0 hax k
  have q := fun k => pow_le_pow_left₀ hx0 hxb k
  have hs : Between (quarterSinCos i).1 (Real.sin x) := by
    simp only [Between, quarterSinCos, ← ha, ← hb]
    push_cast
    exact ⟨le_trans (by linarith [q 3, p 5, q 7]) (Canon.taylor_seven_le_sin hx0),
      (Canon.sin_le_taylor_five hx0).trans (by linarith [p 3, q 5])⟩
  have hc : Between (quarterSinCos i).2 (Real.cos x) := by
    simp only [Between, quarterSinCos, ← ha, ← hb]
    push_cast
    exact ⟨le_trans (by linarith [q 2, p 4, q 6]) (Canon.taylor_six_le_cos hx0),
      (Canon.cos_le_taylor_eight hx0).trans (by linarith [p 2, q 4, p 6, q 8])⟩
  obtain ⟨hs', hc'⟩ := between_double hs hc h0 h2
  have h := between_double hs' hc' h1 h3
  rwa [show 2 * (2 * x) = π * i / 256 by rw [hx]; ring] at h

/-- An entry of a table in rows of sixteen. -/
def entry (T : List (List (ℤ × ℤ))) (i : ℕ) : ℤ × ℤ :=
  (T.getD (i / 16) []).getD (i % 16) (0, 0)

/-- The unit of the tables. -/
def unit : ℕ := 2 ^ 30

/-- Bounds of `Λ (π i / 256) / π`, `i ≤ 128`. In units of `2⁻³⁰`, in rows of sixteen. -/
def lobTable : List (List (ℤ × ℤ)) := [
  [(0, 0), (19743883, 19743884), (33673438, 33673439), (45408752, 45408753),
    (55719481, 55719482), (64971271, 64971272), (73379570, 73379571), (81086808, 81086809),
    (88194281, 88194282), (94777776, 94777778), (100896171, 100896173), (106596542, 106596543),
    (111917403, 111917405), (116890864, 116890866), (121544109, 121544112),
    (125900460, 125900463)],
  [(129980147, 129980152), (133800897, 133800905), (137378371, 137378381),
    (140726509, 140726524), (143857808, 143857828), (146783531, 146783558),
    (149513890, 149513928), (152058188, 152058239), (154424934, 154425003),
    (156621949, 156622040), (158656442, 158656561), (160535085, 160535241),
    (162264073, 162264274), (163849172, 163849428), (165295766, 165296090),
    (166608894, 166609302)],
  [(167793284, 167793793), (168853383, 168854014), (169793381, 169794159),
    (170617235, 170618187), (171328688, 171329847), (171931287, 171932691),
    (172428400, 172430092), (172823230, 172825259), (173118825, 173121248),
    (173318095, 173320975), (173423817, 173427225), (173438645, 173442664),
    (173365124, 173369844), (173205690, 173211214), (172962683, 172969125),
    (172638349, 172645838)],
  [(172234851, 172243529), (171754269, 171764295), (171198609, 171210157),
    (170569803, 170583069), (169869721, 169884917), (169100165, 169117529),
    (168262881, 168282672), (167359557, 167382060), (166391828, 166417357),
    (165361281, 165390176), (164269452, 164302088), (163117835, 163154619),
    (161907878, 161949255), (160640992, 160687444), (159318545, 159370598),
    (157941873, 158000094)],
  [(156512273, 156577279), (155035024, 155093246), (153507375, 153559428),
    (151930557, 151977010), (150305774, 150347153), (148634201, 148670990),
    (146916984, 146949637), (145155243, 145184190), (143350074, 143375731),
    (141502539, 141525336), (139613674, 139634080), (137684482, 137703045),
    (135715933, 135733332), (133708953, 133726077), (131664429, 131682459),
    (129583194, 129603725)],
  [(127466023, 127491207), (125317714, 125335936), (123135278, 123148714),
    (120919627, 120930347), (118671006, 118683233), (116392785, 116401563),
    (114082201, 114091722), (111743739, 111753336), (109373222, 109388236),
    (106982000, 106993044), (104561734, 104572126), (102114247, 102125854), (99640822, 99654810),
    (97142417, 97159695), (94619805, 94641271), (92073670, 92100326)],
  [(89504645, 89537656), (86923595, 86950029), (84321139, 84342151), (81698128, 81714702),
    (79055395, 79068359), (76393750, 76403800), (73713983, 73721701), (71016870, 71022735),
    (68303170, 68307577), (65573625, 65576897), (62828968, 62831366), (60069919, 60071650),
    (57297184, 57298415), (54511464, 54512323), (51713448, 51714037), (48903818, 48904214)],
  [(46083251, 46083510), (43252415, 43252580), (40411973, 40412075), (37562584, 37562645),
    (34704902, 34704938), (31839578, 31839598), (28967258, 28967268), (26088586, 26088592),
    (23204205, 23204208), (20314753, 20314754), (17420867, 17420869), (14523185, 14523186),
    (11622340, 11622341), (8718967, 8718968), (5813697, 5813698), (2907164, 2907165)],
  [(0, 0)]]

/-- Bounds of `π cot (π i / 256)`, `0 < i ≤ 128`. In units of `2⁻³⁰`, in rows of sixteen. -/
def cotTable : List (List (ℤ × ℤ)) := [
  [(0, 0), (274864108098, 274864108099), (137411354949, 137411354950),
    (91584569119, 91584569120), (68664273039, 68664273040), (54906570530, 54906570531),
    (45730162308, 45730162309), (39171633919, 39171633920), (34249277715, 34249277716),
    (30417700185, 30417700186), (27349664887, 27349664888), (24836930139, 24836930140),
    (22740667872, 22740667873), (20964766082, 20964766083), (19440573092, 19440573093),
    (18117744112, 18117744113)],
  [(16958520330, 16958520331), (15934027155, 15934027156), (15021806379, 15021806380),
    (14204127650, 14204127652), (13466806509, 13466806510), (12798360127, 12798360128),
    (12189393298, 12189393299), (11632144606, 11632144607), (11120146051, 11120146053),
    (10647964365, 10647964366), (10211002021, 10211002023), (9805342469, 9805342471),
    (9427628528, 9427628530), (9074965942, 9074965944), (8744846228, 8744846230),
    (8435084447, 8435084449)],
  [(8143768654, 8143768657), (7869218532, 7869218535), (7609951326, 7609951329),
    (7364653621, 7364653625), (7132157819, 7132157823), (6911422433, 6911422438),
    (6701515493, 6701515498), (6501600501, 6501600507), (6310924499, 6310924506),
    (6128807876, 6128807883), (5954635636, 5954635645), (5787849885, 5787849895),
    (5627943337, 5627943348), (5474453691, 5474453703), (5326958738, 5326958752),
    (5185072098, 5185072113)],
  [(5048439481, 5048439498), (4916735414, 4916735432), (4789660356, 4789660376),
    (4666938154, 4666938176), (4548313793, 4548313818), (4433551399, 4433551427),
    (4322432465, 4322432496), (4214754271, 4214754305), (4110328470, 4110328507),
    (4008979827, 4008979868), (3910545087, 3910545132), (3814871958, 3814872007),
    (3721818191, 3721818246), (3631250761, 3631250821), (3543045115, 3543045180),
    (3457084501, 3457084572)],
  [(3373259355, 3373259433), (3291466746, 3291466832), (3211609872, 3211609965),
    (3133597595, 3133597697), (3057344031, 3057344142), (2982768159, 2982768279),
    (2909793474, 2909793605), (2838347666, 2838347808), (2768362328, 2768362482),
    (2699772681, 2699772848), (2632517331, 2632517512), (2566538038, 2566538234),
    (2501779506, 2501779717), (2438189188, 2438189416), (2375717109, 2375717355),
    (2314315697, 2314315962)],
  [(2253939632, 2253939918), (2194545703, 2194546011), (2136092676, 2136093007),
    (2078541171, 2078541527), (2021853548, 2021853931), (1965993802, 1965994213),
    (1910927465, 1910927906), (1856621511, 1856621984), (1803044273, 1803044779),
    (1750165360, 1750165902), (1697955584, 1697956164), (1646386891, 1646387512),
    (1595432292, 1595432955), (1545065803, 1545066511), (1495262385, 1495263141),
    (1445997895, 1445998702)],
  [(1397249028, 1397249888), (1348993273, 1348994189), (1301208866, 1301209842),
    (1253874747, 1253875786), (1206970521, 1206971627), (1160476418, 1160477593),
    (1114373257, 1114374506), (1068642411, 1068643738), (1023265778, 1023267186),
    (978225743, 978227237), (933505157, 933506742), (889087302, 889088982),
    (844955867, 844957647), (801094924, 801096808), (757488898, 757490893),
    (714122551, 714124661)],
  [(670980953, 670983185), (628049466, 628051825), (585313717, 585316209),
    (542759583, 542762215), (500373170, 500375948), (458140793, 458143724),
    (416048959, 416052050), (374084349, 374087608), (332233802, 332237236),
    (290484295, 290487913), (248822931, 248826740), (207236918, 207240926),
    (165713556, 165717772), (124240223, 124244656), (82804355, 82809014), (41393434, 41398329)],
  [(0, 0)]]

/-- Bounds of `sin (π i / 128)`, `i ≤ 128`. In units of `2⁻³⁰`, in rows of sixteen. -/
def sinTable : List (List (ℤ × ℤ)) := [
  [(0, 0), (26350943, 26350944), (52686014, 52686015), (78989348, 78989349),
    (105245103, 105245104), (131437461, 131437462), (157550647, 157550648),
    (183568930, 183568931), (209476638, 209476639), (235258165, 235258166),
    (260897981, 260897982), (286380642, 286380643), (311690798, 311690799),
    (336813204, 336813205), (361732725, 361732726), (386434352, 386434353)],
  [(410903206, 410903207), (435124547, 435124548), (459083785, 459083786),
    (482766489, 482766490), (506158392, 506158393), (529245403, 529245404),
    (552013618, 552013619), (574449320, 574449321), (596538995, 596538996),
    (618269337, 618269338), (639627257, 639627258), (660599890, 660599891),
    (681174602, 681174603), (701338999, 701339000), (721080937, 721080938),
    (740388522, 740388523)],
  [(759250124, 759250126), (777654383, 777654385), (795590212, 795590214),
    (813046807, 813046809), (830013654, 830013655), (846480531, 846480532),
    (862437519, 862437521), (877875008, 877875010), (892783697, 892783699),
    (907154607, 907154609), (920979081, 920979084), (934248792, 934248794),
    (946955746, 946955749), (959092289, 959092292), (970651111, 970651115),
    (981625249, 981625253)],
  [(992008093, 992008097), (1001793388, 1001793392), (1010975240, 1010975245),
    (1019548118, 1019548124), (1027506859, 1027506865), (1034846668, 1034846675),
    (1041563124, 1041563132), (1047652181, 1047652190), (1053110172, 1053110182),
    (1057933808, 1057933819), (1062120184, 1062120197), (1065666779, 1065666794),
    (1068571456, 1068571472), (1070832465, 1070832484), (1072448445, 1072448466),
    (1073418422, 1073418445)],
  [(1073741811, 1073741837), (1073418419, 1073418447), (1072448438, 1072448470),
    (1070832455, 1070832491), (1068571443, 1068571482), (1065666762, 1065666806),
    (1062120163, 1062120212), (1057933783, 1057933836), (1053110142, 1053110201),
    (1047652147, 1047652212), (1041563084, 1041563156), (1034846623, 1034846702),
    (1027506808, 1027506895), (1019548061, 1019548157), (1010975176, 1010975281),
    (1001793316, 1001793431)],
  [(992008012, 992008139), (981625160, 981625298), (970651012, 970651163),
    (959092179, 959092344), (946955624, 946955804), (934248658, 934248853),
    (920978933, 920979146), (907154444, 907154676), (892783518, 892783770),
    (877874811, 877875084), (862437304, 862437599), (846480295, 846480614),
    (830013396, 830013742), (813046526, 813046900), (795589906, 795590309),
    (777654050, 777654484)],
  [(759249761, 759250229), (740388127, 740388631), (721080508, 721081050),
    (701338535, 701339117), (681174099, 681174723), (660599346, 660600015),
    (639626670, 639627387), (618268703, 618269471), (596538311, 596539132),
    (574448582, 574449460), (552012824, 552013762), (529244550, 529245550),
    (506157475, 506158541), (482765505, 482766641), (459082730, 459083939),
    (435123417, 435124703)],
  [(410901996, 410903363), (386433058, 386434510), (361731342, 361732883),
    (336811727, 336813361), (311689224, 311690955), (286378964, 286380797),
    (260896194, 260898133), (235256264, 235258314), (209474617, 209476783),
    (183566783, 183569070), (157548369, 157550781), (131435046, 131437588),
    (105242543, 105245221), (78986639, 78989457), (52683147, 52686112), (26347913, 26351029)],
  [(0, 0)]]

/-- Integer bounds contain rational ones. -/
def encloses (J : ℤ × ℤ) (I : ℚ × ℚ) : Bool :=
  decide ((J.1 : ℚ) ≤ I.1 * unit) && decide (I.2 * unit ≤ (J.2 : ℚ))

/-- The tests of the entry `i` of each table. -/
def checkEntry (i : ℕ) : Bool :=
  forceNat i fun i =>
  ((lobBounds 9 i).map (encloses (entry lobTable i))).getD false &&
    (i == 0 || encloses (entry cotTable i) (cotBounds i)) &&
    encloses (entry sinTable i) (sinBounds i) &&
    (decide (0 ≤ (quarterSinCos i).1.1) && decide (0 ≤ (double (quarterSinCos i)).1.1) &&
      decide (0 ≤ (quarterSinCos i).2.1) && decide (0 ≤ (double (quarterSinCos i)).2.1) &&
      (i == 0 || decide (0 < (sinCos i).1.1)))

set_option maxRecDepth 10000 in
theorem checkEntry_eq_true : ∀ i < 129, checkEntry i = true := by decide +kernel

/-- A real number lies between integer bounds in the unit of the tables. -/
def Encloses (J : ℤ × ℤ) (x : ℝ) : Prop := (J.1 : ℝ) ≤ x * unit ∧ x * unit ≤ (J.2 : ℝ)

theorem encloses_of_between {J : ℤ × ℤ} {I : ℚ × ℚ} {x : ℝ} (h : encloses J I = true)
    (hx : Between I x) : Encloses J x := by
  simp only [encloses, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (J.1 : ℝ) ≤ I.1 * (unit : ℕ) := by exact_mod_cast h1
  have h2' : (I.2 : ℝ) * (unit : ℕ) ≤ J.2 := by exact_mod_cast h2
  exact ⟨h1'.trans (mul_le_mul_of_nonneg_right hx.1 (Nat.cast_nonneg _)),
    (mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg _)).trans h2'⟩

/-- Bounds of `Λ (π i / 256) / π` for `i ≤ 256`. -/
def lobValue (i : ℕ) : ℤ × ℤ :=
  if i ≤ 128 then entry lobTable i
  else (-(entry lobTable (256 - i)).2, -(entry lobTable (256 - i)).1)

theorem lobValue_mem {i : ℕ} (hi : i ≤ 256) :
    Encloses (lobValue i) (Canon.lobachevsky (π * i / 256) / π) := by
  have key : ∀ j, j ≤ 128 →
      Encloses (entry lobTable j) (Canon.lobachevsky (π * j / 256) / π) := fun j hj => by
    have h := checkEntry_eq_true j (by omega)
    simp only [checkEntry, forceNat_eq, Bool.and_eq_true] at h
    rcases hb : lobBounds 9 j with - | I
    · simp [hb] at h
    · exact encloses_of_between (by simpa [hb] using h.1.1.1) (between_lobBounds _ hb)
  rw [lobValue]
  split_ifs with h
  · exact key i h
  · obtain ⟨h1, h2⟩ := key (256 - i) (by omega)
    rw [Nat.cast_sub hi, show π * (((256 : ℕ) : ℝ) - i) / 256 = π - π * i / 256 by push_cast; ring,
      Canon.lobachevsky_pi_sub, neg_div, neg_mul] at h1 h2
    simp only [Encloses]
    push_cast
    constructor <;> linarith

/-- Bounds of `π cot (π i / 256)`, `0 < i ≤ 128`. -/
def cotValue (i : ℕ) : ℤ × ℤ := entry cotTable i

theorem cotValue_mem {i : ℕ} (hi : 0 < i) (hi' : i ≤ 128) :
    Encloses (cotValue i) (π * Real.cos (π * i / 256) / Real.sin (π * i / 256)) := by
  have h := checkEntry_eq_true i (by omega)
  simp only [checkEntry, forceNat_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq,
    hi.ne', false_or] at h
  obtain ⟨⟨⟨-, hcot⟩, -⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hpos⟩ := h
  refine encloses_of_between hcot ?_
  obtain ⟨hs, hc⟩ := between_sinCos h0 h1 h2 h3
  obtain ⟨hl, hu⟩ := between_pi
  simp only at hl hu
  rw [cotBounds]
  split_ifs with e
  · subst e
    simp [Between, show π * 128 / 256 = π / 2 by ring]
  have hcos : 0 ≤ Real.cos (π * i / 256) := by
    refine Real.cos_nonneg_of_mem_Icc
      ⟨le_trans (by linarith [Real.pi_pos]) (by positivity : (0 : ℝ) ≤ π * i / 256), ?_⟩
    have : (i : ℝ) ≤ 128 := by exact_mod_cast hi'
    nlinarith [Real.pi_pos]
  have hpos' : (0 : ℝ) < (sinCos i).1.1 := by exact_mod_cast hpos
  have hsin := hpos'.trans_le hs.1
  have hl0 : (0 : ℝ) ≤ (piLower : ℝ) := by
    have : (0 : ℚ) ≤ piLower := by norm_num [piLower]
    exact_mod_cast this
  simp only [Between]
  push_cast
  constructor
  · refine div_le_div₀ (mul_nonneg Real.pi_pos.le hcos) ?_ hsin hs.2
    exact mul_le_mul hl (max_le hc.1 hcos) (le_max_right _ _) Real.pi_pos.le
  · have hh := mul_le_mul hu hc.2 hcos (hl0.trans (hl.trans hu))
    exact div_le_div₀ (le_trans (mul_nonneg Real.pi_pos.le hcos) hh) hh hpos' hs.1

/-- Bounds of `sin (π i / 128)`, `i ≤ 128`. -/
def sinValue (i : ℕ) : ℤ × ℤ := entry sinTable i

theorem sinValue_mem {i : ℕ} (hi : i ≤ 128) :
    Encloses (sinValue i) (Real.sin (π * i / 128)) := by
  have h := checkEntry_eq_true i (by omega)
  simp only [checkEntry, forceNat_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨-, hsin⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hpos⟩ := h
  refine encloses_of_between hsin ?_
  rw [sinBounds]
  split_ifs with e
  · rcases e with rfl | rfl <;> simp [Between, show π * 128 / 128 = π by ring]
  obtain ⟨hs, hc⟩ := between_sinCos h0 h1 h2 h3
  have hpos' : (0 : ℝ) < (sinCos i).1.1 := by exact_mod_cast hpos.resolve_left fun h => e (.inl h)
  have hsin := hpos'.trans_le hs.1
  have hcos : 0 ≤ Real.cos (π * i / 256) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨le_trans (by linarith [Real.pi_pos])
      (by positivity : (0 : ℝ) ≤ π * i / 256), ?_⟩
    have : (i : ℝ) ≤ 128 := by exact_mod_cast hi
    nlinarith [Real.pi_pos]
  rw [show π * i / 128 = 2 * (π * i / 256) by ring, Real.sin_two_mul]
  simp only [Between]
  push_cast
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hs.1 two_pos.le) (max_le hc.1 hcos)
      (le_max_right _ _) (mul_nonneg two_pos.le hsin.le)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hs.2 two_pos.le) hc.2 hcos
      (mul_nonneg two_pos.le (hsin.le.trans hs.2))

end GridTable

end VolumeConjecture.Expansion
