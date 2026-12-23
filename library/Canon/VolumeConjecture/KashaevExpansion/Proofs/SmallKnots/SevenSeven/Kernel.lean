/-
The finite identities behind the reduced sum of the knot 7₇.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.TwistShape
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DescSymbol

/-!
# The finite identities behind the reduced sum of `7₇`

At `q = exp (2π i / N)` the sum of the data and the sum of the word meet in one double sum for
each pair of residues `a`, `y`: the first by summing the indices `b` and `d` at `e = N - 1 - y`,
the second by the q-Vandermonde sum and an inversion of the q-binomial theorem.

## Main definitions

* `VolumeConjecture.Expansion.SevenSeven.mixedSum`: the sum with symbols of two indices.
* `VolumeConjecture.Expansion.SevenSeven.sliceSum`: the double sum at `a`, `y`.

## Main results

* `VolumeConjecture.Expansion.SevenSeven.sum_data_slice`: the slice of the data.
* `VolumeConjecture.Expansion.SevenSeven.sum_word_slice`: the slice of the word.
-/

noncomputable section

open Finset
open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SevenSeven

variable {N : ℕ} [NeZero N]

/-- The sum `∑ₘ q ^ (m² - u m) (q)ᵤ / ((q)ₘ² (q)_{u - m} (q)_{d - m})`. -/
def mixedSum (N u d : ℕ) : ℂ :=
  ∑ m ∈ range (d + 1), root N ^ (m * m) * ((root N ^ u)⁻¹) ^ m * descSymbol (root N) u m /
    (qPochhammer (root N) m ^ 2 * qPochhammer (root N) (d - m))

/-- The double sum at the residues `a` and `y`. -/
def sliceSum (N a y : ℕ) : ℂ :=
  qPochhammer (root N) y ^ 2 * ∑ m ∈ range (a + 1), ∑ t ∈ range (y + 1),
    root N ^ (m * m + t * t + m * t) * ((root N ^ y)⁻¹) ^ (m + t) * descSymbol (root N) y m /
      (qPochhammer (root N) m ^ 2 * qPochhammer (root N) (a - m) *
        (qPochhammer (root N) t ^ 2 * qPochhammer (root N) (y - t)))

/-- The sum over a reversed product of descending factors. -/
theorem sum_descending (X : ℂ) {B : ℕ} (hB : B < N) :
    ∑ k ∈ range (B + 1), (-1) ^ k * root N ^ k.choose 2 *
        (∏ r ∈ range k, (1 - X * ((root N)⁻¹) ^ r)) /
          (qPochhammer (root N) k * qPochhammer (root N) (B - k)) =
      X ^ B / qPochhammer (root N) B := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  induction B generalizing X with
  | zero => simp [qPochhammer]
  | succ B ih =>
    have hp : ∀ n, n ≤ B + 1 → qPochhammer (root N) n ≠ 0 := fun n hn =>
      Canon.Kashaev.qPochhammer_ne_zero hq (by omega)
    have hs : ∀ n, n ≤ B → 1 - root N ^ (n + 1) ≠ 0 := fun n hn => right_ne_zero_of_mul
      (Canon.Kashaev.qPochhammer_succ (root N) n ▸ hp (n + 1) (by omega))
    set f : ℕ → ℂ := fun k => (-1) ^ k * root N ^ k.choose 2 *
      (∏ r ∈ range k, (1 - X * ((root N)⁻¹) ^ r)) /
        (qPochhammer (root N) k * qPochhammer (root N) (B + 1 - k)) with hf
    have h1 : ∀ k ∈ range (B + 1), (1 - root N ^ (B + 1 - k)) * f k =
        (-1) ^ k * root N ^ k.choose 2 * (∏ r ∈ range k, (1 - X * ((root N)⁻¹) ^ r)) /
          (qPochhammer (root N) k * qPochhammer (root N) (B - k)) := by
      intro k hk
      rw [mem_range] at hk
      have := hp k (by omega)
      have := hp (B - k) (by omega)
      have := hs (B - k) (by omega)
      simp only [hf]
      rw [show B + 1 - k = B - k + 1 by omega, Canon.Kashaev.qPochhammer_succ]
      generalize 1 - root N ^ (B - k + 1) = v at this ⊢
      field_simp
    have h2 : ∀ k ∈ range (B + 1), root N ^ (B + 1 - (k + 1)) * (1 - root N ^ (k + 1)) *
        f (k + 1) = -(root N ^ B * (1 - X)) * ((-1) ^ k * root N ^ k.choose 2 *
          (∏ r ∈ range k, (1 - X * (root N)⁻¹ * ((root N)⁻¹) ^ r)) /
            (qPochhammer (root N) k * qPochhammer (root N) (B - k))) := by
      intro k hk
      rw [mem_range] at hk
      have := hp k (by omega)
      have := hp (B - k) (by omega)
      have := hs k (by omega)
      have hprod : ∏ r ∈ range (k + 1), (1 - X * ((root N)⁻¹) ^ r) =
          (∏ r ∈ range k, (1 - X * (root N)⁻¹ * ((root N)⁻¹) ^ r)) * (1 - X) := by
        rw [prod_range_succ', pow_zero, mul_one]
        exact congrArg (· * _) (prod_congr rfl fun r _ => by ring)
      simp only [hf]
      rw [hprod, choose_two_succ, pow_add (root N) (k.choose 2), Canon.Kashaev.qPochhammer_succ,
        show B + 1 - (k + 1) = B - k by omega, show root N ^ B = root N ^ (B - k) * root N ^ k by
          rw [← pow_add]; congr 1; omega]
      generalize 1 - root N ^ (k + 1) = v at this ⊢
      field_simp
      ring
    calc ∑ k ∈ range (B + 1 + 1), f k
        = (∑ k ∈ range (B + 1 + 1), ((1 - root N ^ (B + 1 - k)) * f k +
            root N ^ (B + 1 - k) * (1 - root N ^ k) * f k)) / (1 - root N ^ (B + 1)) := by
          rw [eq_div_iff (hs B le_rfl), sum_mul]
          refine sum_congr rfl fun k hk => ?_
          rw [mem_range] at hk
          rw [show root N ^ (B + 1) = root N ^ (B + 1 - k) * root N ^ k by
            rw [← pow_add]; congr 1; omega]
          ring
      _ = _ := by
          rw [sum_add_distrib, sum_range_succ (fun k => (1 - root N ^ (B + 1 - k)) * f k),
            sum_range_succ' (fun k => root N ^ (B + 1 - k) * (1 - root N ^ k) * f k),
            sum_congr rfl h1, sum_congr rfl h2, ← mul_sum, ih X (by omega), ih _ (by omega),
            Canon.Kashaev.qPochhammer_succ]
          have := hp B (by omega)
          simp only [pow_zero, sub_self, zero_mul, add_zero, mul_zero, Nat.sub_self]
          rw [mul_pow, inv_pow]
          generalize hv : 1 - root N ^ (B + 1) = v
          have := hv ▸ hs B le_rfl
          field_simp
          ring

/-- **The q-Vandermonde sum.** -/
theorem qPochhammer_add_eq_sum (Y : ℕ) {A : ℕ} (hA : A < N) :
    qPochhammer (root N) (Y + A) = qPochhammer (root N) Y * qPochhammer (root N) A ^ 2 *
      ∑ i ∈ range (A + 1), root N ^ (i * i) * descSymbol (root N) Y i /
        (qPochhammer (root N) i ^ 2 * qPochhammer (root N) (A - i)) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  rw [← Canon.Kashaev.gaussian_mul_qPochhammer (root N) (Y + A) A (by omega),
    Nat.add_sub_cancel, gaussian_add_eq_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show A - (A - i) = i by omega, gaussian_eq_div hq (show A - i ≤ A by omega) hA,
    show A - (A - i) = i by omega, ← gaussian_mul_qPochhammer_eq_descSymbol]
  have := Canon.Kashaev.qPochhammer_ne_zero hq (show i < N by omega)
  have := Canon.Kashaev.qPochhammer_ne_zero hq (show A - i < N by omega)
  field_simp

/-- The descending product continued by factors in `q⁻¹`. -/
theorem descSymbol_mul_prod (u i s : ℕ) :
    descSymbol (root N) u i *
        ∏ r ∈ range s, (1 - root N ^ i * (root N ^ u)⁻¹ * root N ^ r) =
      (-1) ^ s * root N ^ s.choose 2 * (root N ^ i * (root N ^ u)⁻¹) ^ s *
        descSymbol (root N) u (i + s) := by
  have hq0 : root N ≠ 0 := (isPrimitiveRoot_root (NeZero.ne N)).ne_zero (NeZero.ne N)
  induction s with
  | zero => simp
  | succ s ih =>
    have hz : (root N ^ i * (root N ^ u)⁻¹ * root N ^ s) *
        root N ^ ((u : ℤ) - (i + s : ℕ)) = 1 := by
      rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast, pow_add]
      field_simp
    rw [prod_range_succ, ← mul_assoc, ih, ← add_assoc, descSymbol_succ, choose_two_succ, pow_add,
      pow_succ, pow_succ]
    generalize root N ^ ((u : ℤ) - (i + s : ℕ)) = Z at hz ⊢
    linear_combination -((-1) ^ s * root N ^ s.choose 2 * (root N ^ i * (root N ^ u)⁻¹) ^ s *
      descSymbol (root N) u (i + s)) * hz

/-- The sum over a shift with a twist. -/
theorem sum_shift {A m : ℕ} (hA : A < N) (hm : m < N) :
    ∑ k ∈ range (N - A), ((root N ^ m)⁻¹) ^ k *
        (qPochhammer (root N) (A + k) / qPochhammer (root N) k) =
      qPochhammer (root N) (N - 1 - m) * descSymbol (root N) A m := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  set M := N - 1 - A with hM
  have hterm : ∀ k ∈ range (M + 1), ((root N ^ m)⁻¹) ^ k *
      (qPochhammer (root N) (A + k) / qPochhammer (root N) k) =
      N * ((-1) ^ A * root N ^ (A + 1).choose 2) *
        ((-1) ^ k * root N ^ k.choose 2 * (root N ^ (A + 1) * (root N ^ m)⁻¹) ^ k /
          (qPochhammer (root N) k * qPochhammer (root N) (M - k))) := by
    intro k hk
    rw [mem_range] at hk
    have href := qPochhammer_reflect (show A + k < N by omega)
    rw [show N - 1 - (A + k) = M - k by omega] at href
    have e : qPochhammer (root N) (A + k) =
        N * ((-1) ^ (A + k) * root N ^ (A + k + 1).choose 2) /
          qPochhammer (root N) (M - k) := by
      rw [eq_div_iff (hp _ (by omega)), ← href, mul_comm]
    rw [e, choose_two_runs, choose_two_succ k, mul_pow, ← pow_mul, pow_add (-1 : ℂ),
      pow_add (root N) (_ + (_ + _)), pow_add (root N) (_ : ℕ) (_ + _),
      pow_add (root N) (k.choose 2), show (A + 1) * k = A * k + k by ring,
      pow_add (root N) (A * k)]
    ring
  have href := qPochhammer_reflect hA
  rw [← hM] at href
  have hM0 := hp M (by omega)
  rw [show N - A = M + 1 by omega, sum_congr rfl hterm, ← mul_sum,
    sum_div_qPochhammer_eq_prod hq (by omega), ← href]
  rcases lt_or_ge A m with h | h
  · rw [descSymbol_eq_zero h, prod_eq_zero (i := m - A - 1) (mem_range.2 (by omega))]
    · simp
    · rw [mul_comm (root N ^ (A + 1)), mul_assoc, ← pow_add,
        show A + 1 + (m - A - 1) = m by omega, inv_mul_cancel₀ (pow_ne_zero _ hq0), sub_self]
  · have hprod : qPochhammer (root N) (A - m) *
        ∏ r ∈ range M, (1 - root N ^ (A + 1) * (root N ^ m)⁻¹ * root N ^ r) =
          qPochhammer (root N) (N - 1 - m) := by
      rw [show N - 1 - m = A - m + M by omega, show A + 1 = A - m + 1 + m by omega,
        pow_add _ (A - m + 1), mul_inv_cancel_right₀ (pow_ne_zero m hq0), qPochhammer_mul_prod]
    rw [descSymbol_eq_div hq h hA, ← hprod]
    have := hp (A - m) (by omega)
    field_simp

/-- The sum with a cube below. -/
theorem sum_cube_eq_mixedSum (u : ℕ) {d : ℕ} (hd : d < N) :
    ∑ a ∈ range (d + 1), root N ^ (a * a) * ((root N ^ u)⁻¹) ^ a *
        qPochhammer (root N) (a + u) /
          (qPochhammer (root N) a ^ 3 * qPochhammer (root N) (d - a)) =
      qPochhammer (root N) u / qPochhammer (root N) d * mixedSum N u d := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  calc _ = ∑ a ∈ range (d + 1), ∑ i ∈ range (a + 1), root N ^ (a * a) * ((root N ^ u)⁻¹) ^ a *
          qPochhammer (root N) u * (root N ^ (i * i) * descSymbol (root N) u i /
            (qPochhammer (root N) i ^ 2 * qPochhammer (root N) (a - i))) /
              (qPochhammer (root N) a * qPochhammer (root N) (d - a)) := by
        refine sum_congr rfl fun a ha => ?_
        rw [mem_range] at ha
        rw [add_comm a u, qPochhammer_add_eq_sum u (show a < N by omega), ← sum_div, ← mul_sum]
        have := hp a (by omega)
        have := hp (d - a) (by omega)
        field_simp
    _ = ∑ i ∈ range (d + 1), root N ^ (i * i + i * i) * ((root N ^ u)⁻¹) ^ i *
          qPochhammer (root N) u * descSymbol (root N) u i / qPochhammer (root N) i ^ 2 *
            ∑ w ∈ range (d - i + 1), root N ^ (w * w) *
              (root N ^ (i + i) * (root N ^ u)⁻¹) ^ w /
                (qPochhammer (root N) w * qPochhammer (root N) (w + i) *
                  qPochhammer (root N) (d - i - w)) := by
        rw [sum_triangle]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun w _ => ?_
        rw [Nat.add_sub_cancel_left, Nat.sub_add_eq, add_comm w i, mul_pow, ← pow_mul (root N),
          pow_add ((root N ^ u)⁻¹), show (i + w) * (i + w) = i * i + w * w + (i + i) * w by ring,
          pow_add, pow_add, pow_add]
        ring
    _ = ∑ i ∈ range (d + 1), ∑ s ∈ range (d - i + 1),
          qPochhammer (root N) u / qPochhammer (root N) d *
            (root N ^ ((i + s) * (i + s) + i * i) * ((root N ^ u)⁻¹) ^ (i + s) *
              descSymbol (root N) u (i + s) /
                (qPochhammer (root N) i ^ 2 * qPochhammer (root N) s *
                  qPochhammer (root N) (d - i - s))) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [sum_sq_div_qPochhammer_eq hq (show d - i + i < N by omega),
          show d - i + i = d by omega, mul_div_assoc', mul_sum, sum_div]
        refine sum_congr rfl fun s _ => ?_
        have hm := descSymbol_mul_prod (N := N) u i s
        have hz : root N ^ (i + i) * (root N ^ u)⁻¹ * (root N ^ i)⁻¹ =
            root N ^ i * (root N ^ u)⁻¹ := by
          rw [pow_add]
          field_simp
        rw [hz]
        generalize ∏ r ∈ range s, (1 - root N ^ i * (root N ^ u)⁻¹ * root N ^ r) = P at hm ⊢
        have hS : ((-1 : ℂ) ^ s) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
        have he : root N ^ ((i + s) * (i + s) + i * i) =
            root N ^ (i * i + i * i) * root N ^ ((s + 1).choose 2 + i * s) *
              root N ^ s.choose 2 * (root N ^ i) ^ s := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          congr 1
          have := sq_add_self s
          rw [choose_two_succ] at this ⊢
          linarith
        rw [mul_pow] at hm
        rw [he, pow_add ((root N ^ u)⁻¹)]
        linear_combination (norm := ring) (root N ^ (i * i + i * i) * ((root N ^ u)⁻¹) ^ i *
          qPochhammer (root N) u * (-1) ^ s * root N ^ ((s + 1).choose 2 + i * s) /
            (qPochhammer (root N) i ^ 2 * qPochhammer (root N) s *
              qPochhammer (root N) (d - i - s) * qPochhammer (root N) d)) * hm +
          (root N ^ (i * i + i * i) * root N ^ ((s + 1).choose 2 + i * s) *
            root N ^ s.choose 2 * (root N ^ i) ^ s * ((root N ^ u)⁻¹) ^ s *
              ((root N ^ u)⁻¹) ^ i * qPochhammer (root N) u *
                descSymbol (root N) u (i + s) /
                  (qPochhammer (root N) i ^ 2 * qPochhammer (root N) s *
                    qPochhammer (root N) (d - i - s) * qPochhammer (root N) d)) * hS
    _ = ∑ m ∈ range (d + 1), ∑ i ∈ range (m + 1),
          qPochhammer (root N) u / qPochhammer (root N) d *
            (root N ^ (m * m + i * i) * ((root N ^ u)⁻¹) ^ m * descSymbol (root N) u m /
              (qPochhammer (root N) i ^ 2 * qPochhammer (root N) (m - i) *
                qPochhammer (root N) (d - m))) := by
        rw [sum_triangle]
        refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
        rw [Nat.add_sub_cancel_left, Nat.sub_add_eq]
    _ = _ := by
        rw [mixedSum, mul_sum]
        refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        have hm' : m + 0 < N := by omega
        calc _ = qPochhammer (root N) u / qPochhammer (root N) d *
              (root N ^ (m * m) * ((root N ^ u)⁻¹) ^ m * descSymbol (root N) u m /
                qPochhammer (root N) (d - m)) * ∑ i ∈ range (m + 1),
                  root N ^ (i * i) * (root N ^ 0) ^ i / (qPochhammer (root N) i *
                    qPochhammer (root N) (i + 0) * qPochhammer (root N) (m - i)) := by
              rw [mul_sum]
              refine sum_congr rfl fun i _ => ?_
              simp only [pow_zero, one_pow, mul_one, add_zero, pow_add]
              ring
          _ = _ := by
              rw [sum_sq_div_qPochhammer_eq_single hq hm', add_zero]
              ring

/-- The sum over `b` of the data. -/
theorem sum_two_symbols {X Y : ℕ} (hX : X < N) (hY : Y < N) :
    ∑ b ∈ range N, ((root N ^ X)⁻¹) ^ b * qPochhammer (root N) (Y + b) *
        qPochhammer (root N) (X + b) / qPochhammer (root N) b ^ 2 =
      N * ((-1) ^ X * root N ^ (X + 1).choose 2) * qPochhammer (root N) Y * mixedSum N X Y := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  have hin : ∀ i ∈ range (Y + 1), ∑ b ∈ range N, ((root N ^ X)⁻¹) ^ b *
      qPochhammer (root N) (X + b) * (descSymbol (root N) b i / qPochhammer (root N) b) =
      ((root N ^ X)⁻¹) ^ i * qPochhammer (root N) (N - 1 - X) *
        (qPochhammer (root N) (i + X) / qPochhammer (root N) i) := by
    intro i hi
    rw [mem_range] at hi
    rcases lt_or_ge (i + X) N with h | h
    · rw [← sum_subset (s₁ := Ico i (i + (N - (i + X))))
        (fun b hb => by simp only [mem_Ico, mem_range] at hb ⊢; omega) fun b hb hb' => by
          simp only [mem_Ico, mem_range, not_and, not_lt] at hb hb'
          rcases lt_or_ge b i with h' | h'
          · simp [descSymbol_eq_zero h']
          · simp [qPochhammer_eq_zero hq (NeZero.pos N)
              (show N ≤ X + b by have := hb' h'; omega)],
        sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      calc _ = ((root N ^ X)⁻¹) ^ i * ∑ k ∈ range (N - (i + X)), ((root N ^ X)⁻¹) ^ k *
            (qPochhammer (root N) (i + X + k) / qPochhammer (root N) k) := by
            rw [mul_sum]
            refine sum_congr rfl fun k hk => ?_
            rw [mem_range] at hk
            rw [descSymbol_eq_div hq (Nat.le_add_right i k) (by omega), Nat.add_sub_cancel_left,
              show X + (i + k) = i + X + k by omega, pow_add]
            have := hp (i + k) (by omega)
            have := hp k (by omega)
            field_simp
        _ = _ := by
            rw [sum_shift h hX, descSymbol_eq_div hq (Nat.le_add_left X i) h,
              Nat.add_sub_cancel]
            ring
    · rw [qPochhammer_eq_zero hq (NeZero.pos N) h, zero_div, mul_zero]
      refine sum_eq_zero fun b _ => ?_
      rcases lt_or_ge b i with h' | h'
      · simp [descSymbol_eq_zero h']
      · simp [qPochhammer_eq_zero hq (NeZero.pos N) (show N ≤ X + b by omega)]
  calc _ = ∑ b ∈ range N, ∑ i ∈ range (Y + 1), qPochhammer (root N) Y ^ 2 * (root N ^ (i * i) /
          (qPochhammer (root N) i ^ 2 * qPochhammer (root N) (Y - i))) *
        (((root N ^ X)⁻¹) ^ b * qPochhammer (root N) (X + b) *
          (descSymbol (root N) b i / qPochhammer (root N) b)) := by
        refine sum_congr rfl fun b hb => ?_
        rw [add_comm Y b, qPochhammer_add_eq_sum b hY, mul_sum, mul_sum, sum_mul, sum_div]
        refine sum_congr rfl fun i _ => ?_
        have := hp b (mem_range.1 hb)
        field_simp
    _ = qPochhammer (root N) Y ^ 2 * qPochhammer (root N) (N - 1 - X) *
          ∑ i ∈ range (Y + 1), root N ^ (i * i) * ((root N ^ X)⁻¹) ^ i *
            qPochhammer (root N) (i + X) /
              (qPochhammer (root N) i ^ 3 * qPochhammer (root N) (Y - i)) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [← mul_sum, hin i hi]
        ring
    _ = _ := by
        rw [sum_cube_eq_mixedSum X hY, ← qPochhammer_reflect hX]
        have := hp Y hY
        field_simp

/-- The transformation at `z = q ^ (- L)`. -/
theorem sum_transform {y L : ℕ} (hy : y < N) (hL : L ≤ y) :
    ∑ t ∈ range (L + 1), root N ^ (t * t) * ((root N ^ L)⁻¹) ^ t /
        (qPochhammer (root N) t * qPochhammer (root N) (y - t) * qPochhammer (root N) (L - t)) =
      qPochhammer (root N) y / qPochhammer (root N) L * ∑ t ∈ range (y + 1),
        root N ^ (t * t) * ((root N ^ L)⁻¹) ^ t /
          (qPochhammer (root N) t ^ 2 * qPochhammer (root N) (y - t)) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  have h := sum_sq_div_qPochhammer_eq hq (show y + 0 < N by omega) (root N ^ L)⁻¹
  simp only [add_zero, pow_zero, inv_one, mul_one, zero_mul] at h
  simp only [sq]
  rw [h, div_mul_div_comm, mul_comm (qPochhammer (root N) L), ← div_mul_div_comm,
    div_self (hp y hy), one_mul, sum_div]
  refine (sum_congr rfl fun t ht => ?_).trans
    (sum_subset (range_subset_range.2 (by omega)) fun t _ ht => ?_)
  · rw [mem_range] at ht
    have hm := descSymbol_mul_prod (N := N) L 0 t
    simp only [pow_zero, one_mul, descSymbol, range_zero, prod_empty, zero_add] at hm
    rw [hm, ← descSymbol, descSymbol_eq_div hq (show t ≤ L by omega) (by omega),
      show t * t = (t + 1).choose 2 + t.choose 2 by
        have := sq_add_self t
        rw [choose_two_succ] at this ⊢
        linarith, pow_add]
    have hS : ((-1 : ℂ) ^ t) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have := hp L (by omega)
    field_simp
    rw [hS, mul_one]
  · rw [mem_range] at ht
    have hm := descSymbol_mul_prod (N := N) L 0 t
    simp only [pow_zero, one_mul, descSymbol, range_zero, prod_empty, zero_add] at hm
    rw [hm, ← descSymbol, descSymbol_eq_zero (show L < t by omega)]
    simp

/-- The sum over `d` of the data at a shift `m`. -/
theorem sum_shifted_slice {y m : ℕ} (hy : y < N) (hm : m ≤ y) :
    ∑ k ∈ range (y - m + 1), (-1) ^ k * root N ^ (k + 1).choose 2 *
        qPochhammer (root N) (N - 1 - y + m + k) /
          (qPochhammer (root N) (k + m) * qPochhammer (root N) k) =
      N * ((-1) ^ (N - 1 - y + m) * root N ^ (N - 1 - y + m + 1).choose 2) *
        (qPochhammer (root N) y / qPochhammer (root N) (y - m) * ∑ t ∈ range (y + 1),
          root N ^ (t * t) * ((root N ^ (y - m))⁻¹) ^ t /
            (qPochhammer (root N) t ^ 2 * qPochhammer (root N) (y - t))) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  set e := N - 1 - y with he
  set L := y - m with hL
  have hterm : ∀ k ∈ range (L + 1), (-1) ^ k * root N ^ (k + 1).choose 2 *
      qPochhammer (root N) (e + m + k) /
        (qPochhammer (root N) (k + m) * qPochhammer (root N) k) =
      N * ((-1) ^ (e + m) * root N ^ (e + m + 1).choose 2) * (root N ^ (k * k) *
        (root N ^ (e + m + 1)) ^ k / (qPochhammer (root N) k * qPochhammer (root N) (k + m) *
          qPochhammer (root N) (L - k))) := by
    intro k hk
    rw [mem_range] at hk
    have href := qPochhammer_reflect (show e + m + k < N by omega)
    rw [show N - 1 - (e + m + k) = L - k by omega] at href
    have e' : qPochhammer (root N) (e + m + k) =
        N * ((-1) ^ (e + m + k) * root N ^ (e + m + k + 1).choose 2) /
          qPochhammer (root N) (L - k) := by
      rw [eq_div_iff (hp _ (by omega)), ← href, mul_comm]
    have hx : root N ^ (k + 1).choose 2 * root N ^ (e + m + k + 1).choose 2 =
        root N ^ (e + m + 1).choose 2 * (root N ^ (k * k) * (root N ^ (e + m + 1)) ^ k) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have := sq_add_self k
      rw [choose_two_runs]
      linarith
    have hS : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [e', pow_add (-1 : ℂ) (e + m)]
    linear_combination (norm := ring) ((N : ℂ) * (-1) ^ (e + m) / (qPochhammer (root N) k *
      qPochhammer (root N) (k + m) * qPochhammer (root N) (L - k))) *
        (((-1 : ℂ) ^ k) ^ 2 * hx + root N ^ (e + m + 1).choose 2 *
          (root N ^ (k * k) * (root N ^ (e + m + 1)) ^ k) * hS)
  rw [sum_congr rfl hterm, ← mul_sum, ← sum_transform hy (by omega),
    sum_sq_div_qPochhammer_eq hq (show L + m < N by omega), show L + m = y by omega]
  refine congrArg _ ?_
  rw [sum_div]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  have hprod : qPochhammer (root N) e *
      ∏ r ∈ range t, (1 - root N ^ (e + m + 1) * (root N ^ m)⁻¹ * root N ^ r) =
        qPochhammer (root N) (e + t) := by
    rw [show e + m + 1 = e + 1 + m by omega, pow_add _ (e + 1),
      mul_inv_cancel_right₀ (pow_ne_zero m hq0), qPochhammer_mul_prod]
  have r1 := qPochhammer_reflect (show e + t < N by omega)
  rw [show N - 1 - (e + t) = y - t by omega] at r1
  have r2 := qPochhammer_reflect (show e < N by omega)
  rw [show N - 1 - e = y by omega] at r2
  have hx : root N ^ ((t + 1).choose 2 + m * t) * root N ^ (e + t + 1).choose 2 =
      root N ^ (e + 1).choose 2 * (root N ^ (t * t) * ((root N ^ L)⁻¹) ^ t) := by
    rw [inv_pow, ← pow_mul]
    simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
    refine Canon.Kashaev.zpow_eq_zpow hq ⟨(t : ℤ), ?_⟩
    have h2 := sq_add_self t
    have h3 : ((t : ℤ) ^ 2 + t) = ((t + 1).choose 2 : ℕ) + ((t + 1).choose 2 : ℕ) := by
      exact_mod_cast h2
    have h4 : ((e + t + 1).choose 2 : ℤ) = ((e + 1).choose 2 : ℕ) + ((t + 1).choose 2 : ℕ) +
        (e : ℤ) * t := by
      exact_mod_cast choose_two_runs e t
    have h5 : (L : ℤ) = (y : ℤ) - m := by omega
    have h6 : (e : ℤ) = (N : ℤ) - 1 - y := by omega
    push_cast
    rw [h4, h5, h6]
    linear_combination -h3
  have h0 := hp e (by omega)
  have := hp y hy
  have := hp t (by omega)
  have := hp (L - t) (by omega)
  have := hp (y - t) (by omega)
  have hS : ((-1 : ℂ) ^ t) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [pow_add (-1 : ℂ) e t, ← hprod] at r1
  generalize ∏ r ∈ range t, (1 - root N ^ (e + m + 1) * (root N ^ m)⁻¹ * root N ^ r) = P at r1 ⊢
  have hP : P * qPochhammer (root N) (y - t) * root N ^ (e + 1).choose 2 =
      qPochhammer (root N) y * (-1) ^ t * root N ^ (e + t + 1).choose 2 := by
    have hN : (N : ℂ) * (-1) ^ e ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N)) (pow_ne_zero _ (by norm_num))
    refine mul_left_cancel₀ (mul_ne_zero hN h0) ?_
    linear_combination ((N : ℂ) * (-1) ^ e * root N ^ (e + 1).choose 2) * r1 -
      ((N : ℂ) * (-1) ^ e * (-1) ^ t * root N ^ (e + t + 1).choose 2) * r2
  have hT : root N ^ (e + 1).choose 2 ≠ 0 := pow_ne_zero _ hq0
  linear_combination (norm := (field_simp; ring)) (1 / (root N ^ (e + 1).choose 2 *
    qPochhammer (root N) t * qPochhammer (root N) (L - t) * qPochhammer (root N) y *
      qPochhammer (root N) (y - t))) *
    (((-1 : ℂ) ^ t * root N ^ ((t + 1).choose 2 + m * t)) * hP +
      qPochhammer (root N) y * root N ^ ((t + 1).choose 2 + m * t) *
        root N ^ (e + t + 1).choose 2 * hS + qPochhammer (root N) y * hx)

/-- **The slice of the data.** -/
theorem sum_data_slice {a y : ℕ} (ha : a < N) (hy : y < N) :
    ∑ d ∈ range (y + 1), ∑ b ∈ range N,
      qPochhammer (root N) (a + b) * qPochhammer (root N) (d + (N - 1 - y)) *
          qPochhammer (root N) (b + d) * qPochhammer (root N) (N - 1 - a) ^ 2 /
          (qPochhammer (root N) b ^ 2 * qPochhammer (root N) d ^ 2 *
            qPochhammer (root N) (N - 1 - y) ^ 2) *
        ((-1) ^ (a + (N - 1 - y)) *
          root N ^ (((N - 1 - y + 1).choose 2 : ℤ) - b * d - ((a + 1).choose 2 : ℤ))) =
      (N : ℂ) ^ 2 * ((-1) ^ a * root N ^ (a + 1).choose 2) / qPochhammer (root N) a *
        sliceSum N a y := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  set e := N - 1 - y with he
  have hP := qPochhammer_reflect ha
  set C := (N : ℂ) ^ 3 * ((-1) ^ (a + e) * root N ^ ((a + 1).choose 2 + (e + 1).choose 2)) /
    (qPochhammer (root N) a * qPochhammer (root N) e ^ 2) with hC
  have h1 : ∀ d ∈ range (y + 1), ∑ b ∈ range N,
      qPochhammer (root N) (a + b) * qPochhammer (root N) (d + e) *
          qPochhammer (root N) (b + d) * qPochhammer (root N) (N - 1 - a) ^ 2 /
          (qPochhammer (root N) b ^ 2 * qPochhammer (root N) d ^ 2 *
            qPochhammer (root N) e ^ 2) *
        ((-1) ^ (a + e) * root N ^ (((e + 1).choose 2 : ℤ) - b * d - ((a + 1).choose 2 : ℤ))) =
      ∑ m ∈ range (a + 1), C * ((-1) ^ d * root N ^ (d + 1).choose 2 * root N ^ (m * m) *
        ((root N ^ d)⁻¹) ^ m * qPochhammer (root N) (d + e) * descSymbol (root N) d m /
          (qPochhammer (root N) d ^ 2 * qPochhammer (root N) m ^ 2 *
            qPochhammer (root N) (a - m))) := by
    intro d hd
    rw [mem_range] at hd
    have hb : ∀ b : ℕ, root N ^ (((e + 1).choose 2 : ℤ) - b * d - ((a + 1).choose 2 : ℤ)) =
        root N ^ (e + 1).choose 2 * ((root N ^ d)⁻¹) ^ b * (root N ^ (a + 1).choose 2)⁻¹ :=
      fun b => by
        rw [inv_pow, ← pow_mul]
        simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
        congr 1
        push_cast
        ring
    have hS : ((-1 : ℂ) ^ a) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have hTa : root N ^ (a + 1).choose 2 ≠ 0 := pow_ne_zero _ hq0
    have := hp a ha
    calc _ = qPochhammer (root N) (N - 1 - a) ^ 2 * (-1) ^ (a + e) *
          root N ^ (e + 1).choose 2 * (root N ^ (a + 1).choose 2)⁻¹ *
            qPochhammer (root N) (d + e) /
              (qPochhammer (root N) d ^ 2 * qPochhammer (root N) e ^ 2) *
          ∑ b ∈ range N, ((root N ^ d)⁻¹) ^ b * qPochhammer (root N) (a + b) *
            qPochhammer (root N) (d + b) / qPochhammer (root N) b ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [hb, add_comm b d]
          ring
      _ = C * ((-1) ^ d * root N ^ (d + 1).choose 2 * qPochhammer (root N) (d + e) /
          qPochhammer (root N) d ^ 2) * mixedSum N d a := by
          have e1 : qPochhammer (root N) (N - 1 - a) =
              N * ((-1) ^ a * root N ^ (a + 1).choose 2) / qPochhammer (root N) a := by
            rw [eq_div_iff (hp a ha), hP]
          rw [sum_two_symbols (by omega) ha, e1, hC, pow_add (root N)]
          field_simp
          simp only [← pow_mul] at hS ⊢
          rw [hS]
          ring
      _ = _ := by
          rw [mixedSum, mul_sum]
          refine sum_congr rfl fun m _ => ?_
          ring
  rw [sum_congr rfl h1, sum_comm, sliceSum, mul_sum, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  rcases lt_or_ge y m with hym | hmy
  · rw [sum_eq_zero fun d hd => by
      rw [mem_range] at hd
      simp [descSymbol_eq_zero (show d < m by omega)],
      sum_eq_zero fun t _ => by simp [descSymbol_eq_zero hym]]
    simp
  rw [← sum_subset (s₁ := Ico m (y + 1))
    (fun d hd => by simp only [mem_Ico, mem_range] at hd ⊢; omega) fun d hd hd' => by
      simp only [mem_Ico, mem_range, not_and, not_lt] at hd hd'
      rw [descSymbol_eq_zero (show d < m by
        by_contra h
        have := hd' (by omega)
        omega)]
      simp,
    sum_Ico_eq_sum_range, show y + 1 - m = y - m + 1 by omega]
  calc _ = C * ((-1) ^ m * root N ^ (m + 1).choose 2) /
        (qPochhammer (root N) m ^ 2 * qPochhammer (root N) (a - m)) *
          ∑ k ∈ range (y - m + 1), (-1) ^ k * root N ^ (k + 1).choose 2 *
            qPochhammer (root N) (e + m + k) /
              (qPochhammer (root N) (k + m) * qPochhammer (root N) k) := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        have he' : root N ^ (m + k + 1).choose 2 * root N ^ (m * m) *
            ((root N ^ (m + k))⁻¹) ^ m =
            root N ^ (m + 1).choose 2 * root N ^ (k + 1).choose 2 := by
          have : root N ^ ((m + k) * m) ≠ 0 := pow_ne_zero _ hq0
          rw [inv_pow, ← pow_mul, choose_two_runs, ← pow_add, ← pow_add,
            show (m + 1).choose 2 + (k + 1).choose 2 + m * k + m * m =
              (m + 1).choose 2 + (k + 1).choose 2 + (m + k) * m by ring, pow_add,
            mul_inv_cancel_right₀ this]
        rw [descSymbol_eq_div hq (Nat.le_add_right m k) (by omega), Nat.add_sub_cancel_left,
          show m + k + e = e + m + k by omega, add_comm k m, pow_add (-1 : ℂ) m]
        have := hp (m + k) (by omega)
        have := hp k (by omega)
        linear_combination (norm := (field_simp; ring)) (C * (-1) ^ m * (-1) ^ k *
          qPochhammer (root N) (e + m + k) /
            (qPochhammer (root N) m ^ 2 * qPochhammer (root N) (a - m) *
              (qPochhammer (root N) (m + k) * qPochhammer (root N) k))) * he'
    _ = _ := by
        rw [he, sum_shifted_slice hy hmy, ← he, hC, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have he' : root N ^ ((a + 1).choose 2 + (e + 1).choose 2) * root N ^ (m + 1).choose 2 *
            root N ^ (e + m + 1).choose 2 * ((root N ^ (y - m))⁻¹) ^ t *
              root N ^ (t * t) =
            root N ^ (a + 1).choose 2 * (root N ^ (e + 1).choose 2) ^ 2 *
              root N ^ (m * m + t * t + m * t) * ((root N ^ y)⁻¹) ^ (m + t) := by
          rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
          refine Canon.Kashaev.zpow_eq_zpow hq ⟨(m : ℤ), ?_⟩
          have h1 : ((m : ℤ) ^ 2 + m) =
              ((m + 1).choose 2 : ℕ) + ((m + 1).choose 2 : ℕ) := by
            exact_mod_cast sq_add_self m
          have h2 : ((e + m + 1).choose 2 : ℤ) =
              ((e + 1).choose 2 : ℕ) + ((m + 1).choose 2 : ℕ) + (e : ℤ) * m := by
            exact_mod_cast choose_two_runs e m
          have h3 : ((y - m : ℕ) : ℤ) = (y : ℤ) - m := by omega
          have h4 : (e : ℤ) = (N : ℤ) - 1 - y := by omega
          push_cast
          rw [h2, h3, h4]
          linear_combination -h1
        have r2 := qPochhammer_reflect hy
        rw [← he] at r2
        have hS : ((-1 : ℂ) ^ e) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
        have hm2 : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
        have r3 := qPochhammer_reflect (show e < N by omega)
        rw [show N - 1 - e = y by omega] at r3
        have hey : qPochhammer (root N) e ^ 2 * qPochhammer (root N) y ^ 2 =
            (N : ℂ) ^ 2 * (root N ^ (e + 1).choose 2) ^ 2 := by
          rw [← mul_pow, mul_comm (qPochhammer (root N) e), r3]
          linear_combination ((N : ℂ) * root N ^ (e + 1).choose 2) ^ 2 * hS
        have := hp e (by omega)
        have := hp a ha
        have := hp y hy
        have := hp (y - m) (by omega)
        rw [mem_range] at ht
        have := hp t (by omega)
        have := hp (y - t) (by omega)
        rw [descSymbol_eq_div hq hmy hy, pow_add (-1 : ℂ) a, pow_add (-1 : ℂ) e]
        linear_combination (norm := (field_simp; ring)) ((N : ℂ) ^ 4 * (-1) ^ a *
          ((-1 : ℂ) ^ e) ^ 2 * ((-1 : ℂ) ^ m) ^ 2 * qPochhammer (root N) y /
            (qPochhammer (root N) a * qPochhammer (root N) e ^ 2 * qPochhammer (root N) m ^ 2 *
              qPochhammer (root N) (a - m) * qPochhammer (root N) (y - m) *
              (qPochhammer (root N) t ^ 2 * qPochhammer (root N) (y - t)))) * he' +
          ((N : ℂ) ^ 2 * (-1) ^ a * qPochhammer (root N) y * root N ^ (a + 1).choose 2 *
              root N ^ (m * m + t * t + m * t) * ((root N ^ y)⁻¹) ^ (m + t) /
            (qPochhammer (root N) a * qPochhammer (root N) e ^ 2 * qPochhammer (root N) m ^ 2 *
              qPochhammer (root N) (a - m) * qPochhammer (root N) (y - m) *
              (qPochhammer (root N) t ^ 2 * qPochhammer (root N) (y - t)))) *
            ((N : ℂ) ^ 2 * (root N ^ (e + 1).choose 2) ^ 2 * ((-1 : ℂ) ^ e) ^ 2 * hm2 +
              (N : ℂ) ^ 2 * (root N ^ (e + 1).choose 2) ^ 2 * hS - hey)

/-- **The slice of the word.** -/
theorem sum_word_slice {a : ℕ} (ha : a < N) (y : ℕ) :
    ∑ k ∈ range (a + 1), ∑ m ∈ range (y + 1), (-1) ^ k * root N ^ k.choose 2 *
      (root N ^ (m * m) * ((root N ^ y)⁻¹) ^ (a + m) * (root N ^ a) ^ m) *
        qPochhammer (root N) y * qPochhammer (root N) (y + (a - k)) *
          descSymbol (root N) (y - m) k /
            (qPochhammer (root N) k * qPochhammer (root N) (a - k) ^ 2 *
              (qPochhammer (root N) m ^ 2 * qPochhammer (root N) (y - m))) =
      sliceSum N a y := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hq0 : root N ≠ 0 := hq.ne_zero (NeZero.ne N)
  have hp : ∀ n, n < N → qPochhammer (root N) n ≠ 0 := fun n =>
    Canon.Kashaev.qPochhammer_ne_zero hq
  rw [sliceSum, mul_sum]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  set c := root N ^ (m * m) * ((root N ^ y)⁻¹) ^ (a + m) * (root N ^ a) ^ m *
    qPochhammer (root N) y ^ 2 / (qPochhammer (root N) m ^ 2 * qPochhammer (root N) (y - m))
    with hc
  calc _ = ∑ k ∈ range (a + 1), ∑ i ∈ range (a - k + 1), c * ((-1) ^ k * root N ^ k.choose 2 *
        descSymbol (root N) (y - m) k /
          (qPochhammer (root N) k * qPochhammer (root N) (a - k - i))) *
            (root N ^ (i * i) * descSymbol (root N) y i / qPochhammer (root N) i ^ 2) := by
        refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        rw [qPochhammer_add_eq_sum y (show a - k < N by omega), mul_sum, mul_sum, sum_mul,
          sum_div]
        refine sum_congr rfl fun i _ => ?_
        have := hp (a - k) (by omega)
        rw [hc]
        field_simp
    _ = ∑ i ∈ range (a + 1), c * (root N ^ (i * i) * descSymbol (root N) y i /
          qPochhammer (root N) i ^ 2) * ∑ k ∈ range (a - i + 1), (-1) ^ k *
            root N ^ k.choose 2 *
              (∏ r ∈ range k, (1 - root N ^ (y - m) * ((root N)⁻¹) ^ r)) /
                (qPochhammer (root N) k * qPochhammer (root N) (a - i - k)) := by
        rw [sum_comm' (t' := range (a + 1)) (s' := fun i => range (a - i + 1))
          fun k i => by simp only [mem_range]; omega]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [Nat.sub_right_comm, descSymbol_eq_prod hq0]
        ring
    _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [sum_descending (root N ^ (y - m)) (show a - i < N by omega), hc]
        have he : root N ^ (m * m) * ((root N ^ y)⁻¹) ^ (a + m) * (root N ^ a) ^ m *
            root N ^ (i * i) * (root N ^ (y - m)) ^ (a - i) =
            root N ^ (i * i + m * m + i * m) * ((root N ^ y)⁻¹) ^ (i + m) := by
          rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          simp only [← zpow_natCast (root N), ← zpow_neg, ← zpow_add₀ hq0]
          congr 1
          have h1 : ((y - m : ℕ) : ℤ) = (y : ℤ) - m := by omega
          have h2 : ((a - i : ℕ) : ℤ) = (a : ℤ) - i := by omega
          push_cast
          rw [h1, h2]
          ring
        linear_combination (norm := ring) (descSymbol (root N) y i *
          qPochhammer (root N) y ^ 2 / (qPochhammer (root N) i ^ 2 *
            qPochhammer (root N) (a - i) *
              (qPochhammer (root N) m ^ 2 * qPochhammer (root N) (y - m)))) * he

end VolumeConjecture.Expansion.SevenSeven

end
