/-
Placewise arithmetic of tables of residues.
-/
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistTables
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

/-!
# Placewise arithmetic of tables

The places of a table are reduced modulo `p`, and two tables are multiplied place by place, with a
few dozen operations on whole numbers: the reduction multiplies by `2 ^ 55 / p + 1` and keeps the
quotients, the product adds the copies of one table selected by the bits of the other.  So a check
by `decide +kernel` reads no places one by one.

## Main definitions

* `VolumeConjecture.ModularityAux.TwistCheck.digits`: the number with given places.
* `VolumeConjecture.ModularityAux.TwistCheck.modTable`, `mulTable`: placewise reduction, product.
* `VolumeConjecture.ModularityAux.TwistCheck.upTable`: the products of `prefixTable` in increasing
  order.

## Main results

* `VolumeConjecture.ModularityAux.TwistCheck.modTable_digits`, `mulTable_digits`.
* `VolumeConjecture.ModularityAux.TwistCheck.place_digits_mul`: the places of a product.
-/

open Finset

namespace VolumeConjecture.ModularityAux.TwistCheck

/-- The number with the places `c i`, `i < n`. -/
def digits (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, c i * (2 ^ tableWidth) ^ i

/-- The table with all `n` places one. -/
def ones (n : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 92 n)) 1) 4951760157141521099596496895

/-- The places modulo `p` of a table of `n` places below `640 p ^ 2`. -/
noncomputable def modTable (p n X : ℕ) : ℕ :=
  withLit X fun X => Nat.sub X (Nat.mul p (Nat.land
    (Nat.shiftRight (Nat.mul X (Nat.succ (Nat.div 36028797018963968 p))) 55)
    (Nat.mul (ones n) 137438953471)))

/-- `A` times `2 ^ K` plus the products of the places of `X` and the low `K` bits of those of `U`,
`E` being the table of ones. -/
noncomputable def bitLoop (E U X K : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun A => A)
    (fun k ih A => ih (Nat.add (Nat.shiftLeft A 1)
      (Nat.land X (Nat.mul (Nat.land (Nat.shiftRight U k) E) 4951760157141521099596496895)))) K

/-- The products modulo `p` of the places of two tables of residues. -/
noncomputable def mulTable (p n U X : ℕ) : ℕ :=
  withLit U fun U => withLit X fun X => withLit (ones n) fun E =>
    modTable p n (bitLoop E U X (Nat.succ (Nat.log2 p)) 0)

/-- The products `prefixRes l g u q i`, `i < n`, put upwards above the place at the bit `s`, with
the last argument `v` and the product `a` running along. -/
noncomputable def upBelow (l : ℕ) (g : ℕ → ℕ) (q n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ T => T)
    (fun _ ih s v a T => ih (Nat.add s 92) (Nat.mod (Nat.mul v q) l) (Nat.mod (Nat.mul a (g v)) l)
      (Nat.add T (Nat.shiftLeft a s))) n

/-- The same as `upBelow` at `4 m + r`, four products a round. -/
noncomputable def upRounds (l : ℕ) (g : ℕ → ℕ) (q r m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ) (upBelow l g q r)
    (fun _ ih s v₀ a₀ T => (fun v₁ a₁ => (fun v₂ a₂ => (fun v₃ a₃ =>
      ih (Nat.add s 368) (Nat.mod (Nat.mul v₃ q) l) (Nat.mod (Nat.mul a₃ (g v₃)) l)
        (Nat.add T (Nat.shiftLeft (Nat.add a₀ (Nat.shiftLeft (Nat.add a₁ (Nat.shiftLeft
          (Nat.add a₂ (Nat.shiftLeft a₃ 92)) 92)) 92)) s)))
      (Nat.mod (Nat.mul v₂ q) l) (Nat.mod (Nat.mul a₂ (g v₂)) l))
      (Nat.mod (Nat.mul v₁ q) l) (Nat.mod (Nat.mul a₁ (g v₁)) l))
      (Nat.mod (Nat.mul v₀ q) l) (Nat.mod (Nat.mul a₀ (g v₀)) l)) m

/-- The table of `prefixRes l g u q i`, `i < n`, at the places `i`. -/
noncomputable def upTable (l : ℕ) (g : ℕ → ℕ) (u q n : ℕ) : ℕ :=
  withLit l fun l => withLit q fun q => upRounds l g q (n % 4) (n / 4) 0 (u % l) (1 % l) 0

theorem digits_succ (c : ℕ → ℕ) (n : ℕ) :
    digits c (n + 1) = c 0 + 2 ^ tableWidth * digits (fun i => c (i + 1)) n := by
  rw [digits, digits, sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem digits_congr {c c' : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, c i = c' i) :
    digits c n = digits c' n :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem place_digits {c : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, c i < 2 ^ tableWidth) (t : ℕ) :
    place t (digits c n) = if t < n then c t else 0 :=
  place_sum h t

theorem digits_mul (c : ℕ → ℕ) (n a : ℕ) : digits c n * a = digits (fun i => c i * a) n := by
  rw [digits, digits, sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem digits_add (c d : ℕ → ℕ) (n : ℕ) :
    digits c n + digits d n = digits (fun i => c i + d i) n := by
  simp only [digits, ← sum_add_distrib, add_mul]

theorem digits_split (c : ℕ → ℕ) (m n : ℕ) :
    digits c (m + n) = digits c m + (2 ^ tableWidth) ^ m * digits (fun i => c (m + i)) n := by
  simp only [digits, sum_range_add, mul_sum, pow_add]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem digits_lt : ∀ {n : ℕ} {c : ℕ → ℕ}, (∀ i < n, c i < 2 ^ tableWidth) →
    digits c n < (2 ^ tableWidth) ^ n
  | 0, _, _ => by simp [digits]
  | n + 1, c, h => by
    rw [digits, sum_range_succ, ← digits]
    have h1 : (c n + 1) * (2 ^ tableWidth) ^ n ≤ 2 ^ tableWidth * (2 ^ tableWidth) ^ n :=
      Nat.mul_le_mul_right _ (h n n.lt_succ_self)
    have h2 := digits_lt (n := n) fun i hi => h i (hi.trans n.lt_succ_self)
    rw [add_mul, one_mul, ← pow_succ'] at h1
    omega

/-- The lowest `m` places. -/
theorem digits_land_low {c : ℕ → ℕ} {m n : ℕ} (h : ∀ i < m, c i < 2 ^ tableWidth) :
    digits c (m + n) &&& 2 ^ (92 * m) - 1 = digits c m := by
  rw [Nat.and_two_pow_sub_one_eq_mod, pow_mul, digits_split]
  show (_ + (2 ^ tableWidth) ^ m * _) % (2 ^ tableWidth) ^ m = _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (digits_lt h)]

/-- The places from the `m`-th on. -/
theorem digits_shiftRight {c : ℕ → ℕ} {m n : ℕ} (h : ∀ i < m, c i < 2 ^ tableWidth) :
    digits c (m + n) >>> (92 * m) = digits (fun i => c (m + i)) n := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul, digits_split]
  show (_ + (2 ^ tableWidth) ^ m * _) / (2 ^ tableWidth) ^ m = _
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos _)), Nat.div_eq_of_lt (digits_lt h),
    zero_add]

theorem ones_eq (n : ℕ) : ones n = digits (fun _ => 1) n := by
  simp only [digits, one_mul, Nat.geomSum_eq (show 2 ≤ 2 ^ tableWidth by norm_num [tableWidth])]
  show (2 ^ (92 * n) - 1) / _ = _
  rw [pow_mul]
  norm_num [tableWidth]

/-- Conjunctions are placewise. -/
theorem digits_land : ∀ {n : ℕ} {f g : ℕ → ℕ}, (∀ i < n, f i < 2 ^ tableWidth) →
    (∀ i < n, g i < 2 ^ tableWidth) → digits f n &&& digits g n = digits (fun i => f i &&& g i) n
  | 0, _, _, _, _ => by simp [digits]
  | n + 1, f, g, hf, hg => by
    have hf0 := hf 0 n.succ_pos
    have hg0 := hg 0 n.succ_pos
    rw [digits_succ, digits_succ, digits_succ,
      ← digits_land (fun i hi => hf (i + 1) (by omega)) (fun i hi => hg (i + 1) (by omega)),
      ← Nat.mod_add_div ((f 0 + _) &&& (g 0 + _)) (2 ^ tableWidth), Nat.and_mod_two_pow,
      Nat.and_div_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hf0, Nat.div_eq_of_lt hg0,
      zero_add, zero_add]

/-- The middle bits of every place. -/
theorem digits_shiftRight_land : ∀ {n : ℕ} {c : ℕ → ℕ}, (∀ i < n, c i < 2 ^ tableWidth) →
    digits c n >>> 55 &&& digits (fun _ => 2 ^ 37 - 1) n = digits (fun i => c i / 2 ^ 55) n
  | 0, _, _ => by simp [digits]
  | n + 1, c, hc => by
    have hc0 := hc 0 n.succ_pos
    have hM : 2 ^ 37 - 1 < 2 ^ tableWidth := by norm_num [tableWidth]
    rw [digits_succ c, digits_succ (fun _ => 2 ^ 37 - 1), digits_succ,
      ← digits_shiftRight_land fun i hi => hc (i + 1) (by omega)]
    generalize digits (fun i => c (i + 1)) n = R, digits (fun _ => 2 ^ 37 - 1) n = M
    simp only [Nat.shiftRight_eq_div_pow]
    rw [← Nat.mod_add_div (_ &&& (_ + _)) (2 ^ tableWidth), Nat.and_mod_two_pow,
      Nat.and_div_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num
        [tableWidth])), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hM,
      zero_add, Nat.div_div_eq_div_mul, mul_comm (2 ^ 55), ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hc0, zero_add]
    congr 1
    rw [show 2 ^ tableWidth * R = 2 ^ 55 * (2 ^ 37 * R) by norm_num [tableWidth]; ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
    exact hc0

/-- The quotient by `p` from a product and a shift. -/
theorem mul_div_eq_div {p x : ℕ} (hp : 0 < p) (hx : x * p < 2 ^ 55) :
    x * (2 ^ 55 / p + 1) / 2 ^ 55 = x / p := by
  generalize 2 ^ 55 = K at hx ⊢
  have h1 := Nat.lt_mul_div_succ K hp
  have h2 : p * (K / p) ≤ K := Nat.mul_div_le K p
  have h3 := Nat.mul_div_le x p
  have h4 := Nat.lt_mul_div_succ x hp
  refine Nat.div_eq_of_lt_le ?_ ?_
  · refine Nat.le_of_mul_le_mul_left ?_ hp
    calc p * (x / p * K) = p * (x / p) * K := by ring
      _ ≤ x * K := Nat.mul_le_mul_right _ h3
      _ ≤ x * (p * (K / p + 1)) := Nat.mul_le_mul_left _ h1.le
      _ = p * (x * (K / p + 1)) := by ring
  · refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
    calc p * (x * (K / p + 1)) = x * (p * (K / p) + p) := by ring
      _ ≤ x * (K + p) := Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 _)
      _ = x * K + x * p := by ring
      _ < (x + 1) * K := by rw [add_mul, one_mul]; omega
      _ ≤ p * (x / p + 1) * K := Nat.mul_le_mul_right _ h4
      _ = p * ((x / p + 1) * K) := by ring

/-- **Placewise reduction.** -/
theorem modTable_digits {p n : ℕ} {c : ℕ → ℕ} (hp : 0 < p) (hp' : p ≤ 2 ^ 15)
    (hc : ∀ i < n, c i ≤ 640 * (p * p)) : modTable p n (digits c n) = digits (fun i => c i % p) n
    := by
  have hxp : ∀ i < n, c i * p < 2 ^ 55 := fun i hi =>
    ((Nat.mul_le_mul_right p (hc i hi)).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 640
      (Nat.mul_le_mul hp' hp')) hp')).trans_lt (by norm_num)
  have hlt : ∀ i < n, c i * (2 ^ 55 / p + 1) < 2 ^ tableWidth := fun i hi => by
    have h1 : c i / p ≤ 640 * 2 ^ 15 := (Nat.div_le_div_right (hc i hi)).trans (by
      rw [← mul_assoc, Nat.mul_div_cancel _ hp]; exact Nat.mul_le_mul_left _ hp')
    rw [← mul_div_eq_div hp (hxp i hi), Nat.div_le_iff_le_mul (Nat.two_pow_pos _)] at h1
    exact h1.trans_lt (by norm_num [tableWidth])
  rw [modTable, withLit_eq]
  show digits c n - p * ((digits c n * (2 ^ 55 / p + 1)) >>> 55 &&& ones n * (2 ^ 37 - 1)) = _
  rw [ones_eq, digits_mul, digits_mul]
  simp only [one_mul]
  rw [digits_shiftRight_land hlt, mul_comm p, digits_mul]
  refine Nat.sub_eq_of_eq_add ?_
  rw [digits_add]
  exact digits_congr fun i hi => by
    rw [mul_div_eq_div hp (hxp i hi), mul_comm, Nat.mod_add_div]

theorem bitLoop_eq {n : ℕ} {u x : ℕ → ℕ} (hx : ∀ i < n, x i < 2 ^ tableWidth)
    (hu : ∀ i < n, u i < 2 ^ tableWidth) : ∀ K ≤ tableWidth, ∀ A,
      bitLoop (digits (fun _ => 1) n) (digits u n) (digits x n) K A =
        A * 2 ^ K + digits (fun i => x i * (u i % 2 ^ K)) n
  | 0, _, A => by simp [bitLoop, Nat.mod_one, digits]
  | K + 1, hK, A => by
    have hK' : (1 : ℕ) <<< K < 2 ^ tableWidth := by
      rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right one_lt_two hK
    show bitLoop _ _ _ K (A <<< 1 +
      (digits x n &&& ((digits u n) >>> K &&& digits (fun _ => 1) n) * (2 ^ tableWidth - 1))) = _
    have hbit : (digits u n) >>> K &&& digits (fun _ => 1) n =
        digits (fun i => (u i).testBit K |>.toNat) n := by
      have h := digits_land hu (g := fun _ => 1 <<< K) fun i _ => hK'
      simp only [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow] at h
      have e : digits (fun _ => 1) n * 2 ^ K = digits (fun _ => 2 ^ K) n := by
        simp [digits_mul]
      rw [← digits_mul, ← e, ← Nat.shiftLeft_eq] at h
      have h' := congrArg (· >>> K) h
      simp only [Nat.shiftRight_and_distrib, Nat.shiftLeft_shiftRight] at h'
      rw [h', Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos K)]
    rw [hbit, digits_mul, digits_land hx (fun i _ => ?_), bitLoop_eq hx hu K (by omega)]
    · rw [add_mul, Nat.shiftLeft_eq, digits_mul, add_assoc, digits_add, pow_one, mul_assoc,
        ← pow_succ']
      refine congrArg (A * 2 ^ (K + 1) + ·) (digits_congr fun i hi => ?_)
      rw [Nat.mod_pow_succ, ← Nat.toNat_testBit, mul_add]
      cases (u i).testBit K <;>
        simp [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hx i hi), add_comm]
    · cases (u i).testBit K <;> simp

/-- **The placewise product.** -/
theorem mulTable_digits {p n : ℕ} {u x : ℕ → ℕ} (hp : 0 < p) (hp' : p ≤ 2 ^ 15)
    (hu : ∀ i < n, u i < p) (hx : ∀ i < n, x i < p) :
    mulTable p n (digits u n) (digits x n) = digits (fun i => u i * x i % p) n := by
  have hW : ∀ {y}, y < p → y < 2 ^ tableWidth := fun hy =>
    hy.trans_le (hp'.trans (by norm_num [tableWidth]))
  have hlog : p < 2 ^ (Nat.log2 p + 1) := Nat.lt_log2_self
  rw [mulTable, withLit_eq, withLit_eq, withLit_eq, ones_eq,
    bitLoop_eq (fun i hi => hW (hx i hi)) (fun i hi => hW (hu i hi)) _
      ((Nat.log2_lt hp.ne').2 (hp'.trans_lt (by norm_num [tableWidth]))) 0, zero_mul, zero_add,
    digits_congr fun i hi => show _ = u i * x i by
      rw [Nat.succ_eq_add_one, Nat.mod_eq_of_lt ((hu i hi).trans hlog), mul_comm],
    modTable_digits hp hp' fun i hi =>
      (Nat.mul_le_mul (hu i hi).le (hx i hi).le).trans (Nat.le_mul_of_pos_left _ (by norm_num))]

theorem upBelow_eq (l : ℕ) (g : ℕ → ℕ) (u q : ℕ) : ∀ n i T,
    upBelow l g q n (92 * i) (stepRes l u q i) (prefixRes l g u q i) T =
      T + (2 ^ tableWidth) ^ i * digits (fun j => prefixRes l g u q (i + j)) n
  | 0, _, _ => by simp [upBelow, digits]
  | n + 1, i, T => by
    show upBelow l g q n (92 * (i + 1)) (stepRes l u q (i + 1)) (prefixRes l g u q (i + 1))
      (T + prefixRes l g u q i <<< (92 * i)) = _
    rw [upBelow_eq l g u q n (i + 1), digits_succ, Nat.shiftLeft_eq, pow_mul, pow_succ, add_zero,
      mul_add, ← mul_assoc, add_assoc]
    simp only [show ∀ j, i + 1 + j = i + (j + 1) from fun j => by omega, tableWidth]
    ring

theorem upRounds_eq (l : ℕ) (g : ℕ → ℕ) (q r : ℕ) : ∀ m s v a T,
    upRounds l g q r m s v a T = upBelow l g q (4 * m + r) s v a T
  | 0, s, v, a, T => by rw [Nat.mul_zero, Nat.zero_add]; rfl
  | m + 1, s, v, a, T => by
    rw [show 4 * (m + 1) + r = 4 * m + r + 4 by ring]
    refine (upRounds_eq l g q r m _ _ _ _).trans ?_
    show _ = upBelow l g q (4 * m + r) (s + 92 + 92 + 92 + 92) _ _ _
    congr 1
    simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, pow_add]
    ring

/-- The table in increasing order. -/
theorem upTable_eq (l : ℕ) (g : ℕ → ℕ) (u q n : ℕ) :
    upTable l g u q n = digits (prefixRes l g u q) n := by
  rw [upTable, withLit_eq, withLit_eq, upRounds_eq, Nat.div_add_mod]
  refine (upBelow_eq l g u q n 0 0).trans ?_
  simp

/-- The table in decreasing order. -/
theorem prefixTable_eq_digits (l : ℕ) (g : ℕ → ℕ) (u q n : ℕ) :
    prefixTable l g u q n = digits (fun j => prefixRes l g u q (n - 1 - j)) n :=
  prefixTable_eq g u q n

/-- The product as a table of `a + b` places. -/
theorem digits_mul_digits (f g : ℕ → ℕ) (a b : ℕ) :
    digits f a * digits g b = digits
      (fun t => ∑ i ∈ range a, if i ≤ t ∧ t - i < b then f i * g (t - i) else 0) (a + b) := by
  simp only [digits]
  rw [sum_mul, sum_congr rfl fun t _ => sum_mul _ _ _, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [mul_sum, range_eq_Ico (a + b)]
  rw [← sum_Ico_consecutive _ (Nat.zero_le i) (show i ≤ a + b by omega),
    ← sum_Ico_consecutive _ (show i ≤ i + b by omega) (show i + b ≤ a + b by omega),
    sum_eq_zero (s := Ico 0 i), sum_eq_zero (s := Ico (i + b) (a + b)), zero_add, add_zero,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [if_pos ⟨Nat.le_add_right i j, by omega⟩, Nat.add_sub_cancel_left, pow_add]
    ring
  · intro t ht
    rw [mem_Ico] at ht
    rw [if_neg (by omega), zero_mul]
  · intro t ht
    rw [mem_Ico] at ht
    rw [if_neg (by omega), zero_mul]

/-- **The places of a product of two tables are the convolution.** -/
theorem place_digits_mul {f g : ℕ → ℕ} {a b M : ℕ} (hf : ∀ i < a, f i < M)
    (hg : ∀ j < b, g j < M) (hM : a * (M * M) ≤ 2 ^ tableWidth) (t : ℕ) :
    place t (digits f a * digits g b) =
      ∑ i ∈ range a, if i ≤ t ∧ t - i < b then f i * g (t - i) else 0 := by
  set c : ℕ → ℕ := fun t => ∑ i ∈ range a, if i ≤ t ∧ t - i < b then f i * g (t - i) else 0
  have hc : ∀ t, c t < 2 ^ tableWidth := by
    intro t
    rcases a.eq_zero_or_pos with rfl | ha
    · simp [c]
    refine (sum_lt_sum_of_nonempty (nonempty_range_iff.2 ha.ne') (g := fun _ => M * M) ?_).trans_le
      (by simpa using hM)
    intro i hi
    have hMp : 0 < M := (Nat.zero_le _).trans_lt (hf i (mem_range.1 hi))
    split_ifs with h
    · exact Nat.mul_lt_mul_of_lt_of_lt (hf i (mem_range.1 hi)) (hg _ h.2)
    · exact Nat.mul_pos hMp hMp
  rw [digits_mul_digits, place_digits fun t _ => hc t]
  split_ifs with ht
  · rfl
  · refine (sum_eq_zero fun i hi => ?_).symm
    rw [mem_range] at hi
    rw [if_neg (by omega)]

end VolumeConjecture.ModularityAux.TwistCheck
