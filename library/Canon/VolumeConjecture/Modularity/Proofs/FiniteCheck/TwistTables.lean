/-
Tables of residues in kernel arithmetic.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD

/-!
# Tables of residues

A table is one natural number with one digit of `2 ^ tableWidth` for each place, so that a
convolution is one product.  Everything is computed by recursors on natural numbers, for
`decide +kernel`, and read in any field in which the modulus vanishes.

## Main definitions

* `VolumeConjecture.ModularityAux.TwistCheck.place`, `prefixTable`, `packTable`: tables.
* `VolumeConjecture.ModularityAux.TwistCheck.minusConv`, `plusConv`: the two convolutions.
* `VolumeConjecture.ModularityAux.TwistCheck.powRec`: powers by squaring.

## Main results

* `VolumeConjecture.ModularityAux.TwistCheck.cast_minusConv`, `cast_plusConv`.
-/

open Finset

namespace VolumeConjecture.ModularityAux.TwistCheck

/-- The number of bits of a place: room for `c` products of two residues below `l` when
`c l ^ 2 ≤ 2 ^ 92`. -/
def tableWidth : ℕ := 92

/-- The digit at the place `i`. -/
def place (i T : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight T (Nat.mul 92 i)) 4951760157141521099596496895

theorem place_eq (i T : ℕ) : place i T = T / 2 ^ (tableWidth * i) % 2 ^ tableWidth := by
  show T >>> (tableWidth * i) &&& (2 ^ tableWidth - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- The value `k x`.  Read through the successor of `x`, so that the kernel computes `x` to a
literal once before it enters `k`: the tables below are read many times. -/
noncomputable def withLit (x : ℕ) (k : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (k x) (fun m _ => k m) (Nat.succ x)

theorem withLit_eq (x : ℕ) (k : ℕ → ℕ) : withLit x k = k x := rfl

/-- The places `f i % l`, `i < n`, shifted in below those of `T`. -/
noncomputable def packBelow (l : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (fun T => T)
    (fun i ih T => ih (Nat.add (Nat.shiftLeft T 92) (Nat.mod (f i) l))) n

/-- The same as `packBelow` at `4 m + r`, four places a round: a shift costs as much as the
table is long. -/
noncomputable def packRounds (l : ℕ) (f : ℕ → ℕ) (r m : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (packBelow l f r)
    (fun i ih T => (fun k => ih (Nat.add (Nat.shiftLeft T 368) (Nat.add (Nat.shiftLeft
      (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.mod (f (Nat.add k 3)) l) 92)
        (Nat.mod (f (Nat.add k 2)) l)) 92) (Nat.mod (f (Nat.add k 1)) l)) 92)
        (Nat.mod (f k) l)))) (Nat.add (Nat.mul 4 i) r)) m

/-- The table with the places `f i % l`, `i < n`. -/
noncomputable def packTable (l : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  withLit l fun l => withLit (n % 4) fun r => packRounds l f r (n / 4) 0

/-- The residue of `u q ^ i`. -/
def stepRes (l u q : ℕ) : ℕ → ℕ
  | 0 => u % l
  | i + 1 => stepRes l u q i * q % l

/-- The product of `g` at the residues of `u q ^ t`, `t < i`, modulo `l`. -/
def prefixRes (l : ℕ) (g : ℕ → ℕ) (u q : ℕ) : ℕ → ℕ
  | 0 => 1 % l
  | i + 1 => prefixRes l g u q i * g (stepRes l u q i) % l

/-- The products `prefixRes l g u q i`, `i < n`, shifted in below `T` from the last argument `v`
and product `acc`: both run along by one multiplication each. -/
noncomputable def prefixBelow (l : ℕ) (g : ℕ → ℕ) (q n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ T => T)
    (fun _ ih v acc T => ih (Nat.mod (Nat.mul v q) l) (Nat.mod (Nat.mul acc (g v)) l)
      (Nat.add (Nat.shiftLeft T 92) acc)) n

/-- The same as `prefixBelow` at `4 m + r`, four products a round: rounds cost more than
multiplications. -/
noncomputable def prefixRounds (l : ℕ) (g : ℕ → ℕ) (q r m : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (prefixBelow l g q r)
    (fun _ ih v₀ a₀ T => (fun v₁ a₁ => (fun v₂ a₂ => (fun v₃ a₃ =>
      ih (Nat.mod (Nat.mul v₃ q) l) (Nat.mod (Nat.mul a₃ (g v₃)) l)
        (Nat.add (Nat.shiftLeft T 368) (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft
          (Nat.add (Nat.shiftLeft a₀ 92) a₁) 92) a₂) 92) a₃)))
      (Nat.mod (Nat.mul v₂ q) l) (Nat.mod (Nat.mul a₂ (g v₂)) l))
      (Nat.mod (Nat.mul v₁ q) l) (Nat.mod (Nat.mul a₁ (g v₁)) l))
      (Nat.mod (Nat.mul v₀ q) l) (Nat.mod (Nat.mul a₀ (g v₀)) l)) m

/-- The table of `prefixRes l g u q i`, `i < n`, at the places `n - 1 - i`. -/
noncomputable def prefixTable (l : ℕ) (g : ℕ → ℕ) (u q n : ℕ) : ℕ :=
  withLit l fun l => withLit q fun q => prefixRounds l g q (n % 4) (n / 4) (u % l) (1 % l) 0

/-- The power modulo `l`, by squaring. -/
noncomputable def powRec (l b e : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % l)
    (fun _ ih b e => bif Nat.beq e 0 then 1 % l else
      Nat.mod (Nat.mul (bif Nat.beq (Nat.mod e 2) 0 then 1 else b)
        (ih (Nat.mod (Nat.mul b b) l) (Nat.div e 2))) l) 48 b e

/-- The sum of `f i`, `i < n`. -/
noncomputable def tableSum (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i T => Nat.add T (f i)) n

/-- The convolution of `f` on `[0, c)` with `g` on `[-c, c)`, kept with its argument moved by
`c`. -/
noncomputable def minusConv (c l : ℕ) (f g : ℕ → ℕ) : ℕ :=
  Nat.mul (packTable l f c) (packTable l g (2 * c))

/-- The correlation of `f` on `[0, c)` with `g` on `[0, 2c)`. -/
noncomputable def plusConv (c l : ℕ) (f g : ℕ → ℕ) : ℕ :=
  withLit (Nat.sub c 1) fun c₁ =>
    Nat.mul (packTable l (fun i => f (Nat.sub c₁ i)) c) (packTable l g (2 * c))

section Nat

variable {l : ℕ}

theorem pack_sum_eq (f : ℕ → ℕ) (n : ℕ) :
    packTable l f n = ∑ i ∈ range n, f i % l * (2 ^ tableWidth) ^ i := by
  have h : ∀ n T, packBelow l f n T =
      T * (2 ^ tableWidth) ^ n + ∑ i ∈ range n, f i % l * (2 ^ tableWidth) ^ i := fun n => by
    induction n with
    | zero => exact fun T => by simp [packBelow]
    | succ n ih =>
      intro T
      show packBelow l f n (T <<< tableWidth + f n % l) = _
      rw [ih, sum_range_succ, Nat.shiftLeft_eq, pow_succ]
      ring
  have hr : ∀ m r T, packRounds l f r m T = packBelow l f (4 * m + r) T := fun m => by
    induction m with
    | zero => exact fun r T => by rw [Nat.mul_zero, Nat.zero_add]; rfl
    | succ m ih =>
      intro r T
      rw [show 4 * (m + 1) + r = 4 * m + r + 4 by ring]
      refine (ih r _).trans (congrArg (packBelow l f (4 * m + r)) ?_)
      simp only [Nat.add_eq, Nat.mul_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq,
        show 368 = 92 * 4 from rfl, pow_mul]
      ring
  rw [packTable, withLit_eq, withLit_eq, hr, Nat.div_add_mod, h, zero_mul, zero_add]

/-- The places of a number written with places below the base. -/
theorem place_sum {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2 ^ tableWidth) (t : ℕ) :
    place t (∑ i ∈ range n, f i * (2 ^ tableWidth) ^ i) = if t < n then f t else 0 := by
  rw [place_eq, pow_mul]
  generalize 2 ^ tableWidth = B at *
  induction t generalizing f n with
  | zero =>
    rw [pow_zero, Nat.div_one]
    rcases n with _ | n
    · simp
    rw [sum_range_succ', pow_zero, mul_one, if_pos n.succ_pos,
      sum_congr rfl fun i _ => show f (i + 1) * B ^ (i + 1) = B * (f (i + 1) * B ^ i) by ring,
      ← mul_sum, Nat.mul_add_mod, Nat.mod_eq_of_lt (h 0 n.succ_pos)]
  | succ t ih =>
    rcases n with _ | n
    · simp
    have hB : 0 < B := (Nat.zero_le _).trans_lt (h 0 n.succ_pos)
    rw [pow_succ', ← Nat.div_div_eq_div_mul, sum_range_succ', pow_zero, mul_one,
      sum_congr rfl fun i _ => show f (i + 1) * B ^ (i + 1) = B * (f (i + 1) * B ^ i) by ring,
      ← mul_sum, Nat.mul_add_div hB, Nat.div_eq_of_lt (h 0 n.succ_pos), add_zero,
      ih fun i hi => h (i + 1) (by omega)]
    exact if_congr (by omega) rfl rfl

theorem prefixTable_eq (g : ℕ → ℕ) (u q n : ℕ) :
    prefixTable l g u q n =
      ∑ j ∈ range n, prefixRes l g u q (n - 1 - j) * (2 ^ tableWidth) ^ j := by
  have h : ∀ n i T : ℕ, prefixBelow l g q n (stepRes l u q i) (prefixRes l g u q i) T =
      T * (2 ^ tableWidth) ^ n +
        ∑ j ∈ range n, prefixRes l g u q (i + (n - 1 - j)) * (2 ^ tableWidth) ^ j := fun n => by
    induction n with
    | zero => exact fun i T => by simp [prefixBelow]
    | succ n ih =>
      intro i T
      show prefixBelow l g q n (stepRes l u q (i + 1)) (prefixRes l g u q (i + 1))
        (T <<< tableWidth + prefixRes l g u q i) = _
      rw [ih, sum_range_succ, Nat.shiftLeft_eq, pow_succ, show n + 1 - 1 - n = 0 by omega,
        add_zero, sum_congr rfl fun j hj => show
          prefixRes l g u q (i + 1 + (n - 1 - j)) * (2 ^ tableWidth) ^ j =
            prefixRes l g u q (i + (n + 1 - 1 - j)) * (2 ^ tableWidth) ^ j by
          rw [show i + 1 + (n - 1 - j) = i + (n + 1 - 1 - j) by
            rw [mem_range] at hj; omega]]
      ring
  have hr : ∀ r m v a T, prefixRounds l g q r m v a T = prefixBelow l g q (4 * m + r) v a T :=
    fun r m => by
      induction m with
      | zero => exact fun v a T => by rw [Nat.mul_zero, Nat.zero_add]; rfl
      | succ m ih =>
        intro v a T
        rw [show 4 * (m + 1) + r = 4 * m + r + 4 by ring]
        refine (ih _ _ _).trans (congrArg (prefixBelow l g q (4 * m + r) _ _) ?_)
        simp only [Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, show 368 = 92 * 4 from rfl,
          pow_mul]
        ring
  rw [prefixTable, withLit_eq, withLit_eq]
  refine (hr _ _ _ _ _).trans ?_
  rw [Nat.div_add_mod]
  refine (h n 0 0).trans ?_
  simp

theorem stepRes_lt (hl : 0 < l) (u q : ℕ) : ∀ i, stepRes l u q i < l
  | 0 => Nat.mod_lt _ hl
  | _ + 1 => Nat.mod_lt _ hl

theorem prefixRes_lt (hl : 0 < l) (g : ℕ → ℕ) (u q : ℕ) : ∀ i, prefixRes l g u q i < l
  | 0 => Nat.mod_lt _ hl
  | _ + 1 => Nat.mod_lt _ hl

theorem place_prefixTable (hl : 0 < l) (hlW : l ≤ 2 ^ tableWidth) {g : ℕ → ℕ} {u q n i : ℕ}
    (hi : i < n) : place (n - 1 - i) (prefixTable l g u q n) = prefixRes l g u q i := by
  rw [prefixTable_eq, place_sum (fun j _ => (prefixRes_lt hl g u q _).trans_le hlW),
    if_pos (by omega), show n - 1 - (n - 1 - i) = i by omega]

theorem tableSum_eq (f : ℕ → ℕ) (n : ℕ) : tableSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

/-- The places of a product of two tables. -/
theorem place_packTable_mul {f g : ℕ → ℕ} {a b : ℕ} (hl : 0 < l)
    (hM : a * (l * l) ≤ 2 ^ tableWidth) {t : ℕ} (ht : ∀ i < a, i ≤ t ∧ t - i < b) :
    place t (packTable l f a * packTable l g b) =
      ∑ i ∈ range a, f i % l * (g (t - i) % l) := by
  classical
  rcases a.eq_zero_or_pos with rfl | ha
  · simp [pack_sum_eq, place_eq]
  set s : ℕ → ℕ := fun t =>
    ∑ p ∈ (range a ×ˢ range b) with p.1 + p.2 = t, f p.1 % l * (g p.2 % l)
  have hs : ∀ t, s t < 2 ^ tableWidth := fun t => by
    refine lt_of_lt_of_le ?_ hM
    calc s t ≤ #({p ∈ range a ×ˢ range b | p.1 + p.2 = t}) • ((l - 1) * (l - 1)) :=
          sum_le_card_nsmul _ _ _ fun p _ => Nat.mul_le_mul
            (Nat.le_sub_one_of_lt (Nat.mod_lt _ hl)) (Nat.le_sub_one_of_lt (Nat.mod_lt _ hl))
      _ ≤ a * ((l - 1) * (l - 1)) := by
          rw [smul_eq_mul]
          refine Nat.mul_le_mul_right _ ((card_le_card_of_injOn Prod.fst (fun p hp => ?_)
            fun p hp q hq e => ?_).trans (card_range a).le)
          · exact (mem_product.1 (mem_filter.1 hp).1).1
          · simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
            exact Prod.ext e (by omega)
      _ < a * (l * l) := Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)) ha
  have e : packTable l f a * packTable l g b = ∑ t ∈ range (a + b), s t * (2 ^ tableWidth) ^ t := by
    rw [pack_sum_eq, pack_sum_eq, sum_mul_sum, ← sum_product',
      ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := range (a + b))
        (fun p hp => by rw [mem_product, mem_range, mem_range] at hp; rw [mem_range]; omega)]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← (mem_filter.1 hp).2, pow_add]
    ring
  rw [e, place_sum (fun t _ => hs t), if_pos (by have := ht (a - 1) (by omega); omega)]
  refine sum_nbij' Prod.fst (fun i => (i, t - i)) (fun p hp => ?_) (fun i hi => ?_)
    (fun p hp => ?_) (fun i _ => rfl) fun p hp => ?_
  · exact (mem_product.1 (mem_filter.1 hp).1).1
  · have := ht i (mem_range.1 hi)
    simp only [mem_filter, mem_product, mem_range] at hi ⊢
    omega
  · exact Prod.ext rfl (show t - p.1 = p.2 by have := (mem_filter.1 hp).2; omega)
  · have := (mem_filter.1 hp).2
    rw [show t - p.1 = p.2 by omega]

end Nat

section Cast

variable {F : Type*} [Field F] {l c : ℕ}

theorem cast_mod (hl0 : (l : F) = 0) (x : ℕ) : ((x % l : ℕ) : F) = x := by
  conv_rhs => rw [← Nat.mod_add_div x l]
  simp [hl0]

/-- A number prime to the modulus is not zero. -/
theorem cast_ne_zero_of_gcd (hl0 : (l : F) = 0) {x : ℕ} (h : Nat.gcd x l = 1) : (x : F) ≠ 0 :=
  fun hx => one_ne_zero (α := F) <| by
    have e := congrArg (Int.cast : ℤ → F) (Nat.gcd_eq_gcd_ab x l)
    simp [h, hx, hl0] at e

theorem cast_stepRes (hl0 : (l : F) = 0) (u q i : ℕ) :
    (stepRes l u q i : F) = (u : F) * (q : F) ^ i := by
  induction i with
  | zero => simp [stepRes, cast_mod hl0]
  | succ i ih => rw [stepRes, cast_mod hl0, Nat.cast_mul, ih, pow_succ, mul_assoc]

theorem cast_prefixRes (hl0 : (l : F) = 0) (g : ℕ → ℕ) (u q i : ℕ) :
    (prefixRes l g u q i : F) = ∏ t ∈ range i, (g (stepRes l u q t) : F) := by
  induction i with
  | zero => simp [prefixRes, cast_mod hl0]
  | succ i ih => rw [prefixRes, cast_mod hl0, Nat.cast_mul, ih, prod_range_succ]

theorem cast_powRec (hl0 : (l : F) = 0) (b e : ℕ) (he : e < 2 ^ 48) :
    (powRec l b e : F) = (b : F) ^ e := by
  have h : ∀ n b e : ℕ, e < 2 ^ n → ((Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % l)
      (fun _ ih b e => bif Nat.beq e 0 then 1 % l else
        Nat.mod (Nat.mul (bif Nat.beq (Nat.mod e 2) 0 then 1 else b)
          (ih (Nat.mod (Nat.mul b b) l) (Nat.div e 2))) l) n b e : ℕ) : F) = (b : F) ^ e := by
    intro n
    induction n with
    | zero =>
      intro b e he
      simp [show e = 0 by omega, cast_mod hl0]
    | succ n ih =>
      intro b e he
      show ((bif Nat.beq e 0 then _ else _ : ℕ) : F) = _
      rcases Nat.eq_zero_or_pos e with rfl | hpos
      · simp [cast_mod hl0]
      rw [show Nat.beq e 0 = false from Bool.eq_false_iff.2 fun h0 =>
        hpos.ne' (Nat.eq_of_beq_eq_true h0), cond_false]
      refine (cast_mod hl0 _).trans ((Nat.cast_mul _ _).trans ?_)
      rw [ih (Nat.mod (Nat.mul b b) l) (Nat.div e 2)
        (show e / 2 < 2 ^ n by rw [pow_succ] at he; omega)]
      change _ * (((b * b) % l : ℕ) : F) ^ (e / 2) = _
      rw [cast_mod hl0, Nat.cast_mul, ← pow_two, ← pow_mul]
      conv_rhs => rw [← Nat.mod_add_div e 2, pow_add]
      congr 1
      show ((bif Nat.beq (e % 2) 0 then 1 else b : ℕ) : F) = _
      rcases Nat.mod_two_eq_zero_or_one e with h2 | h2 <;> rw [h2]
      · exact Nat.cast_one.trans (pow_zero _).symm
      · exact (pow_one _).symm
  exact h 48 b e he

theorem cast_place_prefixTable (hl0 : (l : F) = 0) (hl : 0 < l) (hlW : l ≤ 2 ^ tableWidth)
    (g : ℕ → ℕ) (u q : ℕ) {n i : ℕ} (hi : i < n) :
    (place (n - 1 - i) (prefixTable l g u q n) : F) =
      ∏ t ∈ range i, (g (stepRes l u q t) : F) := by
  rw [place_prefixTable hl hlW hi, cast_prefixRes hl0]

/-- The value of the first convolution at `x`. -/
theorem cast_minusConv (hl0 : (l : F) = 0) (hl : 0 < l) (hM : c * (l * l) ≤ 2 ^ tableWidth)
    (f g : ℕ → ℕ) {x : ℕ} (hx : x < c) :
    (place (x + c) (minusConv c l f g) : F) = ∑ y ∈ range c, (f y : F) * g (x + c - y) := by
  show (place (x + c) (packTable l f c * packTable l g (2 * c)) : F) = _
  rw [place_packTable_mul hl hM (fun i hi => ⟨by omega, by omega⟩)]
  simp [cast_mod hl0]

/-- The value of the second convolution at `x`. -/
theorem cast_plusConv (hl0 : (l : F) = 0) (hl : 0 < l) (hM : c * (l * l) ≤ 2 ^ tableWidth)
    (f g : ℕ → ℕ) {x : ℕ} (hx : x < c) :
    (place (x + (c - 1)) (plusConv c l f g) : F) = ∑ y ∈ range c, (f y : F) * g (x + y) := by
  show (place (x + (c - 1))
    (packTable l (fun i => f (c - 1 - i)) c * packTable l g (2 * c)) : F) = _
  rw [place_packTable_mul hl hM (fun i hi => ⟨by omega, by omega⟩),
    ← sum_range_reflect (fun y => (f y : F) * g (x + y))]
  simp only [Nat.cast_sum, Nat.cast_mul, cast_mod hl0]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show x + (c - 1) - i = x + (c - 1 - i) by omega]

theorem cast_tableSum (hl0 : (l : F) = 0) (f : ℕ → ℕ) (n : ℕ) :
    (tableSum (fun i => Nat.mod (f i) l) n : F) = ∑ i ∈ range n, (f i : F) := by
  simp [tableSum_eq, show ∀ x, Nat.mod x l = x % l from fun _ => rfl, cast_mod hl0]

end Cast

end VolumeConjecture.ModularityAux.TwistCheck
