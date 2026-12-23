import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Check

/-!
# Checking lists of table moves fast in the kernel

`Canon.GluedTetrahedra.checkMoves` changes every entry of the table at every move.  Here a table
is a pair of numbers, with the entries and the masks in lanes of 24 bits, so that the kernel
changes all lanes by a few operations on these numbers.  The lanes that point into the moved
tetrahedra are found from the moved tetrahedra and computed one by one; a bit mask checks that
there are no others.  Maps of corners are handled through their codes and the rules of the moves
through tables of codes.  Everything that the kernel runs is written with recursors and the
primitive operations on numbers, which it reduces fastest.  A check of this kind implies the
slower one.

## Main definitions

* `VolumeConjecture.Expansion.TableKernel.check`: the check on packed tables.

## Main results

* `VolumeConjecture.Expansion.TableKernel.checkMoves_of_check`
-/

noncomputable section

namespace VolumeConjecture.Expansion.TableKernel

open Canon Canon.GluedTetrahedra

/-- Pass on an evaluated number, by the recursor. -/
def force {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n

theorem force_eq {α : Type*} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

/-! ### Lists by recursors -/

/-- The concatenation, by the recursor. -/
def cat (L M : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) M (fun a _ r => a :: r) L

/-- The images, by the recursor. -/
def mapNat (f : ℕ → ℕ) (L : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ r => f a :: r) L

/-- The numbers from `a` on, `m` of them. -/
def upTo (a m : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ r a => a :: r (Nat.succ a)) m a

/-- An entry of a list of numbers, zero beyond its end. -/
def look (L : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ r i => Nat.rec (motive := fun _ => ℕ) a (fun j _ => r j) i) L

theorem cat_eq (L M : List ℕ) : cat L M = L ++ M := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg (a :: ·) ih

theorem mapNat_eq (f : ℕ → ℕ) (L : List ℕ) : mapNat f L = L.map f := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg (f a :: ·) ih

theorem mem_upTo {m : ℕ} : ∀ {a p : ℕ}, p ∈ upTo a m ↔ a ≤ p ∧ p < a + m := by
  induction m with
  | zero => intro a p; simp [upTo]
  | succ m ih =>
    intro a p
    rw [show upTo a (m + 1) = a :: upTo (a + 1) m from rfl, List.mem_cons, ih]
    omega

/-! ### Lanes of 24 bits -/

/-- The lane at a position. -/
def lane (X p : ℕ) : ℕ := Nat.mod (Nat.shiftRight X (Nat.mul 24 p)) 16777216

/-- The number with ones in the first lanes. -/
def ones (N : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 24 N)) 1) 16777215

/-- One lane replaced. -/
def put (X p v : ℕ) : ℕ := Nat.xor X (Nat.shiftLeft (Nat.xor (lane X p) v) (Nat.mul 24 p))

/-- Replace lanes by values below `2²²` and continue. -/
def patch (f : ℕ → ℕ) (L : List ℕ) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun X k => k X)
    (fun p _ r X k => force (f p) fun v => Bool.rec (motive := fun _ => Bool) false
      (force (put X p v) fun Y => r Y k) (Nat.ble v 4194303)) L

/-- The number with ones in the listed lanes. -/
def onesAt (L : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ r => Nat.lor (Nat.shiftLeft 1 (Nat.mul 24 p)) r) L

/-- The marked lanes are among the listed ones. -/
def covers (mark : ℕ) (L : List ℕ) : Bool :=
  force (onesAt L) fun o => Nat.beq (Nat.lor mark o) o

/-- The first lanes are below `2²²`. -/
def isBounded (N X : ℕ) : Bool := Nat.beq (Nat.land X (Nat.mul 12582912 (ones N))) 0

/-- Marks of the lanes that point to tetrahedra from `s` on. -/
def markFrom (N X s : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land (Nat.add X (Nat.mul (Nat.sub 8388608 (Nat.mul 256 s)) (ones N)))
    (Nat.mul 8388608 (ones N))) 23

/-- Marks of the lanes that point to the tetrahedra from `a` to below `b`. -/
def markIn (N X a b : ℕ) : ℕ := Nat.xor (markFrom N X a) (markFrom N X b)

/-- The lanes moved from a block of `s` to one of `t` tetrahedra. -/
def shiftLanes (N X s t : ℕ) : ℕ :=
  (X + (2 ^ 23 + 256 * t - 256 * s) * ones N) &&& (2 ^ 23 - 1) * ones N

theorem lane_def (X p : ℕ) : lane X p = (X >>> (24 * p)) % 2 ^ 24 := rfl

theorem ones_def (N : ℕ) : ones N = (2 ^ (24 * N) - 1) / (2 ^ 24 - 1) := rfl

theorem put_def (X p v : ℕ) : put X p v = X ^^^ ((lane X p ^^^ v) <<< (24 * p)) := rfl

theorem isBounded_def (N X : ℕ) :
    isBounded N X = Nat.beq (X &&& 3 * 2 ^ 22 * ones N) 0 := rfl

theorem markFrom_def (N X s : ℕ) : markFrom N X s =
    ((X + (2 ^ 23 - 256 * s) * ones N) &&& 2 ^ 23 * ones N) >>> 23 := rfl

theorem markIn_def (N X a b : ℕ) : markIn N X a b = markFrom N X a ^^^ markFrom N X b := rfl

theorem testBit_lane (X p i : ℕ) :
    (lane X p).testBit i = (decide (i < 24) && X.testBit (24 * p + i)) := by
  rw [lane_def, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem lane_lt (X p : ℕ) : lane X p < 2 ^ 24 := Nat.mod_lt _ (by positivity)

theorem lane_succ (X p : ℕ) : lane X (p + 1) = lane (X / 2 ^ 24) p := by
  rw [lane_def, lane_def, show 24 * (p + 1) = 24 + 24 * p by ring, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow X 24]

theorem ones_succ (N : ℕ) : ones (N + 1) = 1 + 2 ^ 24 * ones N := by
  have h : ∀ N, ∃ k, 2 ^ (24 * N) = (2 ^ 24 - 1) * k + 1 := by
    intro N
    induction N with
    | zero => exact ⟨0, rfl⟩
    | succ N ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨1 + 2 ^ 24 * k, ?_⟩
      rw [show 24 * (N + 1) = 24 + 24 * N by ring, pow_add, hk]
      ring
  obtain ⟨k, hk⟩ := h N
  rw [ones_def, ones_def, show 24 * (N + 1) = 24 + 24 * N by ring, pow_add, hk]
  omega

theorem lane_mul_ones {c N p : ℕ} (hc : c < 2 ^ 24) (hp : p < N) :
    lane (c * ones N) p = c := by
  induction p generalizing N with
  | zero =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [lane_def, ones_succ, Nat.mul_zero, Nat.shiftRight_zero, mul_add, mul_left_comm,
      Nat.add_mul_mod_self_left, mul_one, Nat.mod_eq_of_lt hc]
  | succ p ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [lane_succ, ones_succ, mul_add, mul_left_comm, mul_one,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add,
      ih (by omega)]

theorem lane_add_ones {c N : ℕ} : ∀ {p X : ℕ}, p < N → (∀ q ≤ p, lane X q + c < 2 ^ 24) →
    lane (X + c * ones N) p = lane X p + c := by
  intro p
  induction p generalizing N with
  | zero =>
    intro X hp h
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h0 := h 0 le_rfl
    simp only [lane_def, Nat.mul_zero, Nat.shiftRight_zero, ones_succ] at h0 ⊢
    rw [mul_add, mul_left_comm, mul_one, ← add_assoc, Nat.add_mul_mod_self_left]
    omega
  | succ p ih =>
    intro X hp h
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h0 := h 0 (Nat.zero_le _)
    simp only [lane_def, Nat.mul_zero, Nat.shiftRight_zero] at h0
    have hdiv : (X + c * ones (M + 1)) / 2 ^ 24 = X / 2 ^ 24 + c * ones M := by
      rw [ones_succ, mul_add, mul_left_comm, mul_one, ← add_assoc,
        Nat.add_mul_div_left _ _ (by positivity)]
      omega
    rw [lane_succ, hdiv, lane_succ,
      ih (by omega) fun q hq => by rw [← lane_succ]; exact h (q + 1) (by omega)]

theorem lane_land (X Y p : ℕ) : lane (X &&& Y) p = lane X p &&& lane Y p := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [testBit_lane, Nat.testBit_and]
  cases decide (i < 24) <;> simp

theorem lane_put {X p v : ℕ} (hv : v < 2 ^ 24) (q : ℕ) :
    lane (put X p v) q = if q = p then v else lane X q := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hd : ∀ j, 24 ≤ j → (lane X p ^^^ v).testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow ((Nat.xor_lt_two_pow (lane_lt X p) hv).trans_le
      (Nat.pow_le_pow_right (by norm_num) hj))
  rw [testBit_lane, put_def, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hi : i < 24
  · split_ifs with h
    · subst h
      simp [hi, Nat.testBit_xor, testBit_lane, Nat.mul_comm]
    · rw [testBit_lane]
      by_cases hle : 24 * p ≤ 24 * q + i
      · rw [hd _ (show 24 ≤ 24 * q + i - 24 * p by omega)]
        simp [hi]
      · simp [hi, hle]
  · split_ifs with h
    · simp [hi, Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by norm_num)
        (by omega : 24 ≤ i)))]
    · simp [hi, testBit_lane]

theorem lane_patch {f : ℕ → ℕ} : ∀ {L : List ℕ} {X : ℕ} {k : ℕ → Bool}, patch f L X k = true →
    ∃ Y, k Y = true ∧ ∀ q, lane Y q = if q ∈ L then f q else lane X q
  | [], X, k, h => ⟨X, h, fun q => by simp⟩
  | p :: L, X, k, h => by
    change (force (f p) fun v => Bool.rec (motive := fun _ => Bool) false
      (force (put X p v) fun Y => patch f L Y k) (Nat.ble v 4194303)) = true at h
    simp only [force_eq] at h
    cases hb : Nat.ble (f p) 4194303 with
    | false => rw [hb] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hb] at h
      obtain ⟨Y, hY, hq⟩ := lane_patch h
      refine ⟨Y, hY, fun q => ?_⟩
      rw [hq, lane_put (by rw [Nat.ble_eq] at hb; omega)]
      by_cases hp : q = p <;> simp [hp]

theorem testBit_onesAt {p : ℕ} : ∀ {L : List ℕ}, (onesAt L).testBit (24 * p) = true → p ∈ L
  | [], h => by simp [onesAt] at h
  | a :: L, h => by
    change (1 <<< (24 * a) ||| onesAt L).testBit (24 * p) = true at h
    rw [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · simp [show a = p by omega]
    · exact List.mem_cons_of_mem _ (testBit_onesAt h)

theorem mem_of_covers {mark p : ℕ} {L : List ℕ} (h : covers mark L = true)
    (hm : mark.testBit (24 * p) = true) : p ∈ L := by
  refine testBit_onesAt ?_
  rw [covers, force_eq] at h
  rw [← Nat.eq_of_beq_eq_true h, show Nat.lor mark (onesAt L) = mark ||| onesAt L from rfl,
    Nat.testBit_or, hm, Bool.true_or]

theorem lane_lt_of_isBounded {N X p : ℕ} (h : isBounded N X = true) (hp : p < N) :
    lane X p < 2 ^ 22 := by
  rw [isBounded_def] at h
  have h0 := congrArg (lane · p) (Nat.eq_of_beq_eq_true h)
  simp only [lane_land, lane_mul_ones (show 3 * 2 ^ 22 < 2 ^ 24 by norm_num) hp] at h0
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  by_cases hi24 : i < 24
  · have hb := congrArg (fun x => Nat.testBit x i) h0
    obtain rfl | rfl : i = 22 ∨ i = 23 := by omega
    all_goals
      rw [show lane 0 p = 0 by simp [lane_def], Nat.testBit_and, Nat.zero_testBit] at hb
    · rwa [show (3 * 2 ^ 22 : ℕ).testBit 22 = true by
        norm_num [Nat.testBit_eq_decide_div_mod_eq], Bool.and_true] at hb
    · rwa [show (3 * 2 ^ 22 : ℕ).testBit 23 = true by
        norm_num [Nat.testBit_eq_decide_div_mod_eq], Bool.and_true] at hb
  · simp [testBit_lane, hi24]

theorem testBit_markFrom {N X s p : ℕ} (h : isBounded N X = true) (hs : s ≤ 8192) (hp : p < N) :
    (markFrom N X s).testBit (24 * p) = decide (s ≤ lane X p / 256) := by
  have hl := lane_lt_of_isBounded h hp
  have hY : lane (X + (2 ^ 23 - 256 * s) * ones N) p = lane X p + (2 ^ 23 - 256 * s) :=
    lane_add_ones hp fun q hq => by
      have := lane_lt_of_isBounded h (show q < N by omega)
      omega
  have hG : lane (2 ^ 23 * ones N) p = 2 ^ 23 := lane_mul_ones (by norm_num) hp
  have e : ∀ Z, Z.testBit (23 + 24 * p) = (lane Z p).testBit 23 := fun Z => by
    rw [testBit_lane, Nat.add_comm]
    simp
  rw [markFrom_def, Nat.testBit_shiftRight, Nat.testBit_and, e, e, hY, hG, Nat.testBit_two_pow_self,
    Bool.and_true, Nat.testBit_eq_decide_div_mod_eq]
  refine decide_eq_decide.2 ?_
  omega

theorem testBit_markIn {N X a b p : ℕ} (h : isBounded N X = true) (hab : a ≤ b) (hb : b ≤ 8192)
    (hp : p < N) (h1 : a ≤ lane X p / 256) (h2 : lane X p / 256 < b) :
    (markIn N X a b).testBit (24 * p) = true := by
  rw [markIn_def, Nat.testBit_xor, testBit_markFrom h (hab.trans hb) hp, testBit_markFrom h hb hp]
  simp [h1, show ¬b ≤ lane X p / 256 by omega]

theorem lane_shiftLanes {N X s t p : ℕ} (h : isBounded N X = true) (hs : s ≤ 8192) (ht : t ≤ 8192)
    (hp : p < N) (hu : s ≤ lane X p / 256) :
    lane (shiftLanes N X s t) p = lane X p - 256 * s + 256 * t := by
  have hl := lane_lt_of_isBounded h hp
  rw [shiftLanes, lane_land, lane_mul_ones (by norm_num) hp, lane_add_ones hp fun q hq => by
    have := lane_lt_of_isBounded h (show q < N by omega)
    omega, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem lane_shiftRight (X s p : ℕ) : lane (X >>> (24 * s)) p = lane X (p + s) := by
  rw [lane_def, lane_def, ← Nat.shiftRight_add, ← Nat.mul_add, Nat.add_comm s p]

theorem lane_shiftLeft {X t p : ℕ} (h : t ≤ p) : lane (X <<< (24 * t)) p = lane X (p - t) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_lane, testBit_lane, Nat.testBit_shiftLeft,
    show 24 * (p - t) + i = 24 * p + i - 24 * t by omega]
  simp [show 24 * t ≤ 24 * p + i by omega]

/-! ### Maps of corners by their codes -/

/-- The image of a corner under the map with a code. -/
def digit (f a : ℕ) : ℕ := Nat.mod (Nat.shiftRight f (Nat.mul 2 a)) 4

/-- The code of a composition. -/
def comp (p q : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (digit p (digit q 0)) (Nat.mul 4 (digit p (digit q 1))))
    (Nat.mul 16 (digit p (digit q 2)))) (Nat.mul 64 (digit p (digit q 3)))

/-- The corner sent to `b` by the map with a code. -/
def invAt (c b : ℕ) : ℕ :=
  bif Nat.beq (digit c 0) b then 0 else bif Nat.beq (digit c 1) b then 1
  else bif Nat.beq (digit c 2) b then 2 else 3

/-- The code of the inverse of the map with a code. -/
def invCode (c : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (invAt c 0) (Nat.mul 4 (invAt c 1))) (Nat.mul 16 (invAt c 2)))
    (Nat.mul 64 (invAt c 3))

/-- The weight `w` if the bit `a` of `m` is set. -/
def bitTo (m a w : ℕ) : ℕ := Nat.mul w (Nat.mod (Nat.shiftRight m a) 2)

theorem digit_eq (f : ℕ) (a : Fin 4) : digit f a = (permOf f a : ℕ) := by
  show (f >>> (2 * (a : ℕ))) % 4 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

theorem add_def (x y : ℕ) : Nat.add x y = x + y := rfl

theorem mul_def (x y : ℕ) : Nat.mul x y = x * y := rfl

theorem div_def (x y : ℕ) : Nat.div x y = x / y := rfl

theorem mod_def (x y : ℕ) : Nat.mod x y = x % y := rfl

theorem comp_eq (p q : ℕ) : comp p q = encode (permOf p ∘ permOf q) := by
  simp only [comp, encode, Function.comp_apply, ← digit_eq]
  rfl

theorem encode_lt (f : Fin 4 → Fin 4) : encode f < 256 := by
  have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; have := (f 3).isLt
  unfold encode
  omega

theorem entry_div (u : ℕ) (f : Fin 4 → Fin 4) : entry u f / 256 = u := by
  have := encode_lt f
  unfold entry
  omega

theorem entry_mod (u : ℕ) (f : Fin 4 → Fin 4) : permOf (entry u f % 256) = f := by
  have := encode_lt f
  rw [show entry u f % 256 = encode f by unfold entry; omega, permOf_encode]

theorem invAt_eq (c : ℕ) (b : Fin 4) : invAt c b = (invOf (permOf c) b : ℕ) := by
  have h0 : digit c 0 = (permOf c 0 : ℕ) := digit_eq c 0
  have h1 : digit c 1 = (permOf c 1 : ℕ) := digit_eq c 1
  have h2 : digit c 2 = (permOf c 2 : ℕ) := digit_eq c 2
  simp only [invAt, invOf, Bool.cond_eq_ite, Nat.beq_eq, h0, h1, h2, Fin.ext_iff]
  split_ifs <;> rfl

theorem permOf_invCode (c : ℕ) : permOf (invCode c) = invOf (permOf c) := by
  rw [show invCode c = encode (invOf (permOf c)) by
    simp only [invCode, encode, ← invAt_eq]; rfl, permOf_encode]

theorem comp_eq_id {p q : ℕ} (h : comp p q = 228) (b : Fin 4) : permOf p (permOf q b) = b := by
  have e := congrArg permOf ((comp_eq p q).symm.trans (h.trans (show 228 = encode id from rfl)))
  rw [permOf_encode, permOf_encode] at e
  exact congrFun e b

theorem bitTo_eq (m a w : ℕ) : bitTo m a w = if m.testBit a then w else 0 := by
  show w * ((m >>> a) % 2) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ a) with h | h <;> simp [h]

/-! ### The rules by codes -/

/-- A rule as tables: entry by entry the code of the old face, the code of the new face, the inner
entry, and two sources of each ideal corner; one more than the code, and zero if there is none. -/
structure BlockCode where
  /-- The old faces of the outer new ones. -/
  pull : List ℕ
  /-- The new faces of the outer old ones. -/
  back : List ℕ
  /-- The entries of the inner new faces. -/
  inner : List ℕ
  /-- First sources of the ideal corners. -/
  source : List ℕ
  /-- Second sources of the ideal corners. -/
  source' : List ℕ

/-- The code of a corresponding face. -/
def faceCode (r : Option (ℕ × (Fin 4 → Fin 4))) : ℕ :=
  (r.map fun x => entry x.1 x.2 + 1).getD 0

/-- The bit with a source, at a weight. -/
def bitSrc (M e w : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun e' _ => bitTo (lane M (Nat.div e' 4)) (Nat.mod e' 4) w) e

/-- The ideal corners of a new tetrahedron from one table of sources. -/
def bitsOf (M : ℕ) (L : List ℕ) (q : ℕ) : ℕ :=
  force (Nat.mul 4 q) fun r => Nat.add (bitSrc M (look L r) 1)
    (Nat.add (bitSrc M (look L (Nat.add r 1)) 2)
      (Nat.add (bitSrc M (look L (Nat.add r 2)) 4) (bitSrc M (look L (Nat.add r 3)) 8)))

/-- The ideal corners of a new tetrahedron. -/
def idealOf (C : BlockCode) (M q : ℕ) : ℕ :=
  Nat.lor (bitsOf M C.source q) (bitsOf M C.source' q)

theorem look_eq : ∀ (L : List ℕ) (i : ℕ), look L i = L.getD i 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: L, i + 1 => look_eq L i

theorem bitSrc_eq (M e w : ℕ) : bitSrc M e w =
    if e = 0 then 0 else if (lane M ((e - 1) / 4)).testBit ((e - 1) % 4) then w else 0 := by
  cases e with
  | zero => rfl
  | succ e => exact bitTo_eq _ _ _

/-- The tables are those of a rule. -/
structure BlockCode.IsCodeOf (C : BlockCode) (K : Block) : Prop where
  /-- The old faces agree. -/
  pull_eq : ∀ n < K.newSize, ∀ b : Fin 4, look C.pull (4 * n + b) = faceCode (K.pull n b)
  /-- The old faces are in the block. -/
  pull_lt : ∀ n < K.newSize, ∀ b : Fin 4, ∀ x ∈ K.pull n b, x.1 < K.oldSize
  /-- The new faces agree. -/
  back_eq : ∀ s < K.oldSize, ∀ c : Fin 4, look C.back (4 * s + c) = faceCode (K.back s c)
  /-- The inner entries agree. -/
  inner_eq : ∀ n < K.newSize, ∀ b : Fin 4, look C.inner (4 * n + b) = K.inner n b
  /-- The ideal corners agree. -/
  ideal_eq : ∀ (A : Table) (M : ℕ),
    (∀ i < K.oldSize, (A.getD i default).ideal = lane M i) →
      ∀ q < K.newSize, idealOf C M q = K.ideal A q

/-- The tables of starring. -/
def starCode : BlockCode where
  pull := [229, 0, 0, 0, 0, 229, 0, 0, 0, 0, 229, 0, 0, 0, 0, 229]
  back := [229, 485, 741, 997]
  inner := [228, 481, 710, 807, 225, 484, 728, 876, 198, 472, 740, 948, 39, 364, 692, 996]
  source := [0, 2, 3, 4, 1, 0, 3, 4, 1, 2, 0, 4, 1, 2, 3, 0]
  source' := []

/-- The tables of undoing a starring. -/
def unstarCode : BlockCode where
  pull := [229, 485, 741, 997]
  back := [229, 0, 0, 0, 0, 229, 0, 0, 0, 0, 229, 0, 0, 0, 0, 229]
  inner := [0, 0, 0, 0]
  source := [5, 2, 3, 4]
  source' := []

/-- The tables of cutting two into three. -/
def twoThreeCode : BlockCode where
  pull := [229, 0, 0, 296, 0, 229, 0, 365, 0, 0, 229, 437]
  back := [229, 485, 741, 0, 40, 365, 693, 0]
  inner := [228, 481, 710, 807, 225, 484, 728, 876, 198, 472, 740, 948]
  source := [8, 2, 3, 4, 1, 8, 3, 4, 1, 2, 8, 4]
  source' := [0, 6, 7, 0, 5, 0, 7, 0, 5, 6, 0, 0]

/-- The tables of undoing such a cut. -/
def threeTwoCode : BlockCode where
  pull := [229, 485, 741, 0, 40, 365, 693, 0]
  back := [229, 0, 0, 296, 0, 229, 0, 365, 0, 0, 229, 437]
  inner := [484, 484, 484, 484, 228, 228, 228, 228]
  source := [5, 2, 3, 4, 5, 2, 3, 1]
  source' := []

theorem isCodeOf_starCode : starCode.IsCodeOf starBlock := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun A M h q hq => ?_⟩
  simp only [List.getD_eq_getElem?_getD] at h
  change q < 4 at hq
  interval_cases q <;>
    simp [idealOf, bitsOf, force_eq, bitSrc_eq, look_eq, starCode, starBlock, isIdeal,
      cornerIndex, h 0 Nat.zero_lt_one]

theorem isCodeOf_unstarCode : unstarCode.IsCodeOf unstarBlock := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun A M h q hq => ?_⟩
  simp only [List.getD_eq_getElem?_getD] at h
  change q < 1 at hq
  interval_cases q
  simp [idealOf, bitsOf, force_eq, bitSrc_eq, look_eq, unstarCode, unstarBlock, isIdeal,
      h 0 (show 0 < 4 by norm_num), h 1 (show 1 < 4 by norm_num)]

theorem isCodeOf_twoThreeCode : twoThreeCode.IsCodeOf twoThreeBlock := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun A M h q hq => ?_⟩
  simp only [List.getD_eq_getElem?_getD] at h
  change q < 3 at hq
  have h0 := h 0 (show 0 < 2 by norm_num)
  have h1 := h 1 (show 1 < 2 by norm_num)
  interval_cases q <;>
    simp [idealOf, bitsOf, force_eq, bitSrc_eq, look_eq, twoThreeCode, twoThreeBlock, isIdeal,
      cornerIndex, h0, h1] <;>
    (generalize lane M 0 = x; generalize lane M 1 = y;
      rcases Nat.mod_two_eq_zero_or_one x with e | e <;>
      rcases Nat.mod_two_eq_zero_or_one y with e' | e' <;>
      cases x.testBit 1 <;> cases x.testBit 2 <;> cases x.testBit 3 <;>
      cases y.testBit 1 <;> cases y.testBit 2 <;> cases y.testBit 3 <;> simp [e, e'])

theorem isCodeOf_threeTwoCode : threeTwoCode.IsCodeOf threeTwoBlock := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun A M h q hq => ?_⟩
  simp only [List.getD_eq_getElem?_getD] at h
  change q < 2 at hq
  interval_cases q <;>
    simp [idealOf, bitsOf, force_eq, bitSrc_eq, look_eq, threeTwoCode, threeTwoBlock, isIdeal,
      h 0 (show 0 < 3 by norm_num), h 1 (show 1 < 3 by norm_num)]

/-- The code of the new face that corresponds to an old one; faces after the block move along. -/
def backPos (s t : ℕ) (C : BlockCode) (u c : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ)
    (force (look C.back (Nat.add (Nat.mul 4 u) c)) fun e =>
      Nat.rec (motive := fun _ => ℕ) 228 (fun e' _ => e') e)
    (Nat.add (Nat.mul (Nat.add (Nat.sub u s) t) 256) 228) (Nat.ble s u)

/-- The entry of a face after the block, by codes. -/
def shiftCode (s t : ℕ) (C : BlockCode) (z b : ℕ) : ℕ :=
  force (Nat.mod z 256) fun f => force (backPos s t C (Nat.div z 256) (digit f b)) fun r =>
    Nat.add (Nat.mul (Nat.div r 256) 256) (comp (Nat.mod r 256) f)

/-- The entry of a face of the new block, by codes. -/
def newCode (s t : ℕ) (C : BlockCode) (F q : ℕ) : ℕ :=
  force (look C.pull q) fun e => Nat.rec (motive := fun _ => ℕ) (look C.inner q) (fun e' _ =>
    force (Nat.mod e' 256) fun p => force (digit p (Nat.mod q 4)) fun a =>
    force (lane F (Nat.add (Nat.mul 4 (Nat.div e' 256)) a)) fun z =>
    force (Nat.mod z 256) fun f => force (backPos s t C (Nat.div z 256) (digit f a)) fun r =>
      Nat.add (Nat.mul (Nat.div r 256) 256) (comp (comp (Nat.mod r 256) f) p)) e

theorem backPos_eq {K : Block} {C : BlockCode} (hC : C.IsCodeOf K) (u : ℕ) (c : Fin 4) :
    backPos K.oldSize K.newSize C u c =
      entry ((K.backFace u c).getD (0, id)).1 ((K.backFace u c).getD (0, id)).2 := by
  unfold backPos Block.backFace
  by_cases hu : u < K.oldSize
  · rw [if_pos hu, show Nat.ble K.oldSize u = false by simp [← Bool.not_eq_true]; omega]
    simp only [force_eq, show Nat.add (Nat.mul 4 u) (c : ℕ) = 4 * u + c from rfl, hC.back_eq u hu c]
    cases K.back u c <;> rfl
  · rw [if_neg hu, show Nat.ble K.oldSize u = true by simp; omega]
    rfl

theorem shiftCode_eq {K : Block} {C : BlockCode} (hC : C.IsCodeOf K) (z : ℕ) (b : Fin 4) :
    shiftCode K.oldSize K.newSize C z b = K.shiftEntry z b := by
  rw [shiftCode, force_eq, force_eq, mod_def, div_def, digit_eq, backPos_eq hC, add_def, mul_def,
    div_def, mod_def, comp_eq, entry_div, entry_mod]
  rfl

theorem newCode_eq {K : Block} {C : BlockCode} (hC : C.IsCodeOf K) {A : Table} {F q : ℕ}
    (hA : ∀ i < K.oldSize, ∀ a : Fin 4, (A.getD i default).face a = lane F (4 * i + a))
    (hq : q < 4 * K.newSize) :
    newCode K.oldSize K.newSize C F q = K.newEntry A (q / 4) (Fin.ofNat 4 q) := by
  have hn : q / 4 < K.newSize := by omega
  set b := Fin.ofNat 4 q with hb
  have hq4 : q % 4 = (b : ℕ) := by simp [hb]
  have hdec : q = 4 * (q / 4) + b := by omega
  rw [Block.newEntry, Block.pullFace, if_pos hn, newCode, force_eq]
  have hp := hC.pull_eq (q / 4) hn b
  rw [← hdec] at hp
  rw [hp]
  rcases hr : K.pull (q / 4) b with - | ⟨s, p⟩
  · have hi := hC.inner_eq (q / 4) hn b
    rw [← hdec] at hi
    exact hi
  · have hs : s < K.oldSize := hC.pull_lt (q / 4) hn b (s, p) hr
    simp only [faceCode, Option.map_some, Option.getD_some, force_eq, hq4,
      mod_def, div_def, add_def, mul_def, digit_eq, entry_div, entry_mod,
      ← hA s hs, backPos_eq hC, comp_eq, permOf_encode, Block.remap, target, across]
    rfl

/-! ### Packed tables -/

/-- The cell at a position of a packed table. -/
def cellAt (F M i : ℕ) : Cell :=
  ⟨lane F (4 * i), lane F (4 * i + 1), lane F (4 * i + 2), lane F (4 * i + 3), lane M i⟩

/-- The table that is packed, unfolded from the front. -/
def unpack (n : ℕ) : ℕ → ℕ → Table :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Table) (fun _ _ => [])
    (fun _ r F M => cellAt F M 0 :: r (F >>> (24 * 4)) (M >>> (24 * 1))) n

/-- The entries packed into lanes. -/
def packFaces (A : Table) : ℕ :=
  List.rec 0 (fun X _ r => X.face₀ + 2 ^ 24 * (X.face₁ + 2 ^ 24 * (X.face₂ + 2 ^ 24 *
    (X.face₃ + 2 ^ 24 * r)))) A

/-- The masks packed into lanes. -/
def packIdeal (A : Table) : ℕ := List.rec 0 (fun X _ r => X.ideal + 2 ^ 24 * r) A

theorem cellAt_shiftRight (F M i : ℕ) :
    cellAt (F >>> (24 * 4)) (M >>> (24 * 1)) i = cellAt F M (i + 1) := by
  simp only [cellAt, lane_shiftRight]
  ring_nf

theorem getElem?_unpack : ∀ (n : ℕ) (F M i : ℕ),
    (unpack n F M)[i]? = if i < n then some (cellAt F M i) else none
  | 0, F, M, i => by simp [unpack]
  | n + 1, F, M, 0 => by simp [show unpack (n + 1) F M =
      cellAt F M 0 :: unpack n (F >>> (24 * 4)) (M >>> (24 * 1)) from rfl]
  | n + 1, F, M, i + 1 => by
    rw [show unpack (n + 1) F M =
      cellAt F M 0 :: unpack n (F >>> (24 * 4)) (M >>> (24 * 1)) from rfl,
      List.getElem?_cons_succ, getElem?_unpack, cellAt_shiftRight]
    simp

theorem length_unpack : ∀ (n : ℕ) (F M : ℕ), (unpack n F M).length = n
  | 0, _, _ => rfl
  | n + 1, _, _ => congrArg (· + 1) (length_unpack n _ _)

theorem getD_unpack {n F M i : ℕ} (h : i < n) : (unpack n F M).getD i default = cellAt F M i := by
  simp [List.getD_eq_getElem?_getD, getElem?_unpack, h]

theorem eq_unpack {n F M : ℕ} {A : Table} (hl : A.length = n)
    (h : ∀ i < n, A[i]? = some (cellAt F M i)) : unpack n F M = A := by
  refine List.ext_getElem? fun i => ?_
  rw [getElem?_unpack]
  split_ifs with hi
  · exact (h i hi).symm
  · exact (List.getElem?_eq_none (by omega)).symm

theorem eqTable_refl : ∀ A : Table, eqTable A A = true
  | [] => rfl
  | _ :: A => by simp [eqTable, eqTable_refl A]

/-! ### Moves -/

/-- The lane glued to a lane. -/
def laneBack (F p : ℕ) : ℕ :=
  force (lane F p) fun z => Nat.add (Nat.mul 4 (Nat.div z 256)) (digit z (Nat.mod p 4))

/-- The lanes glued to those of a tetrahedron. -/
def lanesInto (F i : ℕ) : List ℕ :=
  force (Nat.mul 4 i) fun q =>
    [laneBack F q, laneBack F (Nat.add q 1), laneBack F (Nat.add q 2), laneBack F (Nat.add q 3)]

/-- The lanes of a tetrahedron. -/
def lanesOf (i : ℕ) : List ℕ :=
  force (Nat.mul 4 i) fun q => [q, Nat.add q 1, Nat.add q 2, Nat.add q 3]

theorem mem_lanesOf {i p : ℕ} : p ∈ lanesOf i ↔ p / 4 = i := by
  simp [lanesOf, force_eq]
  omega

/-- The entry after an exchange. -/
def swapEntry (i j z : ℕ) : ℕ :=
  force (Nat.div z 256) fun u =>
    bif Nat.beq u i then Nat.add (Nat.mul j 256) (Nat.mod z 256)
    else bif Nat.beq u j then Nat.add (Nat.mul i 256) (Nat.mod z 256) else z

theorem swapEntry_eq (i j z : ℕ) : swapEntry i j z =
    bif Nat.beq (z / 256) i then j * 256 + z % 256
    else bif Nat.beq (z / 256) j then i * 256 + z % 256 else z := by
  rw [swapEntry, force_eq]
  rfl

/-- The position after an exchange. -/
def swapAt (i j q : ℕ) : ℕ := bif Nat.beq q i then j else bif Nat.beq q j then i else q

/-- Exchange on a packed table, and continue. -/
def exchangePacked (n F M i j : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  Nat.ble n 8191 && isBounded (Nat.mul 4 n) F && Nat.blt i n && Nat.blt j n &&
    covers (Nat.lor (markIn (Nat.mul 4 n) F i (Nat.succ i))
        (markIn (Nat.mul 4 n) F j (Nat.succ j)))
      (cat (lanesInto F i) (lanesInto F j)) &&
    patch (fun p => swapEntry i j (lane F p)) (cat (lanesInto F i) (lanesInto F j)) F fun F₁ =>
      patch (fun p => lane F₁ (Nat.add (Nat.mul 4 (swapAt i j (Nat.div p 4))) (Nat.mod p 4)))
          (cat (lanesOf i) (lanesOf j)) F₁ fun F₂ =>
        patch (fun p => lane M (swapAt i j p)) [i, j] M fun M₁ => k n F₂ M₁

/-- The entry after moving the corners of one tetrahedron by the map with the code `c`. -/
def twistEntry (i c z : ℕ) : ℕ :=
  bif Nat.beq (Nat.div z 256) i then Nat.add (Nat.mul i 256) (comp c (Nat.mod z 256)) else z

/-- A face of the moved tetrahedron, `d` the code of the inverse map. -/
def twistFace (F i d p : ℕ) : ℕ :=
  force (lane F (Nat.add (Nat.mul 4 i) (digit d (Nat.mod p 4)))) fun z =>
    Nat.add (Nat.mul (Nat.div z 256) 256) (comp (Nat.mod z 256) d)

/-- The ideal corners of the moved tetrahedron. -/
def twistIdeal (M i d : ℕ) : ℕ :=
  force (lane M i) fun m => Nat.add (bitTo m (digit d 0) 1)
    (Nat.add (bitTo m (digit d 1) 2) (Nat.add (bitTo m (digit d 2) 4) (bitTo m (digit d 3) 8)))

/-- The moved tetrahedron. -/
def twistCell (X : Cell) (ρ' : Fin 4 → Fin 4) : Cell :=
  Cell.mk' (fun a => entry (X.face (ρ' a) / 256) (permOf (X.face (ρ' a) % 256) ∘ ρ'))
    (([0, 1, 2, 3].map fun a : Fin 4 => if X.ideal.testBit (ρ' a) then 2 ^ a.val else 0).sum)

/-- Moving the corners of one tetrahedron of a packed table, and continue. -/
def twistPacked (n F M i c : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  force (invCode c) fun d =>
    Nat.beq (comp c d) 228 && Nat.beq (comp d c) 228 &&
    Nat.ble n 8191 && isBounded (Nat.mul 4 n) F && Nat.blt i n &&
      covers (markIn (Nat.mul 4 n) F i (Nat.succ i)) (lanesInto F i) &&
      patch (fun p => twistEntry i c (lane F p)) (lanesInto F i) F fun F₁ =>
        patch (twistFace F₁ i d) (lanesOf i) F₁ fun F₂ =>
          patch (fun _ => twistIdeal M i d) [i] M fun M₁ => k n F₂ M₁

/-- The lanes outside a block that are glued to it. -/
def blockLanes (F s : ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) []
    (fun p _ r => bif Nat.ble (Nat.mul 4 s) p then p :: r else r)
    (Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
      (fun _ r a => cat (lanesInto F a) (r (Nat.succ a))) s 0)

/-- Replacement of the first tetrahedra of a packed table, and continue. -/
def rebuildPacked (C : BlockCode) (s t n F M : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  Nat.ble n 8191 && Nat.ble s n && isBounded (Nat.mul 4 n) F &&
    covers (markIn (Nat.mul 4 n) F 0 s) (cat (blockLanes F s) (upTo 0 (Nat.mul 4 s))) &&
    patch (fun q => bif Nat.blt q (Nat.mul 4 t) then newCode s t C F q
        else shiftCode s t C (lane F (Nat.add (Nat.sub q (Nat.mul 4 t)) (Nat.mul 4 s)))
          (Nat.mod q 4))
      (cat (upTo 0 (Nat.mul 4 t)) (mapNat (fun p => p - 4 * s + 4 * t) (blockLanes F s)))
      ((shiftLanes (4 * n) F s t >>> (24 * (4 * s))) <<< (24 * (4 * t))) fun F₁ =>
      patch (idealOf C M) (upTo 0 t)
        ((M >>> (24 * s)) <<< (24 * t)) fun M₁ => force (n - s + t) fun n' => k n' F₁ M₁

/-- A lane of a pair that can be cut into three: it leaves the pair or misses its common face. -/
def pairLane (F p : ℕ) : Bool :=
  force (lane F p) fun z =>
    Nat.ble 2 (Nat.div z 256) || !Nat.beq (digit (Nat.mod z 256) (Nat.mod p 4)) 3

/-- The first two tetrahedra of a packed table can be cut into three. -/
def pairPacked (n F : ℕ) : Bool :=
  Nat.ble n 8191 && isBounded (Nat.mul 4 n) F && Nat.ble 2 n &&
    covers (markIn (Nat.mul 4 n) F 0 2) (cat (blockLanes F 2) (upTo 0 8)) &&
    (pairLane F 0 && pairLane F 1 && pairLane F 2 && pairLane F 4 && pairLane F 5 && pairLane F 6) &&
    List.rec (motive := fun _ => Bool) true (fun p _ r => pairLane F p && r) (blockLanes F 2) &&
    Nat.beq (lane F 3) 484 && Nat.beq (lane F 7) 228

/-- The packed tables agree. -/
def samePacked (n F M n' F' M' : ℕ) : Bool := Nat.beq n' n && Nat.beq F' F && Nat.beq M' M

/-- Make one move, if it is allowed, and continue. -/
def next (m : Move) (n F M : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  Move.rec (motive := fun _ => Bool)
    (fun i j => exchangePacked n F M i j k)
    (fun i c => twistPacked n F M i c k)
    (rebuildPacked starCode 1 4 n F M k)
    (rebuildPacked unstarCode 4 1 n F M fun n' F' M' =>
      rebuildPacked starCode 1 4 n' F' M' (samePacked n F M) && k n' F' M')
    (pairPacked n F && rebuildPacked twoThreeCode 2 3 n F M k)
    (rebuildPacked threeTwoCode 3 2 n F M fun n' F' M' =>
      pairPacked n' F' && rebuildPacked twoThreeCode 2 3 n' F' M' (samePacked n F M) &&
        k n' F' M')
    m

/-- The moves lead from a packed table to the given one. -/
def run (ms : List Move) : ℕ → ℕ → ℕ → Table → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Table → Bool)
    (fun n F M B => samePacked n F M B.length (packFaces B) (packIdeal B))
    (fun m _ r n F M B => next m n F M fun n' F' M' => r n' F' M' B) ms

/-- Both tables can be packed and the moves lead from one to the other. -/
def check (ms : List Move) (A B : Table) : Bool :=
  eqTable (unpack A.length (packFaces A) (packIdeal A)) A &&
    eqTable (unpack B.length (packFaces B) (packIdeal B)) B &&
    force A.length fun n => force (packFaces A) fun F => force (packIdeal A) fun M =>
      run ms n F M B

theorem face_cellAt (F M i : ℕ) (b : Fin 4) : (cellAt F M i).face b = lane F (4 * i + b) := by
  fin_cases b <;> rfl

theorem cell_ext {X Y : Cell} (h : ∀ b, X.face b = Y.face b) (h' : X.ideal = Y.ideal) : X = Y := by
  obtain ⟨a, b, c, d, e⟩ := X
  obtain ⟨a', b', c', d', e'⟩ := Y
  have := h 0; have := h 1; have := h 2; have := h 3
  simp_all [Cell.face]

theorem exists_exchange {n F M i j : ℕ} {k : ℕ → ℕ → ℕ → Bool}
    (h : exchangePacked n F M i j k = true) : i < n ∧ j < n ∧ ∃ n' F' M',
      exchangeFast (unpack n F M) i j = unpack n' F' M' ∧ k n' F' M' = true := by
  simp only [exchangePacked, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hF⟩, hi⟩, hj⟩, hc⟩, h⟩ := h
  replace hF : isBounded (4 * n) F = true := hF
  replace hc : covers (markIn (4 * n) F i (i + 1) ||| markIn (4 * n) F j (j + 1))
      (cat (lanesInto F i) (lanesInto F j)) = true := hc
  obtain ⟨F₁, h, hF₁⟩ := lane_patch h
  obtain ⟨F₂, h, hF₂⟩ := lane_patch h
  obtain ⟨M₁, h, hM₁⟩ := lane_patch h
  replace hF₂ : ∀ q, lane F₂ q = if q ∈ cat (lanesOf i) (lanesOf j) then
      lane F₁ (4 * swapAt i j (q / 4) + q % 4) else lane F₁ q := hF₂
  refine ⟨hi, hj, n, F₂, M₁, (eq_unpack (by simp [exchangeFast, length_unpack]) fun q hq => ?_).symm,
    h⟩
  have hmap : ∀ p, p < 4 * n → lane F₁ p = swapEntry i j (lane F p) := fun p hp => by
    rw [hF₁]
    split_ifs with hm
    · rfl
    have hout : ∀ a, a < n → (markIn (4 * n) F a (a + 1)).testBit (24 * p) = true →
        a = i ∨ a = j → False := fun a _ ha hor => hm (mem_of_covers hc (by
      rw [Nat.testBit_or]
      rcases hor with rfl | rfl <;> simp [ha]))
    have hne : lane F p / 256 ≠ i ∧ lane F p / 256 ≠ j := by
      constructor <;> intro e
      · exact hout i hi (testBit_markIn hF (Nat.le_succ i) (by omega) hp e.ge (by omega)) (.inl rfl)
      · exact hout j hj (testBit_markIn hF (Nat.le_succ j) (by omega) hp e.ge (by omega)) (.inr rfl)
    simp [swapEntry_eq, Bool.cond_eq_ite, hne.1, hne.2]
  have hsrc : swapAt i j q < n := by
    simp only [swapAt, Bool.cond_eq_ite, Nat.beq_eq]
    split_ifs <;> omega
  have hold : (((unpack n F M).set i ((unpack n F M).getD j default)).set j
      ((unpack n F M).getD i default))[q]? = some (cellAt F M (swapAt i j q)) := by
    simp only [getD_unpack hi, getD_unpack hj, List.getElem?_set, List.length_set, length_unpack,
      getElem?_unpack, swapAt, Bool.cond_eq_ite, Nat.beq_eq]
    split_ifs <;> first
      | rfl
      | omega
      | (subst_vars; rfl)
  rw [exchangeFast, List.getElem?_map, hold, Option.map_some]
  simp only [← swapEntry_eq]
  refine congrArg some (cell_ext (fun b => ?_) ?_)
  · have hb := b.isLt
    rw [face_cellAt, hF₂]
    have e : ∀ r, 4 * r + (b : ℕ) < 4 * n → (mapFaces (swapEntry i j) (cellAt F M r)).face b =
        lane F₁ (4 * r + b) := fun r hr => by
      rw [hmap _ hr]
      fin_cases b <;> rfl
    refine (e _ (by omega)).trans ?_
    split_ifs with hm
    · rw [show (4 * q + (b : ℕ)) / 4 = q by omega, show (4 * q + (b : ℕ)) % 4 = b by omega]
    · simp only [cat_eq, List.mem_append, mem_lanesOf, show (4 * q + (b : ℕ)) / 4 = q by omega,
        not_or] at hm
      simp [swapAt, Bool.cond_eq_ite, hm.1, hm.2]
  · rw [show (cellAt F₂ M₁ q).ideal = lane M₁ q from rfl, hM₁]
    split_ifs with hm
    · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      simp [mapFaces, cellAt, swapAt, Bool.cond_eq_ite, hm.1, hm.2]

theorem twistIdeal_eq {F M i d : ℕ} :
    twistIdeal M i d = (twistCell (cellAt F M i) (permOf d)).ideal := by
  simp [twistIdeal, force_eq, bitTo_eq, twistCell, cellAt, ← digit_eq]

theorem twistFace_eq {F M i d p : ℕ} :
    twistFace F i d p = (twistCell (cellAt F M i) (permOf d)).face (Fin.ofNat 4 p) := by
  have e : Nat.mod p 4 = ((Fin.ofNat 4 p : Fin 4) : ℕ) := by simp [mod_def]
  rw [twistCell, Cell.face_mk', face_cellAt, twistFace, force_eq, e, digit_eq, add_def, add_def,
    mul_def, mul_def, div_def, mod_def, comp_eq]
  rfl

theorem exists_twist {n F M i c : ℕ} {k : ℕ → ℕ → ℕ → Bool}
    (h : twistPacked n F M i c k = true) : i < n ∧
      (∀ b, invOf (permOf c) (permOf c b) = b ∧ permOf c (invOf (permOf c) b) = b) ∧
      ∃ n' F' M', twistFast (unpack n F M) i (permOf c) (invOf (permOf c)) = unpack n' F' M' ∧
        k n' F' M' = true := by
  simp only [twistPacked, force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hd, hd'⟩, hn⟩, hF⟩, hi⟩, hc⟩, h⟩ := h
  replace hF : isBounded (4 * n) F = true := hF
  replace hc : covers (markIn (4 * n) F i (i + 1)) (lanesInto F i) = true := hc
  obtain ⟨F₁, h, hF₁⟩ := lane_patch h
  obtain ⟨F₂, h, hF₂⟩ := lane_patch h
  obtain ⟨M₁, h, hM₁⟩ := lane_patch h
  refine ⟨hi, fun b => ⟨?_, ?_⟩, n, F₂, M₁,
    (eq_unpack (by simp [twistFast, length_unpack]) fun q hq => ?_).symm, h⟩
  · rw [← permOf_invCode]
    exact comp_eq_id hd' b
  · rw [← permOf_invCode]
    exact comp_eq_id hd b
  have hφ : ∀ z, twistEntry i c z =
      bif Nat.beq (z / 256) i then entry i (permOf c ∘ permOf (z % 256)) else z := fun z => by
    rw [twistEntry, div_def, add_def, mul_def, mod_def, comp_eq]
    rfl
  have hmap : ∀ p, p < 4 * n → lane F₁ p = twistEntry i c (lane F p) := fun p hp => by
    rw [hF₁]
    split_ifs with hm
    · rfl
    have hne : lane F p / 256 ≠ i := fun e => hm (mem_of_covers hc
      (testBit_markIn hF (Nat.le_succ i) (by omega) hp e.ge (by omega)))
    simp [hφ, Bool.cond_eq_ite, hne]
  have hcell : ∀ r, r < n → mapFaces (twistEntry i c) (cellAt F M r) = cellAt F₁ M r :=
    fun r hr => by
    simp only [mapFaces, cellAt, Cell.mk.injEq, and_true]
    exact ⟨(hmap _ (by omega)).symm, (hmap _ (by omega)).symm, (hmap _ (by omega)).symm,
      (hmap _ (by omega)).symm⟩
  rw [twistFast, ← funext hφ]
  change ((List.map (mapFaces (twistEntry i c)) (unpack n F M)).set i
    (twistCell (mapFaces (twistEntry i c) ((unpack n F M).getD i default))
      (invOf (permOf c))))[q]? = _
  rw [List.getElem?_set, List.length_map, length_unpack, getD_unpack hi, hcell i hi,
    List.getElem?_map, getElem?_unpack, if_pos hq, Option.map_some, hcell q hq,
    ← permOf_invCode]
  by_cases hiq : i = q
  · subst hiq
    rw [if_pos rfl, if_pos hi]
    refine congrArg some (cell_ext (fun b => ?_) ?_)
    · have hb := b.isLt
      rw [face_cellAt F₂, hF₂, if_pos (mem_lanesOf.2 (by omega)), twistFace_eq (M := M)]
      congr 1
      ext
      simp
      omega
    · rw [show (cellAt F₂ M₁ i).ideal = lane M₁ i from rfl, hM₁,
        if_pos (List.mem_singleton_self i), twistIdeal_eq (F := F₁)]
  · rw [if_neg hiq]
    refine congrArg some (cell_ext (fun b => ?_) ?_)
    · have hb := b.isLt
      rw [face_cellAt, face_cellAt, hF₂, if_neg fun hm => hiq ?_]
      rw [mem_lanesOf] at hm
      omega
    · rw [show (cellAt F₂ M₁ q).ideal = lane M₁ q from rfl, hM₁,
        if_neg (by simp [Ne.symm hiq])]
      rfl

theorem shiftEntry_of_le {K : Block} {z : ℕ} {b : Fin 4} (h : K.oldSize ≤ z / 256) :
    K.shiftEntry z b = z - 256 * K.oldSize + 256 * K.newSize := by
  have hd := entry_div_mod z
  unfold Block.shiftEntry Block.backFace
  dsimp only
  rw [if_neg (not_lt.2 h), Option.getD_some, Function.id_comp]
  unfold entry at hd ⊢
  revert hd h
  generalize encode (permOf (z % 256)) = e, K.oldSize = s, K.newSize = t
  intro h hd
  generalize z / 256 = u at h hd ⊢
  subst hd
  omega

theorem exists_rebuild {K : Block} {C : BlockCode} {n F M : ℕ} {k : ℕ → ℕ → ℕ → Bool}
    (hC : C.IsCodeOf K) (hs : K.oldSize ≤ 4) (ht : K.newSize ≤ 4)
    (h : rebuildPacked C K.oldSize K.newSize n F M k = true) : K.oldSize ≤ n ∧ ∃ n' F' M',
      K.rebuildFast (unpack n F M) = unpack n' F' M' ∧ k n' F' M' = true := by
  set s := K.oldSize with hsdef
  set t := K.newSize with htdef
  simp only [rebuildPacked, Bool.and_eq_true, Nat.ble_eq, cat_eq, mapNat_eq] at h
  obtain ⟨⟨⟨⟨hn, hsn⟩, hF⟩, hc⟩, h⟩ := h
  replace hF : isBounded (4 * n) F = true := hF
  replace hc : covers (markIn (4 * n) F 0 s) (blockLanes F s ++ upTo 0 (4 * s)) = true := hc
  obtain ⟨F₁, h, hF₁⟩ := lane_patch h
  obtain ⟨M₁, h, hM₁⟩ := lane_patch h
  rw [force_eq] at h
  replace hF₁ : ∀ p, lane F₁ p =
      if p ∈ upTo 0 (4 * t) ++ (blockLanes F s).map fun p => p - 4 * s + 4 * t then
        bif Nat.blt p (4 * t) then newCode s t C F p
        else shiftCode s t C (lane F (p - 4 * t + 4 * s)) (p % 4)
      else lane ((shiftLanes (4 * n) F s t >>> (24 * (4 * s))) <<< (24 * (4 * t))) p := hF₁
  have hA : ∀ i < s, ∀ a : Fin 4,
      ((unpack n F M).getD i default).face a = lane F (4 * i + a) := fun i hi a => by
    rw [getD_unpack (by omega), face_cellAt]
  refine ⟨hsn, n - s + t, F₁, M₁, (eq_unpack ?_ fun q hq => ?_).symm, h⟩
  · simp [Block.rebuildFast, length_unpack, ← hsdef, ← htdef]
    omega
  rw [Block.rebuildFast_eq, Block.rebuild, ← hsdef, ← htdef]
  by_cases hqt : q < t
  · rw [List.getElem?_append_left (by simpa using hqt)]
    simp only [List.getElem?_map, List.getElem?_range hqt, Option.map_some]
    refine congrArg some (cell_ext (fun b => ?_) ?_)
    · have hb := b.isLt
      rw [Cell.face_mk', face_cellAt, hF₁, if_pos (by simp [mem_upTo]; omega), Bool.cond_eq_ite,
        if_pos (by simp [Nat.blt_eq]; omega), newCode_eq hC hA (show _ < 4 * t by omega),
        show (4 * q + (b : ℕ)) / 4 = q by omega]
      congr 1
      ext
      simp
      omega
    · rw [show (cellAt F₁ M₁ q).ideal = lane M₁ q from rfl, hM₁,
        if_pos (mem_upTo.2 ⟨Nat.zero_le _, by omega⟩),
        hC.ideal_eq (unpack n F M) M (fun i hi => by rw [getD_unpack (by omega)]; rfl) q hqt]
      rfl
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_drop,
      getElem?_unpack, show s + (q - t) < n by omega, if_true, Option.map_some]
    refine congrArg some (cell_ext (fun b => ?_) ?_)
    · have hb := b.isLt
      have hp : 4 * (q - t + s) + (b : ℕ) < 4 * n := by omega
      have e : 4 * q + (b : ℕ) - 4 * t + 4 * s = 4 * (q - t + s) + b := by omega
      rw [Cell.face_mk', face_cellAt, face_cellAt, Nat.add_comm s (q - t), hF₁]
      split_ifs with hm
      · rw [Bool.cond_eq_ite, if_neg (by simp [Nat.blt_eq]; omega), e,
          show (4 * q + (b : ℕ)) % 4 = (b : ℕ) by omega, shiftCode_eq hC]
      · have hu : s ≤ lane F (4 * (q - t + s) + b) / 256 := by
          by_contra hlt
          have hmem := mem_of_covers hc (testBit_markIn hF (Nat.zero_le s) (by omega) hp
            (Nat.zero_le _) (by omega))
          simp only [List.mem_append, mem_upTo, List.mem_map] at hmem hm
          exact hm (.inr ⟨4 * (q - t + s) + b, hmem.resolve_right (by omega), by omega⟩)
        rw [shiftEntry_of_le hu, lane_shiftLeft (by omega), lane_shiftRight,
          show 4 * q + (b : ℕ) - 4 * t + 4 * s = 4 * (q - t + s) + b from e,
          lane_shiftLanes hF (by omega) (by omega) hp hu]
    · rw [show (cellAt F₁ M₁ q).ideal = lane M₁ q from rfl, hM₁,
        if_neg (by simp [mem_upTo]; omega),
        lane_shiftLeft (by omega), lane_shiftRight, Nat.add_comm s (q - t)]
      rfl

theorem eq_of_samePacked {n F M n' F' M' : ℕ} (h : samePacked n F M n' F' M' = true) :
    n' = n ∧ F' = F ∧ M' = M := by
  simp only [samePacked, Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem pairLane_eq (F p : ℕ) : pairLane F p =
    bif Nat.ble 2 (lane F p / 256) then true
    else (twoThreeBlock.back (lane F p / 256)
      (permOf (lane F p % 256) (Fin.ofNat 4 p))).isSome := by
  have e : Nat.mod p 4 = ((Fin.ofNat 4 p : Fin 4) : ℕ) := by simp [mod_def]
  rw [pairLane, force_eq, e, digit_eq, div_def, mod_def]
  cases Nat.ble 2 (lane F p / 256) with
  | true => rfl
  | false =>
    generalize permOf (lane F p % 256) (Fin.ofNat 4 p) = c
    fin_cases c <;> simp [twoThreeBlock] <;> split_ifs <;> rfl

theorem all_pairLane {F : ℕ} : ∀ {L : List ℕ},
    List.rec (motive := fun _ => Bool) true (fun p _ r => pairLane F p && r) L = true →
      ∀ p ∈ L, pairLane F p = true
  | [], _, _, hp => absurd hp List.not_mem_nil
  | a :: L, h, p, hp => by
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with rfl | hp
    exacts [h.1, all_pairLane h.2 p hp]

theorem checkPair_of_pairPacked {n F M : ℕ} (h : pairPacked n F = true) :
    checkPair (unpack n F M) = true := by
  simp only [pairPacked, Bool.and_eq_true, Nat.ble_eq, cat_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, hF⟩, h2⟩, hc⟩, hin⟩, hout⟩, h0⟩, h1⟩ := h
  replace hF : isBounded (4 * n) F = true := hF
  replace hc : covers (markIn (4 * n) F 0 2) (blockLanes F 2 ++ upTo 0 8) = true := hc
  have hlane : ∀ p, p < 4 * n → 4 * 2 ≤ p → ∀ c : Fin 4, (c : ℕ) = p % 4 →
      (bif Nat.ble 2 (lane F p / 256) then true
        else (twoThreeBlock.back (lane F p / 256) (permOf (lane F p % 256) c)).isSome) = true := by
    intro p hp hp2 c hc'
    by_cases hu : 2 ≤ lane F p / 256
    · simp [Nat.ble_eq, hu]
    · have hmem := mem_of_covers hc
        (testBit_markIn hF (Nat.zero_le 2) (by norm_num) hp (Nat.zero_le _) (by omega))
      simp only [List.mem_append, mem_upTo] at hmem
      have := all_pairLane hout p (hmem.resolve_right (by omega))
      rwa [pairLane_eq, show Fin.ofNat 4 p = c from Fin.ext (by simp [hc'])] at this
  have hface : ∀ i < 2, ∀ a : Fin 4,
      ((unpack n F M).getD i default).face a = lane F (4 * i + a) := fun i hi a => by
    rw [getD_unpack (by omega), face_cellAt]
  simp only [checkPair, Block.checkClean, Bool.and_eq_true, decide_eq_true_eq, length_unpack,
    show twoThreeBlock.oldSize = 2 from rfl]
  refine ⟨⟨⟨⟨h2, List.all_eq_true.2 fun s hs => List.all_eq_true.2 fun c _ => ?_⟩,
    List.all_eq_true.2 fun X hX => ?_⟩, ?_⟩, ?_⟩
  · rw [List.mem_range] at hs
    by_cases h3 : (c : ℕ) = 3
    · simp [twoThreeBlock, h3]
    · have hx : ∀ p < 8, p % 4 ≠ 3 → pairLane F p = true := by
        intro p hp hp3
        obtain ⟨⟨⟨⟨⟨q0, q1⟩, q2⟩, q4⟩, q5⟩, q6⟩ := hin
        interval_cases p
        exacts [q0, q1, q2, absurd rfl hp3, q4, q5, q6, absurd rfl hp3]
      have e : pairLane F (4 * s + c) = true := hx _ (by omega) (by omega)
      rw [pairLane_eq, show Fin.ofNat 4 (4 * s + c) = c from Fin.ext (by simp),
        ← hface s hs c] at e
      simp only [Bool.or_eq_true]
      exact .inr e
  · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hX
    simp only [List.length_drop, length_unpack] at hq
    have e : ((unpack n F M).drop 2)[q]? = some (cellAt F M (2 + q)) := by
      rw [List.getElem?_drop, getElem?_unpack, if_pos (by omega)]
    rw [List.getElem?_eq_getElem (by simp [length_unpack]; omega), Option.some_inj] at e
    rw [e]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨hlane _ (by omega) (by omega) 0 (by simp),
      hlane _ (by omega) (by omega) 1 (by simp)⟩,
      hlane _ (by omega) (by omega) 2 (by simp)⟩,
      hlane _ (by omega) (by omega) 3 (by simp)⟩
  · rw [hface 0 Nat.two_pos 3, beq_iff_eq]
    exact Nat.eq_of_beq_eq_true h0
  · rw [hface 1 Nat.one_lt_two 3, beq_iff_eq]
    exact Nat.eq_of_beq_eq_true h1

theorem apply_of_next {m : Move} {n F M : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : next m n F M k = true) :
    ∃ n' F' M', m.apply (unpack n F M) = some (unpack n' F' M') ∧ k n' F' M' = true := by
  cases m <;> simp only [next, Bool.and_eq_true] at h
  case exchange i j =>
    obtain ⟨hi, hj, n', F', M', e, hk⟩ := exists_exchange h
    exact ⟨n', F', M', by simp [Move.apply, length_unpack, hi, hj, e], hk⟩
  case twist i c =>
    obtain ⟨hi, hinv, n', F', M', e, hk⟩ := exists_twist h
    exact ⟨n', F', M', by simp [Move.apply, length_unpack, hi, hinv, e], hk⟩
  case star =>
    obtain ⟨hl, n', F', M', e, hk⟩ :=
      exists_rebuild isCodeOf_starCode (by decide) (by decide) h
    exact ⟨n', F', M', by simp [Move.apply, length_unpack, show 1 ≤ n from hl, e], hk⟩
  case twoThree =>
    obtain ⟨-, n', F', M', e, hk⟩ :=
      exists_rebuild isCodeOf_twoThreeCode (by decide) (by decide) h.2
    exact ⟨n', F', M', by simp [Move.apply, checkPair_of_pairPacked h.1, e], hk⟩
  case unstar =>
    obtain ⟨-, n', F', M', e, hk⟩ :=
      exists_rebuild isCodeOf_unstarCode (by decide) (by decide) h
    simp only [Bool.and_eq_true] at hk
    obtain ⟨hb, hk⟩ := hk
    obtain ⟨hl, n₂, F₂, M₂, e₂, hb⟩ :=
      exists_rebuild isCodeOf_starCode (by decide) (by decide) hb
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_samePacked hb
    exact ⟨n', F', M', by
      simp [Move.apply, forceTable_eq, e, e₂, length_unpack, show 1 ≤ n' from hl, eqTable_refl],
      hk⟩
  case threeTwo =>
    obtain ⟨-, n', F', M', e, hk⟩ :=
      exists_rebuild isCodeOf_threeTwoCode (by decide) (by decide) h
    simp only [Bool.and_eq_true] at hk
    obtain ⟨⟨hp, hb⟩, hk⟩ := hk
    obtain ⟨-, n₂, F₂, M₂, e₂, hb⟩ :=
      exists_rebuild isCodeOf_twoThreeCode (by decide) (by decide) hb
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_samePacked hb
    exact ⟨n', F', M', by simp [Move.apply, forceTable_eq, e, e₂, checkPair_of_pairPacked hp,
      eqTable_refl], hk⟩

theorem checkMoves_of_run : ∀ {ms : List Move} {n F M : ℕ} {B : Table},
    run ms n F M B = true → unpack B.length (packFaces B) (packIdeal B) = B →
      checkMoves ms (unpack n F M) B = true
  | [], n, F, M, B, h, hB => by
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_samePacked
      (show samePacked n F M B.length (packFaces B) (packIdeal B) = true from h)
    rw [checkMoves, hB, eqTable_refl]
  | m :: ms, n, F, M, B, h, hB => by
    obtain ⟨n', F', M', hA, hk⟩ := apply_of_next
      (show next m n F M (fun n' F' M' => run ms n' F' M' B) = true from h)
    rw [checkMoves, hA]
    simp only [forceTable_eq]
    exact checkMoves_of_run hk hB

/-- **A check on packed tables gives the check.** -/
theorem checkMoves_of_check {ms : List Move} {A B : Table} (h : check ms A B = true) :
    checkMoves ms A B = true := by
  simp only [check, force_eq, Bool.and_eq_true] at h
  obtain ⟨⟨hA, hB⟩, h⟩ := h
  have := checkMoves_of_run h (eq_of_eqTable hB)
  rwa [eq_of_eqTable hA] at this

end VolumeConjecture.Expansion.TableKernel

end
