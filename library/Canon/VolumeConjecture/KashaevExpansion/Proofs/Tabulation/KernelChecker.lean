import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Enumeration

/-!
# Checking chains of moves fast in the kernel

The checker of the moves walks lists through the functions of the library, which the kernel
evaluates slowly.  The tests here are written by the recursors, and the faces of a shadow are
counted on lists packed into single numbers.

* `VolumeConjecture.Expansion.SignedWord.KernelChecker.chainTest`: the test of a chain of moves.
* `VolumeConjecture.Expansion.SignedWord.KernelChecker.exists_chainEnd?_of_chainTest`: what it says.
* `VolumeConjecture.Expansion.SignedWord.KernelChecker.rowTest`: the test of a row of a table.
* `VolumeConjecture.Expansion.SignedWord.KernelChecker.exists_chainEnd?_of_rowTest`: what it says.
-/

noncomputable section

namespace VolumeConjecture.Expansion.SignedWord.KernelChecker

/-! ### Lists by the recursors -/

/-- One if the truth value holds, by the recursor. -/
def bit (b : Bool) : ℕ := Bool.rec (motive := fun _ => ℕ) 0 1 b

/-- The entry at a position, by the recursors. -/
def natAt (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ r i => Nat.rec (motive := fun _ => ℕ) a (fun j _ => r j) i) l

/-- The truth value at a position, by the recursors. -/
def boolAt (l : List Bool) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun a _ r i => Nat.rec (motive := fun _ => Bool) a (fun j _ => r j) i) l

/-- The first position of a number, by the recursor. -/
def position (l : List ℕ) (x : ℕ) : ℕ :=
  List.rec 0 (fun a _ r => cond (Nat.beq a x) 0 (Nat.add r 1)) l

/-- Whether a number occurs, by the recursor. -/
def occurs (l : List ℕ) (x : ℕ) : Bool :=
  List.rec false (fun a _ r => cond (Nat.beq a x) true r) l

/-- The length, by the recursor. -/
def count {α : Type} (l : List α) : ℕ := List.rec 0 (fun _ _ r => Nat.add r 1) l

/-- The image of a list, by the recursor. -/
def image {α β : Type} (f : α → β) (l : List α) : List β := List.rec [] (fun a _ r => f a :: r) l

/-- The entries with a property, by the recursor. -/
def keep (p : ℕ → Bool) (l : List ℕ) : List ℕ :=
  List.rec [] (fun a _ r => cond (p a) (a :: r) r) l

/-- Whether all entries have a property, by the recursor. -/
def every {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec true (fun a _ r => cond (p a) r false) l

/-- Whether some entry has a property, by the recursor. -/
def any {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec false (fun a _ r => cond (p a) true r) l

/-- `j` numbers from `a` on, by the recursor. -/
def numbersFrom (a j : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ r a => a :: r (Nat.add a 1)) j a

/-- The numbers below `n`, by the recursor. -/
def below (n : ℕ) : List ℕ := numbersFrom 0 n

/-- How many numbers below `n` have a property, by the recursor. -/
def countBelow (p : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i r => Nat.add r (bit (p i))) n

/-- Equality of lists of numbers, by the recursors. -/
def sameNats (l : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
    (fun a _ r m => List.rec (motive := fun _ => Bool) false
      (fun b m _ => cond (Nat.beq a b) (r m) false) m) l

/-- Equality of truth values, by the recursor. -/
def sameBool (a b : Bool) : Bool := cond a b (!b)

/-- Equality of lists of truth values, by the recursors. -/
def sameBools (l : List Bool) : List Bool → Bool :=
  List.rec (motive := fun _ => List Bool → Bool)
    (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
    (fun a _ r m => List.rec (motive := fun _ => Bool) false
      (fun b m _ => cond (sameBool a b) (r m) false) m) l

/-- Equality of words, by the recursors. -/
def sameWord (V W : SignedWord) : Bool :=
  cond (sameNats V.word W.word) (sameBools V.signs W.signs) false

/-- Pass on a list with evaluated numbers, by the recursors. -/
def evalNats {α : Type} (l : List ℕ) : (List ℕ → α) → α :=
  List.rec (motive := fun _ => (List ℕ → α) → α) (fun k => k [])
    (fun a _ r k => Nat.rec (motive := fun _ => α) (r fun m => k (0 :: m))
      (fun j _ => r fun m => k ((j + 1) :: m)) a) l

/-- Pass on a list with evaluated truth values, by the recursors. -/
def evalBools {α : Type} (l : List Bool) : (List Bool → α) → α :=
  List.rec (motive := fun _ => (List Bool → α) → α) (fun k => k [])
    (fun a _ r k => Bool.rec (motive := fun _ => α) (r fun m => k (false :: m))
      (r fun m => k (true :: m)) a) l

/-! ### Shadows -/

/-- Passing a number on evaluated changes nothing. -/
theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

/-- A bit is below `2`. -/
theorem bit_lt (b : Bool) : bit b < 2 := by cases b <;> decide

/-- A bit by cases. -/
theorem bit_eq (b : Bool) : bit b = if b = true then 1 else 0 := by cases b <;> rfl

/-- `Nat.beq` decides equality. -/
theorem beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) :=
  Bool.eq_iff_iff.2 (by simp [Nat.beq_eq])

/-- `Nat.ble` decides the order. -/
theorem ble_eq_decide (a b : ℕ) : Nat.ble a b = decide (a ≤ b) :=
  Bool.eq_iff_iff.2 (by simp [Nat.ble_eq])

/-- `Nat.blt` decides the strict order. -/
theorem blt_eq_decide (a b : ℕ) : Nat.blt a b = decide (a < b) :=
  ble_eq_decide (a + 1) b

/-- `Nat.beq` is the Boolean equality. -/
theorem beq_eq_beq (a b : ℕ) : Nat.beq a b = (a == b) := by
  rw [beq_eq_decide]
  exact (Bool.beq_eq_decide_eq a b).symm

/-- `natAt` reads the entry at a position, `0` outside. -/
theorem natAt_eq : ∀ (l : List ℕ) (i : ℕ), natAt l i = l.getD i 0
  | [], i => by cases i <;> rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => natAt_eq l i

/-- `boolAt` reads the truth value at a position, false outside. -/
theorem boolAt_eq : ∀ (l : List Bool) (i : ℕ), boolAt l i = l.getD i false
  | [], i => by cases i <;> rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => boolAt_eq l i

/-- `position` is `List.idxOf`. -/
theorem position_eq : ∀ (l : List ℕ) (x : ℕ), position l x = l.idxOf x
  | [], _ => rfl
  | a :: l, x => by
    show cond (Nat.beq a x) 0 (position l x + 1) = _
    rw [position_eq l x, List.idxOf_cons, beq_eq_beq]

/-- `occurs` is `List.contains`. -/
theorem occurs_eq : ∀ (l : List ℕ) (x : ℕ), occurs l x = l.contains x
  | [], _ => rfl
  | a :: l, x => by
    show cond (Nat.beq a x) true (occurs l x) = _
    rw [occurs_eq l x, List.contains_cons, Bool.cond_true_left, beq_eq_beq, Bool.beq_comm]

/-- `count` is `List.length`. -/
theorem count_eq {α : Type} : ∀ l : List α, count l = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (count_eq l)

/-- `image` is `List.map`. -/
theorem image_eq {α β : Type} (f : α → β) : ∀ l : List α, image f l = l.map f
  | [] => rfl
  | _ :: l => congrArg (_ :: ·) (image_eq f l)

/-- `keep` is `List.filter`. -/
theorem keep_eq (p : ℕ → Bool) : ∀ l : List ℕ, keep p l = l.filter p
  | [] => rfl
  | a :: l => by
    show cond (p a) (a :: keep p l) (keep p l) = _
    rw [keep_eq p l, List.filter_cons]
    cases p a <;> rfl

/-- `every` is `List.all`. -/
theorem every_eq {α : Type} (p : α → Bool) : ∀ l : List α, every p l = l.all p
  | [] => rfl
  | a :: l => by
    show cond (p a) (every p l) false = _
    rw [every_eq p l, List.all_cons]
    cases p a <;> rfl

/-- `any` is `List.any`. -/
theorem any_eq {α : Type} (p : α → Bool) : ∀ l : List α, any p l = l.any p
  | [] => rfl
  | a :: l => by
    show cond (p a) true (any p l) = _
    rw [any_eq p l, List.any_cons]
    cases p a <;> rfl

/-- `below` is `List.range`. -/
theorem below_eq (n : ℕ) : below n = List.range n := by
  suffices ∀ j a, numbersFrom a j = List.range' a j from
    (this n 0).trans List.range_eq_range'.symm
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih => exact fun a => congrArg (a :: ·) (ih (a + 1))

/-- `countBelow` counts in a range. -/
theorem countBelow_eq (p : ℕ → Bool) : ∀ n : ℕ, countBelow p n = (List.range n).countP p
  | 0 => rfl
  | n + 1 => by
    show countBelow p n + bit (p n) = _
    rw [countBelow_eq p n, List.range_succ, List.countP_append, bit_eq]
    simp

/-- The test of equality of lists of numbers is correct. -/
theorem sameNats_iff : ∀ l m : List ℕ, sameNats l m = true ↔ l = m
  | [], [] => by simp [sameNats]
  | [], _ :: _ => by simp [sameNats]
  | _ :: _, [] => by simp [sameNats]
  | a :: l, b :: m => by
    show cond (Nat.beq a b) (sameNats l m) false = true ↔ _
    rw [List.cons.injEq, ← sameNats_iff l m, Bool.cond_false_right, Bool.and_eq_true,
      Nat.beq_eq]

/-- The test of equality of truth values is correct. -/
theorem sameBool_eq (a b : Bool) : sameBool a b = (a == b) := by cases a <;> cases b <;> rfl

/-- The test of equality of lists of truth values is correct. -/
theorem sameBools_iff : ∀ l m : List Bool, sameBools l m = true ↔ l = m
  | [], [] => by simp [sameBools]
  | [], _ :: _ => by simp [sameBools]
  | _ :: _, [] => by simp [sameBools]
  | a :: l, b :: m => by
    show cond (sameBool a b) (sameBools l m) false = true ↔ _
    rw [List.cons.injEq, ← sameBools_iff l m, sameBool_eq]
    cases a <;> cases b <;> simp

/-- The test of equality of words is correct. -/
theorem sameWord_iff (V W : SignedWord) : sameWord V W = true ↔ V = W := by
  rcases V with ⟨w, s⟩
  rcases W with ⟨w', s'⟩
  rw [sameWord, Bool.cond_false_right, Bool.and_eq_true, sameNats_iff, sameBools_iff,
    SignedWord.mk.injEq]

/-- Passing numbers on evaluated changes nothing. -/
theorem evalNats_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), evalNats l k = k l
  | [], _ => rfl
  | 0 :: l, k => evalNats_eq l fun m => k (0 :: m)
  | (j + 1) :: l, k => evalNats_eq l fun m => k ((j + 1) :: m)

/-- Passing truth values on evaluated changes nothing. -/
theorem evalBools_eq {α : Type} : ∀ (l : List Bool) (k : List Bool → α), evalBools l k = k l
  | [], _ => rfl
  | true :: l, k => evalBools_eq l fun m => k (true :: m)
  | false :: l, k => evalBools_eq l fun m => k (false :: m)

/-- Pass on an evaluated word. -/
def evalWord {α : Type} (W : SignedWord) (k : SignedWord → α) : α :=
  evalNats W.word fun w => evalBools W.signs fun s => k ⟨w, s⟩

/-- Passing a word on evaluated changes nothing. -/
theorem evalWord_eq {α : Type} (W : SignedWord) (k : SignedWord → α) : evalWord W k = k W := by
  rw [evalWord, evalNats_eq, evalBools_eq]

/-! ### Packed lists -/

/-- A list of numbers below `64` packed into one number, by the recursor. -/
def packed (l : List ℕ) : ℕ := List.rec 0 (fun a _ r => Nat.add a (Nat.mul 64 r)) l

/-- An entry of a packed list. -/
def entry (e i : ℕ) : ℕ := Nat.land (Nat.shiftRight e (Nat.mul 6 i)) 63

/-- The set of the entries of a list as bits, by the recursor. -/
def bitsOf (l : List ℕ) : ℕ := List.rec 0 (fun a _ r => Nat.lor (Nat.shiftLeft 1 a) r) l

/-- The positions of the entries of a list from `i` on, packed by the recursor. -/
def positions (l : List ℕ) (i : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ r i => Nat.lor (Nat.shiftLeft i (Nat.mul 6 a)) (r (Nat.add i 1))) l i

/-- An entry of the bitwise union is the union of the entries. -/
theorem entry_lor (a b x : ℕ) : entry (Nat.lor a b) x = Nat.lor (entry a x) (entry b x) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp [entry, Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_right]

/-- An entry of a number shifted to the place `a`. -/
theorem entry_shiftLeft {i : ℕ} (hi : i < 64) (a x : ℕ) :
    entry (Nat.shiftLeft i (Nat.mul 6 a)) x = if a = x then i else 0 := by
  show (i <<< (6 * a)) >>> (6 * x) &&& (2 ^ 6 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rcases lt_trichotomy a x with h | rfl | h
  · have : i * 2 ^ (6 * a) < 2 ^ (6 * x) := by
      calc i * 2 ^ (6 * a) < 2 ^ 6 * 2 ^ (6 * a) :=
            Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos _)
        _ = 2 ^ (6 * (a + 1)) := by rw [← pow_add]; ring_nf
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
    simp [Nat.div_eq_of_lt this, h.ne]
  · simp [Nat.mod_eq_of_lt hi]
  · rw [show 6 * a = 6 * (a - x - 1) + 6 + 6 * x by omega, pow_add, pow_add, ← mul_assoc,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _), ← mul_assoc, Nat.mul_mod_left, if_neg h.ne']

/-- Packing keeps entries below `64`. -/
theorem entry_packed : ∀ (l : List ℕ) (i : ℕ), (∀ a ∈ l, a < 64) →
    entry (packed l) i = l.getD i 0
  | [], i, _ => by simp [packed, entry]
  | a :: l, i, h => by
    show (a + 64 * packed l) >>> (6 * i) &&& (2 ^ 6 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    have ha : a < 64 := h a List.mem_cons_self
    cases i with
    | zero => simp [Nat.mod_eq_of_lt ha]
    | succ i =>
      have := entry_packed l i fun b hb => h b (List.mem_cons_of_mem _ hb)
      rw [entry] at this
      simp only [List.getD_cons_succ, ← this]
      show _ = (packed l >>> (6 * i)) &&& (2 ^ 6 - 1)
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
        show 6 * (i + 1) = 6 + 6 * i by omega, pow_add, ← Nat.div_div_eq_div_mul]
      congr 2
      omega

/-- The bits of a list are its entries. -/
theorem testBit_bitsOf : ∀ (l : List ℕ) (j : ℕ), (bitsOf l).testBit j = true ↔ j ∈ l
  | [], j => by simp [bitsOf]
  | a :: l, j => by
    show ((1 <<< a) ||| bitsOf l).testBit j = true ↔ _
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_iff, testBit_bitsOf l j, List.mem_cons, eq_comm]

/-- The packed positions of the entries of a list without repetition. -/
theorem entry_positions : ∀ (l : List ℕ) (i x : ℕ), l.Nodup → i + l.length ≤ 64 →
    entry (positions l i) x = if x ∈ l then i + l.idxOf x else 0
  | [], i, x, _, _ => by simp [positions, entry]
  | a :: l, i, x, hn, hle => by
    obtain ⟨ha, hn⟩ := List.nodup_cons.1 hn
    simp only [List.length_cons] at hle
    show entry (Nat.lor (Nat.shiftLeft i (Nat.mul 6 a)) (positions l (i + 1))) x = _
    rw [entry_lor, entry_shiftLeft (by omega), entry_positions l (i + 1) x hn (by omega)]
    by_cases h : a = x
    · subst h
      simp [ha]
    · have hx : x ≠ a := Ne.symm h
      by_cases hm : x ∈ l <;>
        simp [h, hx, hm, List.idxOf_cons_ne l h, Nat.add_assoc, Nat.add_comm 1]

/-- `chordIndex`, by the recursors. -/
def chordAt (p : List ℕ) (k : ℕ) : ℕ :=
  countBelow (fun i => Nat.blt i (natAt p i))
    (cond (Nat.ble k (natAt p k)) k (natAt p k))

/-- The word of a shadow and upper strands, by the recursors. -/
def shadowWord (p : List ℕ) (t o : List Bool) : SignedWord where
  word := image (fun k => Nat.add (Nat.mul 2 (chordAt p k))
    (bit (sameBool (Nat.blt k (natAt p k)) (boolAt o (chordAt p k))))) (below (count p))
  signs := List.rec (motive := fun _ => List Bool → List Bool) (fun _ => [])
    (fun a _ r o => List.rec (motive := fun _ => List Bool) []
      (fun b o _ => sameBool a b :: r o) o) t o

/-- `faceStep`, with the pairing and the senses at all positions packed. -/
def stepAt (P A m x : ℕ) : ℕ :=
  forceNat (cond (Nat.beq (Nat.mod x 2) 0) (Nat.mod (Nat.sub (Nat.add x (Nat.mul 2 m)) 1)
    (Nat.mul 2 m)) (Nat.mod (Nat.add x 1) (Nat.mul 2 m))) fun y =>
  forceNat (Nat.div y 2) fun k =>
  Nat.add (Nat.mul 2 (entry P k))
    (bit (!sameBool (Nat.beq (Nat.mod y 2) 0) (Nat.beq (entry A k) 1)))

/-- `isLeastOnCycle`, by the recursor. -/
def leastOn (f : ℕ → ℕ) (x fuel y : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ r y => cond (Nat.blt y x) false (cond (Nat.beq y x) true (forceNat (f y) r))) fuel y

/-- The number of faces from the packed steps. -/
def facesOf (N m : ℕ) : ℕ :=
  countBelow (fun x => leastOn (entry N) x (Nat.mul 2 m) (entry N x)) (Nat.mul 2 m)

/-- Planarity of a word, by the recursors; the senses are read off the word. -/
def planarWord (W : SignedWord) : Bool :=
  forceNat (count W.signs) fun n => forceNat (Nat.mul 2 n) fun m =>
  cond (cond (Nat.beq (count W.word) m)
      (Nat.beq (bitsOf W.word) (Nat.sub (Nat.shiftLeft 1 m) 1)) false)
    (cond (Nat.beq n 0) true
      (cond (Nat.ble m 32)
        (forceNat (positions W.word 0) fun Q =>
          forceNat (packed (image (fun x => entry Q
            (cond (Nat.beq (Nat.mod x 2) 0) (Nat.add x 1) (Nat.sub x 1))) W.word)) fun P =>
          forceNat (packed (image bit W.signs)) fun S =>
          forceNat (packed (image (fun x => bit (sameBool (Nat.beq (entry S (Nat.div x 2)) 1)
            (Nat.beq (Nat.mod x 2) 1))) W.word)) fun A =>
          forceNat (packed (image (stepAt P A m) (below (Nat.mul 2 m)))) fun N =>
          Nat.beq (Nat.mul 2 (facesOf N m)) (Nat.add m 4))
        false))
    false

/-- `chordAt` is `chordIndex`. -/
theorem chordAt_eq (p : List ℕ) (k : ℕ) : chordAt p k = chordIndex p k := by
  have hmin : cond (Nat.ble k (natAt p k)) k (natAt p k) = min k (p.getD k 0) := by
    rw [natAt_eq]
    by_cases h : k ≤ p.getD k 0
    · rw [ble_eq_decide, decide_eq_true h, min_eq_left h, cond_true]
    · rw [ble_eq_decide, decide_eq_false h, min_eq_right (le_of_not_ge h), cond_false]
  rw [chordAt, countBelow_eq, hmin, chordIndex]
  refine List.countP_congr fun i _ => ?_
  rw [natAt_eq, blt_eq_decide]

/-- `shadowWord` is `ofShadow`. -/
theorem shadowWord_eq (p : List ℕ) (t o : List Bool) : shadowWord p t o = ofShadow p t o := by
  have hs : ∀ t o : List Bool, (shadowWord p t o).signs = List.zipWith (· == ·) t o := by
    intro t
    induction t with
    | nil => exact fun o => by cases o <;> rfl
    | cons a t ih =>
      intro o
      cases o with
      | nil => rfl
      | cons b o =>
        show sameBool a b :: (shadowWord p t o).signs = _
        rw [ih o, sameBool_eq]
        rfl
  refine (SignedWord.mk.injEq _ _ _ _).mpr ⟨?_, hs t o⟩
  rw [image_eq, below_eq, count_eq]
  refine List.map_congr_left fun k _ => ?_
  rw [chordAt_eq, natAt_eq, boolAt_eq, sameBool_eq, bit_eq, blt_eq_decide]
  rfl

/-- `leastOn` is `isLeastOnCycle`. -/
theorem leastOn_eq (f : ℕ → ℕ) (x : ℕ) :
    ∀ fuel y : ℕ, leastOn f x fuel y = isLeastOnCycle f x fuel y
  | 0, _ => rfl
  | fuel + 1, y => by
    show cond (Nat.blt y x) false (cond (Nat.beq y x) true
      (forceNat (f y) (leastOn f x fuel))) = _
    rw [forceNat_eq, leastOn_eq f x fuel, isLeastOnCycle]
    rw [blt_eq_decide, beq_eq_decide]
    split_ifs with h1 h2 <;> simp [*]

/-- The test on cycles depends only on the map below a bound that it keeps. -/
theorem isLeastOnCycle_congr {f g : ℕ → ℕ} {M x : ℕ} (hfg : ∀ y < M, f y = g y)
    (hg : ∀ y < M, g y < M) :
    ∀ fuel y : ℕ, y < M → isLeastOnCycle f x fuel y = isLeastOnCycle g x fuel y
  | 0, _, _ => rfl
  | fuel + 1, y, hy => by
    rw [isLeastOnCycle, isLeastOnCycle, hfg y hy,
      isLeastOnCycle_congr hfg hg fuel (g y) (hg y hy)]

/-- Packed steps count the faces of a shadow. -/
theorem shadowFaces_eq_facesOf {p : List ℕ} {t : List Bool} {P A : ℕ}
    (hp : p.length ≤ 32) (hlt : ∀ k < p.length, p.getD k 0 < p.length)
    (hP : ∀ k < p.length, entry P k = p.getD k 0)
    (hA : ∀ k < p.length,
      entry A k = bit (decide (k < p.getD k 0) == t.getD (chordIndex p k) false)) :
    shadowFaces p t =
      facesOf (packed (image (stepAt P A p.length) (below (2 * p.length)))) p.length := by
  set m := p.length
  have hstep : ∀ x < 2 * m, stepAt P A m x = faceStep p t x ∧ faceStep p t x < 2 * m := by
    intro x hx
    set y := shadowArc m x with hy
    have hym : y < 2 * m := by
      rw [hy, shadowArc]
      split_ifs <;> exact Nat.mod_lt _ (by omega)
    have hy' : cond (Nat.beq (x % 2) 0) ((x + 2 * m - 1) % (2 * m)) ((x + 1) % (2 * m)) = y := by
      rw [hy, shadowArc]
      split_ifs with h <;> simp [beq_eq_decide, h]
    have hk : y / 2 < m := by omega
    constructor
    · show forceNat (cond (Nat.beq (x % 2) 0) ((x + 2 * m - 1) % (2 * m))
        ((x + 1) % (2 * m))) _ = _
      rw [hy', forceNat_eq, forceNat_eq, faceStep, ← hy, shadowTurn]
      show 2 * entry P (y / 2) + bit (!sameBool (Nat.beq (y % 2) 0)
        (Nat.beq (entry A (y / 2)) 1)) = _
      rw [hP _ hk, hA _ hk, sameBool_eq]
      by_cases h : y % 2 = 0 <;>
        cases (decide (y / 2 < p.getD (y / 2) 0) == t.getD (chordIndex p (y / 2)) false) <;>
          simp [h, bit, beq_eq_decide]
    · have := hlt _ hk
      rw [faceStep, ← hy, shadowTurn]
      split_ifs <;> omega
  set l := image (stepAt P A m) (below (2 * m))
  have hl : ∀ x < 2 * m, entry (packed l) x = faceStep p t x := by
    intro x hx
    rw [entry_packed, List.getD_eq_getElem?_getD]
    · simp [l, image_eq, below_eq, hx, (hstep x hx).1]
    · simp only [l, image_eq, below_eq, List.mem_map, List.mem_range]
      rintro a ⟨z, hz, rfl⟩
      have := (hstep z hz).2
      rw [(hstep z hz).1]
      omega
  rw [facesOf, countBelow_eq, shadowFaces]
  refine List.countP_congr fun x hx => ?_
  rw [List.mem_range] at hx
  show _ = true ↔ leastOn (entry (packed l)) x (2 * m) (entry (packed l) x) = true
  rw [leastOn_eq, hl x hx, isLeastOnCycle_congr hl (fun y hy => (hstep y hy).2) _ _ (hstep x hx).2]

/-- The counted index of a member of a filtered range. -/
theorem getD_filter_range (p : ℕ → Bool) {m k : ℕ} (hk : k < m) (hpk : p k = true) :
    ((List.range m).filter p).getD ((List.range k).countP p) 0 = k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · have hlt : (List.range k).countP p < ((List.range m).filter p).length := by
        rw [← List.countP_eq_length_filter]
        calc (List.range k).countP p < (List.range (k + 1)).countP p := by
              simp [List.range_succ, hpk]
          _ ≤ _ := (List.range_sublist.2 h).countP_le
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD,
        ih h]
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right List.countP_eq_length_filter.symm.le]
      simp [List.countP_eq_length_filter, hpk]

/-- The senses read off a word are those of its shadow. -/
theorem agree_eq {W : SignedWord} (hv : W.Valid) {k : ℕ} (hk : k < W.word.length) :
    W.pairing.getD k 0 < W.word.length ∧
      (decide (k < W.pairing.getD k 0) ==
          W.senses.getD (chordIndex W.pairing k) false) =
        (W.signs.getD (W.word.getD k 0 / 2) false == decide (W.word.getD k 0 % 2 = 1)) := by
  have hnd : W.word.Nodup := hv.nodup_iff.2 List.nodup_range
  have hlen : W.word.length = 2 * W.size := hv.length_eq.trans List.length_range
  set w := W.word with hw
  set q := W.pairing with hq
  have hget : ∀ j < w.length, q.getD j 0 =
      w.idxOf (if w.getD j 0 % 2 = 0 then w.getD j 0 + 1 else w.getD j 0 - 1) := fun j hj => by
    simp [hq, pairing, ← hw, List.getD_eq_getElem?_getD, hj]
  -- the partner of a position
  have hmem : ∀ j < w.length, (if w.getD j 0 % 2 = 0 then w.getD j 0 + 1 else w.getD j 0 - 1) ∈ w :=
    fun j hj => by
      have hj' : w.getD j 0 ∈ w := by simp [List.getD_eq_getElem?_getD, hj]
      have := List.mem_range.1 (hv.mem_iff.1 hj')
      refine hv.mem_iff.2 (List.mem_range.2 ?_)
      split_ifs <;> omega
  have hval : ∀ j < w.length, q.getD j 0 < w.length ∧
      w.getD (q.getD j 0) 0 = if w.getD j 0 % 2 = 0 then w.getD j 0 + 1 else w.getD j 0 - 1 :=
    fun j hj => by
      have h := List.idxOf_lt_length_of_mem (hmem j hj)
      rw [hget j hj]
      refine ⟨h, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      exact List.getElem_idxOf h
  obtain ⟨hl, hwl⟩ := hval k hk
  set l := q.getD k 0 with hldef
  have hll : q.getD l 0 = k := by
    rw [hget l hl, hwl]
    have e : (if (if w.getD k 0 % 2 = 0 then w.getD k 0 + 1 else w.getD k 0 - 1) % 2 = 0
        then (if w.getD k 0 % 2 = 0 then w.getD k 0 + 1 else w.getD k 0 - 1) + 1
        else (if w.getD k 0 % 2 = 0 then w.getD k 0 + 1 else w.getD k 0 - 1) - 1) = w.getD k 0 := by
      split_ifs <;> omega
    rw [e]
    simpa [List.getD_eq_getElem?_getD, hk] using hnd.idxOf_getElem k hk
  have hkl : l ≠ k := fun h => by
    rw [h] at hwl
    split_ifs at hwl <;> omega
  refine ⟨hl, ?_⟩
  have hqlen : q.length = w.length := by simp [hq, pairing, ← hw]
  -- the senses at a first visit
  have hfirst : ∀ j < w.length, j < q.getD j 0 → W.senses.getD (chordIndex q j) false =
      (W.signs.getD (w.getD j 0 / 2) false == decide (w.getD j 0 % 2 = 1)) := fun j hj hjq => by
    have hc : chordIndex q j = (List.range j).countP fun i => i < q.getD i 0 := by
      rw [chordIndex, min_eq_left hjq.le]
    have hlt : chordIndex q j < ((List.range w.length).filter fun i => i < q.getD i 0).length := by
      rw [hc, ← List.countP_eq_length_filter]
      calc (List.range j).countP (fun i => i < q.getD i 0)
          < (List.range (j + 1)).countP (fun i => i < q.getD i 0) := by
            simp only [List.getD_eq_getElem?_getD] at hjq ⊢
            simp [List.range_succ, hjq]
        _ ≤ _ := (List.range_sublist.2 hj).countP_le
    have hj' := getD_filter_range (fun i => decide (i < q.getD i 0)) hj (by simpa using hjq)
    rw [← hc] at hj'
    rw [senses, ← hw, ← hq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hj'
    simp only [Option.map_some, Option.getD_some] at hj' ⊢
    rw [hj']
  rcases lt_or_gt_of_ne hkl with h | h
  · -- the second visit
    have e := hfirst l hl (by rw [hll]; exact h)
    have hc : chordIndex q k = chordIndex q l := by
      rw [chordIndex, chordIndex, hll, ← hldef, min_comm]
    rw [hc, e, decide_eq_false (not_lt.2 h.le), hwl]
    rcases Nat.mod_two_eq_zero_or_one (w.getD k 0) with hp | hp <;>
      simp only [hp, reduceIte, one_ne_zero]
    · rw [show (w.getD k 0 + 1) / 2 = w.getD k 0 / 2 by omega,
        show (w.getD k 0 + 1) % 2 = 1 by omega]
      cases W.signs.getD (w.getD k 0 / 2) false <;> simp
    · rw [show (w.getD k 0 - 1) / 2 = w.getD k 0 / 2 by omega,
        show (w.getD k 0 - 1) % 2 = 0 by omega]
      cases W.signs.getD (w.getD k 0 / 2) false <;> simp
  · rw [hfirst k hk h, decide_eq_true h]
    simp

/-- An accepted word is planar. -/
theorem isPlanarWord_of_planarWord {W : SignedWord} (h : planarWord W = true) :
    W.IsPlanarWord := by
  simp only [planarWord, forceNat_eq, count_eq] at h
  set n := W.signs.length with hn
  rw [Bool.cond_false_right, Bool.and_eq_true, Bool.cond_false_right, Bool.and_eq_true,
    Nat.beq_eq, Nat.beq_eq] at h
  obtain ⟨⟨hlen, hbits⟩, hrest⟩ := h
  change W.word.length = 2 * n at hlen
  change bitsOf W.word = 1 <<< (2 * n) - 1 at hbits
  have hall : List.range (2 * n) ⊆ W.word := fun j hj => by
    rw [List.mem_range] at hj
    rw [← testBit_bitsOf, hbits, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    simpa using hj
  have hv : W.Valid :=
    ((List.subperm_of_subset List.nodup_range hall).perm_of_length_le (by simp [hlen])).symm
  refine ⟨hv, ?_⟩
  by_cases hn0 : n = 0
  · exact Or.inl hn0
  right
  rw [show Nat.beq n 0 = false by simp [beq_eq_decide, hn0], cond_false,
    Bool.cond_false_right, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hrest
  obtain ⟨hm32, hfaces⟩ := hrest
  change 2 * n ≤ 32 at hm32
  have hnd : W.word.Nodup := hv.nodup_iff.2 List.nodup_range
  have hlt : ∀ a ∈ W.word, a < 2 * n := fun a ha => List.mem_range.1 (hv.mem_iff.1 ha)
  have hplen : W.pairing.length = W.word.length := by simp [pairing]
  have hpl : ∀ a ∈ W.word, entry (positions W.word 0)
      (cond (Nat.beq (Nat.mod a 2) 0) (Nat.add a 1) (Nat.sub a 1)) =
        W.word.idxOf (if a % 2 = 0 then a + 1 else a - 1) := fun a ha => by
    have := hlt a ha
    rw [show cond (Nat.beq (Nat.mod a 2) 0) (Nat.add a 1) (Nat.sub a 1) =
        if a % 2 = 0 then a + 1 else a - 1 from by
      by_cases h : a % 2 = 0 <;> simp [h, beq_eq_decide, show Nat.mod a 2 = a % 2 from rfl],
      entry_positions _ _ _ hnd (by omega), if_pos (hall (List.mem_range.2 (by
        split_ifs <;> omega))), Nat.zero_add]
  have hP : packed (image (fun x => entry (positions W.word 0)
      (cond (Nat.beq (Nat.mod x 2) 0) (Nat.add x 1) (Nat.sub x 1))) W.word) =
      packed W.pairing := by
    rw [image_eq, pairing, List.map_congr_left hpl]
  rw [hP] at hfaces
  have hs : ∀ c, entry (packed (image bit W.signs)) c = bit (W.signs.getD c false) := fun c => by
    rw [entry_packed _ _ (by
      simp only [image_eq, List.mem_map]
      rintro a ⟨b, -, rfl⟩
      exact (bit_lt b).trans (by norm_num)), image_eq]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases W.signs[c]? <;> rfl
  rw [IsPlanarShadow, shadowFaces_eq_facesOf (P := packed W.pairing)
    (A := packed (image (fun x => bit (sameBool
      (Nat.beq (entry (packed (image bit W.signs)) (Nat.div x 2)) 1)
      (Nat.beq (Nat.mod x 2) 1))) W.word)) (by omega) (fun k hk => ?_) (fun k _ => ?_)
    fun k hk => ?_]
  · rw [hplen, hlen]
    exact hfaces
  · exact hplen ▸ (agree_eq hv (hplen ▸ hk)).1
  · refine entry_packed _ _ fun a ha => ?_
    simp only [pairing, List.mem_map] at ha
    obtain ⟨b, -, rfl⟩ := ha
    have := List.idxOf_le_length (l := W.word)
      (a := if b % 2 = 0 then b + 1 else b - 1)
    omega
  · have hk' : k < W.word.length := hplen ▸ hk
    rw [(agree_eq hv hk').2, entry_packed _ _ (by
      simp only [image_eq, List.mem_map]
      rintro a ⟨b, -, rfl⟩
      exact (bit_lt _).trans (by norm_num))]
    simp only [image_eq] at hs
    simp only [image_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some, hs, sameBool_eq,
      show Nat.mod W.word[k] 2 = W.word[k] % 2 from rfl,
      show Nat.div W.word[k] 2 = W.word[k] / 2 from rfl]
    refine congrArg bit ?_
    rw [← List.getD_eq_getElem?_getD]
    cases W.signs.getD (W.word[k] / 2) false <;>
      rcases Nat.mod_two_eq_zero_or_one W.word[k] with h | h <;> simp [h, bit, beq_eq_decide]

/-! ### Moves -/

/-- `nextVisit`, by the recursors. -/
def visitAfter (w : List ℕ) (x : ℕ) : ℕ :=
  natAt w (Nat.mod (Nat.add (position w x) 1) (count w))

/-- `adjacentVisits`, by the recursors. -/
def neighbours (w : List ℕ) (x y : ℕ) : Bool :=
  cond (Nat.beq (visitAfter w x) y) true (Nat.beq (visitAfter w y) x)

/-- `isLoopAt`, by the recursors. -/
def loopAt (W : SignedWord) (c : ℕ) : Bool :=
  cond (Nat.blt c (count W.signs))
    (neighbours W.word (Nat.mul 2 c) (Nat.add (Nat.mul 2 c) 1)) false

/-- `isBigonAt`, by the recursors. -/
def bigonAt (W : SignedWord) (c d : ℕ) : Bool :=
  forceNat (count W.signs) fun n =>
  cond (cond (Nat.blt c n) (cond (Nat.blt d n) (!Nat.beq c d) false) false)
    (cond (sameBool (boolAt W.signs c) (boolAt W.signs d)) false
      (cond (neighbours W.word (Nat.add (Nat.mul 2 c) 1) (Nat.add (Nat.mul 2 d) 1))
        (neighbours W.word (Nat.mul 2 c) (Nat.mul 2 d)) false)) false

/-- `isTriangleAt`, by the recursors. -/
def triangleAt (W : SignedWord) (tm tb mb : ℕ) : Bool :=
  forceNat (count W.signs) fun n =>
  forceNat (visitAfter W.word (Nat.add (Nat.mul 2 tm) 1)) fun a =>
  forceNat (visitAfter W.word (Nat.mul 2 tm)) fun b =>
  forceNat (visitAfter W.word (Nat.mul 2 tb)) fun c =>
  cond (cond (Nat.blt tm n) (cond (Nat.blt tb n) (cond (Nat.blt mb n)
      (cond (Nat.beq tm tb) false (cond (Nat.beq tb mb) false (!Nat.beq tm mb))) false) false)
      false)
    (cond (cond (Nat.beq a (Nat.add (Nat.mul 2 tb) 1)) true
        (Nat.beq (visitAfter W.word (Nat.add (Nat.mul 2 tb) 1)) (Nat.add (Nat.mul 2 tm) 1)))
      (cond (cond (Nat.beq b (Nat.add (Nat.mul 2 mb) 1)) true
          (Nat.beq (visitAfter W.word (Nat.add (Nat.mul 2 mb) 1)) (Nat.mul 2 tm)))
        (cond (cond (Nat.beq c (Nat.mul 2 mb)) true
            (Nat.beq (visitAfter W.word (Nat.mul 2 mb)) (Nat.mul 2 tb)))
          (cond (sameBool
              (sameBool (Nat.beq b (Nat.add (Nat.mul 2 mb) 1)) (Nat.beq c (Nat.mul 2 mb)))
              (sameBool (boolAt W.signs tm) (boolAt W.signs tb)))
            (sameBool
              (sameBool (Nat.beq a (Nat.add (Nat.mul 2 tb) 1))
                (Nat.beq b (Nat.add (Nat.mul 2 mb) 1)))
              (sameBool (boolAt W.signs tb) (boolAt W.signs mb))) false) false) false) false) false

/-- `renumber`, by the recursors. -/
def renumbered (W : SignedWord) (ord : List ℕ) : SignedWord where
  word := image (fun x => Nat.add (Nat.mul 2 (position ord (Nat.div x 2))) (Nat.mod x 2))
    (keep (fun x => occurs ord (Nat.div x 2)) W.word)
  signs := image (boolAt W.signs) ord

/-- `erase`, by the recursors. -/
def erased (W : SignedWord) (cs : List ℕ) : SignedWord :=
  evalNats (keep (fun c => !occurs cs c) (below (count W.signs))) (renumbered W)

/-- `turned`, by the recursors. -/
def turnedWord (W : SignedWord) (r : ℕ) : SignedWord :=
  evalNats (W.word.rotate r) fun w =>
  evalNats (List.rec [] (fun c _ ih => c :: keep (fun y => !Nat.beq y c) ih)
    (image (fun x => Nat.div x 2) w)) fun ord =>
  renumbered ⟨w, W.signs⟩ ord

/-- `slideVisit`, by the recursors. -/
def slideEntry (tm tb mb x : ℕ) : ℕ :=
  cond (Nat.beq x (2 * tm + 1)) (2 * tb + 1) (cond (Nat.beq x (2 * tb + 1)) (2 * tm + 1)
    (cond (Nat.beq x (2 * tm)) (2 * mb + 1) (cond (Nat.beq x (2 * mb + 1)) (2 * tm)
      (cond (Nat.beq x (2 * tb)) (2 * mb) (cond (Nat.beq x (2 * mb)) (2 * tb) x)))))

/-- Whether a word of a witness exists and passes a test, by the recursors. -/
def moveTest (W : SignedWord) (m : Move) (k : SignedWord → Bool) : Bool :=
  Move.rec (motive := fun _ => Bool)
    (fun c => cond (loopAt W c) (evalWord (erased W [c]) k) false)
    (fun c d => cond (bigonAt W c d) (evalWord (erased W [c, d]) k) false)
    (fun j u s => evalWord (W.withLoop j u s) fun V =>
      forceNat (count W.signs) fun n =>
      cond (cond (loopAt V n) (sameWord (erased V [n]) W) false) (k V) false)
    (fun j l a s => evalWord (W.withBigon j l a s) fun V =>
      forceNat (count W.signs) fun n =>
      cond (cond (bigonAt V n (n + 1)) (sameWord (erased V [n, n + 1]) W) false) (k V) false)
    (fun tm tb mb => cond (triangleAt W tm tb mb)
      (evalWord ⟨image (slideEntry tm tb mb) W.word, W.signs⟩ k) false)
    (fun r => evalWord (turnedWord W r) k) m

/-- Whether a chain is accepted and ends at a word that passes a test, by the recursor. -/
def chainTest (ms : List Move) (W : SignedWord) (k : SignedWord → Bool) : Bool :=
  List.rec (motive := fun _ => SignedWord → Bool) k
    (fun m _ r W => moveTest W m fun V => cond (planarWord V) (r V) false) ms W

/-- Whether some bigon can be taken out and leaves a word that passes a test, by the recursors. -/
def bigonTest (W : SignedWord) (k : SignedWord → Bool) : Bool :=
  forceNat (count W.word) fun m => forceNat (packed W.word) fun e =>
  any (fun j =>
      cond (Nat.beq (Nat.mod (entry e j) 2) 1)
        (cond (Nat.beq (Nat.mod (entry e (Nat.mod (Nat.add j 1) m)) 2) 1)
          (forceNat (Nat.div (entry e j) 2) fun c =>
            forceNat (Nat.div (entry e (Nat.mod (Nat.add j 1) m)) 2) fun d =>
            chainTest [.eraseBigon c d] W k) false) false)
    (below m)

/-- `visitAfter` is `nextVisit`. -/
theorem visitAfter_eq (W : SignedWord) (x : ℕ) : visitAfter W.word x = W.nextVisit x := by
  rw [visitAfter, natAt_eq, position_eq, count_eq]
  rfl

/-- `neighbours` is `adjacentVisits`. -/
theorem neighbours_eq (W : SignedWord) (x y : ℕ) :
    neighbours W.word x y = W.adjacentVisits x y := by
  rw [neighbours, visitAfter_eq, visitAfter_eq, beq_eq_beq, beq_eq_beq, Bool.cond_true_left]
  rfl

/-- `loopAt` is `isLoopAt`. -/
theorem loopAt_eq (W : SignedWord) (c : ℕ) : loopAt W c = W.isLoopAt c := by
  rw [loopAt, count_eq, blt_eq_decide, neighbours_eq, Bool.cond_false_right]
  rfl

/-- `bigonAt` is `isBigonAt`. -/
theorem bigonAt_eq (W : SignedWord) (c d : ℕ) : bigonAt W c d = W.isBigonAt c d := by
  simp only [bigonAt, forceNat_eq, count_eq, blt_eq_decide, neighbours_eq, sameBool_eq,
    boolAt_eq, beq_eq_beq, isBigonAt, size, bne, Bool.cond_false_right, Bool.cond_false_left,
    Bool.decide_and, ne_eq, decide_not, Bool.and_assoc]
  rfl

/-- `triangleAt` is `isTriangleAt`. -/
theorem triangleAt_eq (W : SignedWord) (tm tb mb : ℕ) :
    triangleAt W tm tb mb = W.isTriangleAt tm tb mb := by
  simp only [triangleAt, forceNat_eq, count_eq, blt_eq_decide, visitAfter_eq, sameBool_eq,
    boolAt_eq, beq_eq_beq, isTriangleAt, size, Bool.cond_false_right, Bool.cond_false_left,
    Bool.cond_true_left, Bool.decide_and, ne_eq, decide_not, Bool.and_assoc]
  rfl

/-- `renumbered` is `renumber`. -/
theorem renumbered_eq (W : SignedWord) (ord : List ℕ) : renumbered W ord = W.renumber ord := by
  simp only [renumbered, renumber, image_eq, keep_eq, position_eq, occurs_eq,
    show boolAt W.signs = fun c => W.signs.getD c false from funext (boolAt_eq W.signs)]
  rfl

/-- `erased` is `erase`. -/
theorem erased_eq (W : SignedWord) (cs : List ℕ) : erased W cs = W.erase cs := by
  simp only [erased, evalNats_eq, renumbered_eq, keep_eq, below_eq, count_eq, occurs_eq]
  rfl

/-- `turnedWord` is `turned`. -/
theorem turnedWord_eq (W : SignedWord) (r : ℕ) : turnedWord W r = W.turned r := by
  have h : ∀ l : List ℕ,
      (List.rec [] (fun c _ ih => c :: keep (fun y => !Nat.beq y c) ih) l : List ℕ) =
        firstVisits l := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      show c :: keep _ _ = _
      rw [ih, keep_eq, firstVisits]
      simp only [beq_eq_beq]
      rfl
  simp only [turnedWord, evalNats_eq, renumbered_eq, h, image_eq]
  rfl

/-- `slideEntry` is `slideVisit`. -/
theorem slideEntry_eq (tm tb mb x : ℕ) : slideEntry tm tb mb x = slideVisit tm tb mb x := by
  simp only [slideEntry, slideVisit, beq_eq_decide, Bool.cond_decide]

/-- The test of a witness is the test of the word of the witness. -/
theorem moveTest_eq (W : SignedWord) (m : Move) (k : SignedWord → Bool) :
    moveTest W m k = (W.move? m).elim false k := by
  cases m with
  | eraseLoop c =>
    show cond (loopAt W c) (evalWord (erased W [c]) k) false = _
    rw [loopAt_eq, erased_eq, evalWord_eq, move?]
    cases W.isLoopAt c <;> rfl
  | eraseBigon c d =>
    show cond (bigonAt W c d) (evalWord (erased W [c, d]) k) false = _
    rw [bigonAt_eq, erased_eq, evalWord_eq, move?]
    cases W.isBigonAt c d <;> rfl
  | insertLoop j u s =>
    simp only [moveTest, evalWord_eq, forceNat_eq, count_eq, loopAt_eq, erased_eq,
      Bool.cond_false_right, move?, apply_ite (fun v : Option SignedWord => v.elim false k),
      Option.elim_some,
      Option.elim_none]
    have := sameWord_iff ((W.withLoop j u s).erase [W.size]) W
    split_ifs with h <;> simp_all [size]
  | insertBigon j l a s =>
    simp only [moveTest, evalWord_eq, forceNat_eq, count_eq, bigonAt_eq, erased_eq,
      Bool.cond_false_right, move?, apply_ite (fun v : Option SignedWord => v.elim false k),
      Option.elim_some,
      Option.elim_none]
    have := sameWord_iff ((W.withBigon j l a s).erase [W.size, W.size + 1]) W
    split_ifs with h <;> simp_all [size]
  | slide tm tb mb =>
    show cond (triangleAt W tm tb mb)
      (evalWord ⟨image (slideEntry tm tb mb) W.word, W.signs⟩ k) false = _
    rw [triangleAt_eq, evalWord_eq, image_eq, move?,
      show slideEntry tm tb mb = slideVisit tm tb mb from funext (slideEntry_eq tm tb mb)]
    cases W.isTriangleAt tm tb mb <;> rfl
  | turn r =>
    show evalWord (turnedWord W r) k = _
    rw [evalWord_eq, turnedWord_eq]
    rfl

/-- An accepted chain is one of the checker of the moves. -/
theorem exists_chainEnd?_of_chainTest (k : SignedWord → Bool) :
    ∀ (ms : List Move) (W : SignedWord), chainTest ms W k = true →
      ∃ V, chainEnd? W ms = some V ∧ k V = true
  | [], W, h => ⟨W, rfl, h⟩
  | m :: ms, W, h => by
    change moveTest W m (fun V => cond (planarWord V) (chainTest ms V k) false) = true at h
    rw [moveTest_eq] at h
    cases hm : W.move? m with
    | none => simp [hm] at h
    | some V =>
      simp only [hm, Option.elim_some, Bool.cond_false_right, Bool.and_eq_true] at h
      obtain ⟨V', hV', hk⟩ := exists_chainEnd?_of_chainTest k ms V h.2
      refine ⟨V', ?_, hk⟩
      simp [chainEnd?, step?, hm, Option.filter, isPlanarWord_of_planarWord h.1, hV']

/-- A word that passes the search for a bigon has a chain. -/
theorem exists_chainEnd?_of_bigonTest {W : SignedWord} {k : SignedWord → Bool}
    (h : bigonTest W k = true) : ∃ ms V, chainEnd? W ms = some V ∧ k V = true := by
  simp only [bigonTest, forceNat_eq, any_eq, Bool.cond_false_right, List.any_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨_, -, -, -, h⟩ := h
  exact ⟨_, exists_chainEnd?_of_chainTest k _ W h⟩

/-! ### Rows of a table -/

/-- The chain of moves that a row gives for a choice of upper strands, by the recursor. -/
def chainOf (l : List (List Bool × List Move)) (o : List Bool) : List Move :=
  List.rec [] (fun e _ r => cond (sameBools e.1 o) e.2 r) l

/-- Whether a word has fewer than `n` crossings or is one of the targets. -/
def isSettled (n : ℕ) (targets : List SignedWord) (V : SignedWord) : Bool :=
  cond (Nat.blt (count V.signs) n) true (any (sameWord V) targets)

/-- **The test of a row.** For every choice of upper strands some bigon can be taken out, or the
chain of the row leads to fewer than `n` crossings or to a target. -/
def rowTest (n : ℕ) (targets : List SignedWord)
    (row : (List ℕ × List Bool) × List (List Bool × List Move)) : Bool :=
  every (fun o => evalWord (shadowWord row.1.1 row.1.2 o) fun W =>
    cond (bigonTest W (isSettled n targets)) true
      (chainTest (chainOf row.2 o) W (isSettled n targets))) (boolLists n)

/-- A table of accepted rows with all shadows has a chain for every choice of upper strands. -/
theorem exists_chainEnd?_of_rowTest {n : ℕ} {targets : List SignedWord}
    {table : List ((List ℕ × List Bool) × List (List Bool × List Move))}
    (hall : ∀ s ∈ shadows n, s ∈ table.map Prod.fst)
    (hrows : ∀ row ∈ table, rowTest n targets row = true) {p : List ℕ} {t o : List Bool}
    (hs : (p, t) ∈ shadows n) (ho : o.length = n) :
    ∃ ms V, chainEnd? (ofShadow p t o) ms = some V ∧ (V.size < n ∨ V ∈ targets) := by
  obtain ⟨row, hrow, hfst⟩ := List.mem_map.1 (hall _ hs)
  have h := hrows row hrow
  rw [rowTest, every_eq, List.all_eq_true] at h
  have h := h o (ho ▸ mem_boolLists o)
  rw [evalWord_eq, shadowWord_eq, hfst, Bool.cond_true_left, Bool.or_eq_true] at h
  have key : ∀ V, isSettled n targets V = true → V.size < n ∨ V ∈ targets := fun V hV => by
    rw [isSettled, Bool.cond_true_left, Bool.or_eq_true, blt_eq_decide, decide_eq_true_eq,
      count_eq, any_eq, List.any_eq_true] at hV
    refine hV.imp id ?_
    rintro ⟨T, hT, hVT⟩
    exact (sameWord_iff V T).1 hVT ▸ hT
  rcases h with h | h
  · obtain ⟨ms, V, hV, hk⟩ := exists_chainEnd?_of_bigonTest h
    exact ⟨ms, V, hV, key V hk⟩
  · obtain ⟨V, hV, hk⟩ := exists_chainEnd?_of_chainTest _ _ _ h
    exact ⟨_, V, hV, key V hk⟩

end VolumeConjecture.Expansion.SignedWord.KernelChecker
