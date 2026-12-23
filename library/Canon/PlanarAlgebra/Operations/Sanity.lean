/-
Tests for the operations on tangles.
-/
import Canon.PlanarAlgebra.Operations
import Canon.Lemmas.PlanarAlgebra.TangleEval
import Canon.Lemmas.PlanarAlgebra.Closures
import Canon.Lemmas.PlanarAlgebra.AddStrandInjective

/-!
# Tests for the operations on tangles

The lists of slices of the named tangles, the isotopies between them (the relations of
Temperley and Lieb, closing a string that was added, closing on both sides), their values under
the tensor evaluation, and the tangles that this evaluation tells apart.
-/

namespace PlanarAlgebraB

namespace OperationsSanity

open WordCalc Tensor

universe u

variable {L : ℕ → Type u}

/-! ### Isotopies used below -/

/-- Moving a slice no string to the right does not change it. -/
theorem shift_zero (g : Slice L) : g.shift 0 = g := by
  rcases g with ⟨i, t⟩
  show (0 + i, t) = (i, t)
  rw [Nat.zero_add]

/-- Moving a slice one string to the right twice moves it two strings to the right. -/
theorem shift_one_shift_one (g : Slice L) : (g.shift 1).shift 1 = g.shift 2 := by
  rcases g with ⟨i, t⟩
  show (1 + (1 + i), t) = (2 + i, t)
  rw [← Nat.add_assoc]

/-- Equal lists of slices give the same tangle. -/
theorem ofWord_congr {s : Bool} {a b : ℕ} {w w' : List (Slice L)} (e : w = w')
    (h : Valid s a w b) (h' : Valid s a w' b) : TangleB.ofWord w h = TangleB.ofWord w' h' := by
  subst e
  rfl

/-- A cap at the far right may be moved from above a block of slices to below it. -/
theorem ofWord_cap_append {s : Bool} {a b c : ℕ} (u t : List (Slice L)) (hu : Valid s a u b)
    (h : Valid s a (Slice.cap a :: (u ++ t)) c) (h' : Valid s a (u ++ Slice.cap b :: t) c) :
    TangleB.ofWord (Slice.cap a :: (u ++ t)) h = TangleB.ofWord (u ++ Slice.cap b :: t) h' := by
  have e : u.map (Slice.shift 0) = u := by
    rw [List.map_congr_left fun g _ => shift_zero g, List.map_id']
  have key := IsotopicB.block_up (s := s) (a := a) (b := c) u 0 0 (Sum.inl true) hu [] t
  rw [e] at key
  have e₁ : [] ++ (u ++ [((0 + b + 0, Sum.inl true) : Slice L)]) ++ t = u ++ Slice.cap b :: t := by
    simp [Slice.cap]
  have e₂ : [] ++ (((0 + a + 0, Sum.inl true) : Slice L) :: u) ++ t = Slice.cap a :: (u ++ t) := by
    simp [Slice.cap]
  rw [e₁, e₂] at key
  exact ((key h').ofWord_eq h' h).symm

/-! ### A string added on the right -/

/-- Adding a string on the right keeps the list of slices. -/
theorem addStrand_ofWord {s : Bool} {a b : ℕ} (w : List (Slice L)) (h : Valid s a w b)
    (h' : Valid s (a + 1) w (b + 1)) : (TangleB.ofWord w h).addStrand = TangleB.ofWord w h' :=
  rfl

/-- Adding a string to the identity tangle gives the identity tangle. -/
theorem addStrand_one {s : Bool} {k : ℕ} : (1 : TangleB L s k k).addStrand = 1 :=
  rfl

/-- Adding a string is compatible with stacking. -/
theorem addStrand_mul {s : Bool} {k : ℕ} (T T' : TangleB L s k k) :
    (T * T').addStrand = T.addStrand * T'.addStrand := by
  obtain ⟨w, h⟩ := T
  obtain ⟨w', h'⟩ := T'
  rfl

/-- Adding a string on the right of `E i` gives `E i` on one more string. -/
theorem addStrand_jonesE {s : Bool} {k i : ℕ} (hi : 1 ≤ i) (hk : i + 1 ≤ k) :
    (TangleB.jonesE k i : TangleB L s k k).addStrand = TangleB.jonesE (k + 1) i := by
  unfold TangleB.jonesE
  rw [dif_pos ⟨hi, hk⟩, dif_pos ⟨hi, Nat.le_succ_of_le hk⟩]
  rfl

/-- Adding a string on the right is injective: two tangles that are equal after a string is
added on their right are equal. -/
theorem addStrand_injective {s : Bool} {a b : ℕ} :
    Function.Injective (TangleB.addStrand : TangleB L s a b → TangleB L s (a + 1) (b + 1)) :=
  TangleB.addStrand_injective

/-! ### A single box -/

/-- The box tangle is the class of the list with the one box, at the far left. -/
theorem box_eq_ofWord {k : ℕ} (x : L k) (h : Valid false k [Slice.box 0 x] k) :
    TangleB.box x = TangleB.ofWord [Slice.box 0 x] h :=
  rfl

/-- The product of two boxes is one box above the other. -/
theorem box_mul_box {k : ℕ} (x y : L k) (h : Valid false k [Slice.box 0 x, Slice.box 0 y] k) :
    TangleB.box x * TangleB.box y = TangleB.ofWord [Slice.box 0 x, Slice.box 0 y] h :=
  rfl

/-! ### The generators of Temperley and Lieb -/

/-- `E (j + 1)` is a cup above a cap, both with `j` strings on their left. -/
theorem jonesE_succ {s : Bool} {k j : ℕ} (hk : j + 2 ≤ k)
    (h : Valid s k [Slice.cup j, Slice.cap j] k) :
    (TangleB.jonesE k (j + 1) : TangleB L s k k) = TangleB.ofWord [Slice.cup j, Slice.cap j] h := by
  unfold TangleB.jonesE
  rw [dif_pos ⟨Nat.le_add_left 1 j, hk⟩]
  rfl

/-- There is no `E 0`: the value there is the identity tangle. -/
theorem jonesE_zero {s : Bool} {k : ℕ} : (TangleB.jonesE k 0 : TangleB L s k k) = 1 := by
  unfold TangleB.jonesE
  rw [dif_neg fun h => Nat.not_succ_le_zero 0 h.1]

/-- There is no `E i` on `k` strings for `k ≤ i`: the value there is the identity tangle. -/
theorem jonesE_of_le {s : Bool} {k i : ℕ} (h : k ≤ i) :
    (TangleB.jonesE k i : TangleB L s k k) = 1 := by
  unfold TangleB.jonesE
  rw [dif_neg fun h' => Nat.not_succ_le_self i (Nat.le_trans h'.2 h)]

/-- `E i * E (i + 1) * E i = E i`. -/
theorem jonesE_mul_succ_mul {s : Bool} {k j : ℕ} (hk : j + 3 ≤ k) :
    (TangleB.jonesE k (j + 1) * TangleB.jonesE k (j + 2) * TangleB.jonesE k (j + 1) :
      TangleB L s k k) = TangleB.jonesE k (j + 1) := by
  have h₁ : Valid (L := L) s k [Slice.cup j, Slice.cap j] k := valid_cup_cap s (by omega)
  have h₂ : Valid (L := L) s k [Slice.cup (j + 1), Slice.cap (j + 1)] k :=
    valid_cup_cap s (by omega)
  have e₂ : (TangleB.jonesE k (j + 2) : TangleB L s k k) = _ := jonesE_succ (j := j + 1) hk h₂
  rw [jonesE_succ (by omega) h₁, e₂]
  have h₃ : Valid (L := L) s k
      [Slice.cup j, Slice.cap (j + 1), Slice.cup j, Slice.cap j] k := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  exact (TangleB.ofWord_eq_of_step ((h₁.append h₂).append h₁) h₃
    ⟨[Slice.cup j], [Slice.cap (j + 1), Slice.cup j, Slice.cap j], _, [], rfl, rfl,
      Or.inl ⟨⟨j, Or.inl rfl⟩, rfl⟩⟩).trans
    (TangleB.ofWord_eq_of_step h₃ h₁
      ⟨[Slice.cup j], [Slice.cap j], _, [], rfl, rfl, Or.inl ⟨⟨j, Or.inr rfl⟩, rfl⟩⟩)

/-- `E (i + 1) * E i * E (i + 1) = E (i + 1)`. -/
theorem jonesE_succ_mul_mul {s : Bool} {k j : ℕ} (hk : j + 3 ≤ k) :
    (TangleB.jonesE k (j + 2) * TangleB.jonesE k (j + 1) * TangleB.jonesE k (j + 2) :
      TangleB L s k k) = TangleB.jonesE k (j + 2) := by
  have h₁ : Valid (L := L) s k [Slice.cup j, Slice.cap j] k := valid_cup_cap s (by omega)
  have h₂ : Valid (L := L) s k [Slice.cup (j + 1), Slice.cap (j + 1)] k :=
    valid_cup_cap s (by omega)
  have e₂ : (TangleB.jonesE k (j + 2) : TangleB L s k k) = _ := jonesE_succ (j := j + 1) hk h₂
  rw [jonesE_succ (by omega) h₁, e₂]
  have h₃ : Valid (L := L) s k
      [Slice.cup (j + 1), Slice.cap j, Slice.cup (j + 1), Slice.cap (j + 1)] k := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  exact (TangleB.ofWord_eq_of_step ((h₂.append h₁).append h₂) h₃
    ⟨[Slice.cup (j + 1)], [Slice.cap j, Slice.cup (j + 1), Slice.cap (j + 1)], _, [], rfl, rfl,
      Or.inl ⟨⟨j, Or.inr rfl⟩, rfl⟩⟩).trans
    (TangleB.ofWord_eq_of_step h₃ h₂
      ⟨[Slice.cup (j + 1)], [Slice.cap (j + 1)], _, [], rfl, rfl, Or.inl ⟨⟨j, Or.inl rfl⟩, rfl⟩⟩)

/-- `E i` and `E j` commute when `i + 2 ≤ j`. -/
theorem jonesE_comm_far {s : Bool} {k a d : ℕ} (hk : a + 2 + d + 2 ≤ k) :
    (TangleB.jonesE k (a + 1) * TangleB.jonesE k (a + 2 + d + 1) : TangleB L s k k) =
      TangleB.jonesE k (a + 2 + d + 1) * TangleB.jonesE k (a + 1) := by
  have h₁ : Valid (L := L) s k [Slice.cup a, Slice.cap a] k := valid_cup_cap s (by omega)
  have h₂ : Valid (L := L) s k [Slice.cup (a + 2 + d), Slice.cap (a + 2 + d)] k :=
    valid_cup_cap s hk
  rw [jonesE_succ (by omega) h₁, jonesE_succ hk h₂]
  have v₁ : Valid (L := L) s k
      [Slice.cup a, Slice.cup (a + 0 + d), Slice.cap a, Slice.cap (a + 2 + d)] k := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  have v₂ : Valid (L := L) s k
      [Slice.cup a, Slice.cup (a + 0 + d), Slice.cap (a + 0 + d), Slice.cap a] k := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  have v₃ : Valid (L := L) s k
      [Slice.cup (a + 2 + d), Slice.cup a, Slice.cap (a + 0 + d), Slice.cap a] k := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  exact (TangleB.ofWord_eq_of_step (h₁.append h₂) v₁
    ⟨[Slice.cup a], [Slice.cap (a + 2 + d)], _, _, rfl, rfl,
      Or.inr (Or.inl ⟨Slice.cap a, Sum.inl false, d, rfl, rfl⟩)⟩).trans
    ((TangleB.ofWord_eq_of_step v₁ v₂
      ⟨[Slice.cup a, Slice.cup (a + 0 + d)], [], _, _, rfl, rfl,
        Or.inr (Or.inl ⟨Slice.cap a, Sum.inl true, d, rfl, rfl⟩)⟩).trans
    ((TangleB.ofWord_eq_of_step v₂ v₃
      ⟨[], [Slice.cap (a + 0 + d), Slice.cap a], _, _, rfl, rfl,
        Or.inr (Or.inl ⟨Slice.cup a, Sum.inl false, d, rfl, rfl⟩)⟩).trans
    (TangleB.ofWord_eq_of_step v₃ (h₂.append h₁)
      ⟨[Slice.cup (a + 2 + d)], [Slice.cap a], _, _, rfl, rfl,
        Or.inr (Or.inl ⟨Slice.cup a, Sum.inl true, d, rfl, rfl⟩)⟩)))

/-- Adding a string on the left of `E 1` gives `E 2` on one more string. -/
theorem addStrandLeft_jonesE {s : Bool} {k : ℕ} :
    (TangleB.jonesE (k + 2) 1 : TangleB L s (k + 2) (k + 2)).addStrandLeft =
      TangleB.jonesE (k + 3) 2 := by
  have h₁ : Valid (L := L) s (k + 2) [Slice.cup 0, Slice.cap 0] (k + 2) :=
    valid_cup_cap s (by omega)
  have h₂ : Valid (L := L) (!s) (k + 3) [Slice.cup 1, Slice.cap 1] (k + 3) :=
    valid_cup_cap _ (by omega)
  have e₁ : (TangleB.jonesE (k + 2) 1 : TangleB L s (k + 2) (k + 2)) = _ :=
    jonesE_succ (j := 0) (by omega) h₁
  have e₂ : (TangleB.jonesE (k + 3) 2 : TangleB L (!s) (k + 3) (k + 3)) = _ :=
    jonesE_succ (j := 1) (by omega) h₂
  rw [e₁, e₂]
  rfl

/-! ### Closing the last string around the right -/

/-- The list of slices of a tangle with its last string closed: a cap at the far right above
the tangle, and a cup at the far right below it. -/
theorem closeRight_ofWord {s : Bool} {a b : ℕ} (w : List (Slice L))
    (h : Valid s (a + 1) w (b + 1)) (h' : Valid s a (Slice.cap a :: (w ++ [Slice.cup b])) b) :
    (TangleB.ofWord w h).closeRight = TangleB.ofWord (Slice.cap a :: (w ++ [Slice.cup b])) h' :=
  rfl

/-- Closing the one string of the identity tangle gives a closed loop. -/
theorem closeRight_one {s : Bool} (h : Valid (L := L) s 0 [Slice.cap 0, Slice.cup 0] 0) :
    (1 : TangleB L s 1 1).closeRight = TangleB.ofWord [Slice.cap 0, Slice.cup 0] h :=
  rfl

/-- Closing the last string of the last `E` gives the identity tangle: the closing string
straightens. -/
theorem closeRight_jonesE {s : Bool} {j : ℕ} :
    (TangleB.jonesE (j + 2) (j + 1) : TangleB L s (j + 2) (j + 2)).closeRight = 1 := by
  have h₁ : Valid (L := L) s (j + 2) [Slice.cup j, Slice.cap j] (j + 2) :=
    valid_cup_cap s (Nat.le_refl _)
  rw [jonesE_succ (Nat.le_refl _) h₁]
  have v₀ : Valid (L := L) s (j + 1)
      [Slice.cap (j + 1), Slice.cup j, Slice.cap j, Slice.cup (j + 1)] (j + 1) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  have v₁ : Valid (L := L) s (j + 1) [Slice.cap j, Slice.cup (j + 1)] (j + 1) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  exact (TangleB.ofWord_eq_of_step v₀ v₁
    ⟨[], [Slice.cap j, Slice.cup (j + 1)], _, [], rfl, rfl,
      Or.inl ⟨⟨j, Or.inr rfl⟩, rfl⟩⟩).trans
    (TangleB.ofWord_eq_of_step (w' := []) v₁ rfl
      ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨j, Or.inl rfl⟩, rfl⟩⟩)

/-- Closing a string that was added gives the tangle with a closed loop on its right. -/
theorem closeRight_addStrand {s : Bool} {a b : ℕ} (T : TangleB L s a b)
    (h : Valid (L := L) s b [Slice.cap b, Slice.cup b] b) :
    T.addStrand.closeRight = T.comp (TangleB.ofWord [Slice.cap b, Slice.cup b] h) := by
  obtain ⟨w, hw⟩ := T
  exact ofWord_cap_append w [Slice.cup b] hw _ _

/-- Closing the last string commutes with multiplication on the top by a tangle with an added
string. -/
theorem closeRight_addStrand_mul {s : Bool} {k : ℕ} (U : TangleB L s k k)
    (T : TangleB L s (k + 1) (k + 1)) : (U.addStrand * T).closeRight = U * T.closeRight := by
  obtain ⟨u, hu⟩ := U
  obtain ⟨t, ht⟩ := T
  have h' : Valid s k (u ++ Slice.cap k :: (t ++ [Slice.cup k])) k :=
    hu.append ⟨Nat.le_refl k, (ht.add_right 1).append ⟨Nat.le_refl (k + 2), rfl⟩⟩
  have e : Slice.cap k :: (u ++ t ++ [Slice.cup k]) = Slice.cap k :: (u ++ (t ++ [Slice.cup k])) := by
    rw [List.append_assoc]
  have h'' : Valid s k (Slice.cap k :: (u ++ (t ++ [Slice.cup k]))) k :=
    ⟨Nat.le_refl k, (hu.add_right 2).append ((ht.add_right 1).append ⟨Nat.le_refl (k + 2), rfl⟩)⟩
  exact (ofWord_congr e _ h'').trans (ofWord_cap_append u (t ++ [Slice.cup k]) hu h'' h')

/-- Closing the last string commutes with multiplication on the bottom by a tangle with an
added string. -/
theorem closeRight_mul_addStrand {s : Bool} {k : ℕ} (T : TangleB L s (k + 1) (k + 1))
    (U : TangleB L s k k) : (T * U.addStrand).closeRight = T.closeRight * U := by
  obtain ⟨u, hu⟩ := U
  obtain ⟨t, ht⟩ := T
  have h₁ : Valid s k (Slice.cap k :: (t ++ u ++ [Slice.cup k])) k :=
    ⟨Nat.le_refl k, ((ht.add_right 1).append (hu.add_right 2)).append ⟨Nat.le_refl (k + 2), rfl⟩⟩
  have h₂ : Valid s k (Slice.cap k :: (t ++ [Slice.cup k]) ++ u) k :=
    Valid.append (w := Slice.cap k :: (t ++ [Slice.cup k]))
      ⟨Nat.le_refl k, (ht.add_right 1).append ⟨Nat.le_refl (k + 2), rfl⟩⟩ hu
  have e : u.map (Slice.shift 0) = u := by
    rw [List.map_congr_left fun g _ => shift_zero g, List.map_id']
  have key := IsotopicB.block_up (s := s) (a := k) (b := k) u 0 0 (Sum.inl false) hu
    (Slice.cap k :: t) []
  rw [e] at key
  have e₁ : Slice.cap k :: t ++ (u ++ [((0 + k + 0, Sum.inl false) : Slice L)]) ++ [] =
      Slice.cap k :: (t ++ u ++ [Slice.cup k]) := by
    simp [Slice.cup]
  have e₂ : Slice.cap k :: t ++ (((0 + k + 0, Sum.inl false) : Slice L) :: u) ++ [] =
      Slice.cap k :: (t ++ [Slice.cup k]) ++ u := by
    simp [Slice.cup]
  rw [e₁, e₂] at key
  exact (key h₁).ofWord_eq h₁ h₂

/-! ### Closing the first string around the left behind a new first string -/

/-- The list of slices of `capLeft`: the tangle is moved two strings to the right, below a cap
and above a cup that have one string on their left. -/
theorem capLeft_ofWord {s : Bool} {a b : ℕ} (w : List (Slice L))
    (h : Valid s (a + 1) w (b + 1))
    (h' : Valid s (a + 1) (Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1])) (b + 1)) :
    (TangleB.ofWord w h).capLeft =
      TangleB.ofWord (Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1])) h' :=
  TangleB.capLeft_ofWord w h

/-- On the identity tangle with one string: a straight string with a closed loop on its
right. -/
theorem capLeft_one {s : Bool} (h : Valid (L := L) s 1 [Slice.cap 1, Slice.cup 1] 1) :
    (1 : TangleB L s 1 1).capLeft = TangleB.ofWord [Slice.cap 1, Slice.cup 1] h :=
  rfl

/-- On the first `E` the result is the identity tangle: the closing string straightens. -/
theorem capLeft_jonesE {s : Bool} {k : ℕ} :
    (TangleB.jonesE (k + 2) 1 : TangleB L s (k + 2) (k + 2)).capLeft = 1 := by
  have h₁ : Valid (L := L) s (k + 2) [Slice.cup 0, Slice.cap 0] (k + 2) :=
    valid_cup_cap s (by omega)
  have e₁ : (TangleB.jonesE (k + 2) 1 : TangleB L s (k + 2) (k + 2)) = _ :=
    jonesE_succ (j := 0) (by omega) h₁
  rw [e₁]
  have v₀ : Valid (L := L) s (k + 2)
      [Slice.cap 1, Slice.cup 2, Slice.cap 2, Slice.cup 1] (k + 2) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  have v₁ : Valid (L := L) s (k + 2) [Slice.cap 2, Slice.cup 1] (k + 2) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  exact (TangleB.ofWord_eq_of_step v₀ v₁
    ⟨[], [Slice.cap 2, Slice.cup 1], _, [], rfl, rfl,
      Or.inl ⟨⟨1, Or.inl rfl⟩, rfl⟩⟩).trans
    (TangleB.ofWord_eq_of_step (w' := []) v₁ rfl
      ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨1, Or.inr rfl⟩, rfl⟩⟩)

/-- `capLeft` closes the first string around the left and then adds a string on the left. -/
theorem capLeft_eq_addStrandLeft_closeLeft {a b : ℕ} (T : TangleB L false (a + 1) (b + 1)) :
    T.capLeft = T.closeLeft.addStrandLeft := by
  obtain ⟨w, hw⟩ := T
  refine ofWord_congr ?_ _ _
  show Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1]) =
    (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])).map (Slice.shift 1)
  rw [List.map_cons, List.map_append, List.map_map]
  congr 2
  exact List.map_congr_left fun g _ => (shift_one_shift_one g).symm

/-- The same when the far left region is shaded. -/
theorem capLeft_eq_addStrandLeft_closeLeft_shaded {a b : ℕ} (T : TangleB L true (a + 1) (b + 1)) :
    T.capLeft = T.closeLeft.addStrandLeft := by
  obtain ⟨w, hw⟩ := T
  refine ofWord_congr ?_ _ _
  show Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1]) =
    (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])).map (Slice.shift 1)
  rw [List.map_cons, List.map_append, List.map_map]
  congr 2
  exact List.map_congr_left fun g _ => (shift_one_shift_one g).symm

/-- The result of `capLeft` has a list of slices that leaves the first string straight. -/
theorem exists_one_le_pos_of_capLeft {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) :
    ∃ (w : List (Slice L)) (h : Valid s (a + 1) w (b + 1)),
      (∀ g ∈ w, 1 ≤ g.pos) ∧ T.capLeft = TangleB.ofWord w h := by
  obtain ⟨w, hw⟩ := T
  refine ⟨Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1]), _, ?_, rfl⟩
  intro g hg
  rw [List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with rfl | ⟨g', -, rfl⟩ | rfl
  · exact Nat.le_refl 1
  · rw [Slice.pos_shift]
    omega
  · exact Nat.le_refl 1

/-- Closing the first string around the left commutes with closing the last string around the
right. -/
theorem capLeft_closeRight {s : Bool} {a b : ℕ} (T : TangleB L s (a + 2) (b + 2)) :
    T.capLeft.closeRight = T.closeRight.capLeft := by
  obtain ⟨w, hw⟩ := T
  have hX : Valid s (a + 5) (w.map (Slice.shift 2)) (b + 5) := (valid_shift_two hw).add_right 1
  have hcaps : Valid (L := L) s (a + 1) [Slice.cap 1, (1 + 2 + a, Sum.inl true)] (a + 5) := by
    simp only [Valid, Slice.Fits, Slice.cap, Slice.top, Slice.bot]
    omega
  have hcups : Valid (L := L) s (b + 5) [Slice.cup 1, (1 + 0 + b, Sum.inl false)] (b + 1) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.top, Slice.bot]
    omega
  have h₁ : Valid s (a + 1) ([] ++ [Slice.cap 1, (1 + 2 + a, Sum.inl true)] ++
      (w.map (Slice.shift 2) ++ [Slice.cup 1, (1 + 0 + b, Sum.inl false)])) (b + 1) :=
    hcaps.append (hX.append hcups)
  have h₁' : Valid s (a + 1) (([Slice.cap 1, (1 + 2 + a, Sum.inl true)] ++
      w.map (Slice.shift 2)) ++ [Slice.cup 1, (1 + 0 + b, Sum.inl false)] ++ []) (b + 1) := by
    simpa using h₁
  have i₁ := IsotopicB.of_exchange (l' := [(1 + 0 + a, Sum.inl true), Slice.cap 1])
    ⟨Slice.cap 1, Sum.inl true, a, rfl, rfl⟩ h₁
  have i₂ := IsotopicB.of_exchange (l' := [(1 + 2 + b, Sum.inl false), Slice.cup 1])
    ⟨Slice.cup 1, Sum.inl false, b, rfl, rfl⟩ h₁'
  have e₁ := i₁.ofWord_eq h₁ (i₁.valid_iff.1 h₁)
  have e₂ := i₂.ofWord_eq h₁' (i₂.valid_iff.1 h₁')
  have e₀ : TangleB.ofWord _ h₁ = TangleB.ofWord _ h₁' := ofWord_congr (by simp) _ _
  have ea : 1 + 0 + a = a + 1 := by omega
  have eb : 1 + 0 + b = b + 1 := by omega
  have ea' : 1 + 2 + a = 2 + (a + 1) := by omega
  have eb' : 1 + 2 + b = 2 + (b + 1) := by omega
  refine (ofWord_congr ?_ _ (i₁.valid_iff.1 h₁)).trans
    (e₁.symm.trans (e₀.trans (e₂.trans (ofWord_congr ?_ (i₂.valid_iff.1 h₁') _))))
  · show Slice.cap (a + 1) :: ((Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1])) ++
      [Slice.cup (b + 1)]) = _
    rw [ea, eb]
    simp [Slice.cap, Slice.cup]
  · show _ = Slice.cap 1 :: ((Slice.cap (a + 1) :: (w ++ [Slice.cup (b + 1)])).map
      (Slice.shift 2) ++ [Slice.cup 1])
    rw [ea', eb']
    simp [Slice.cap, Slice.cup, Slice.shift]

/-! ### Closing the first string around the left, and adding a string on the left -/

/-- Closing the first string of the first `E` around the left gives the identity tangle. -/
theorem closeLeft_jonesE {s : Bool} {k : ℕ} :
    (TangleB.jonesE (k + 2) 1 : TangleB L s (k + 2) (k + 2)).closeLeft = 1 := by
  have h₁ : Valid (L := L) s (k + 2) [Slice.cup 0, Slice.cap 0] (k + 2) :=
    valid_cup_cap s (by omega)
  have e₁ : (TangleB.jonesE (k + 2) 1 : TangleB L s (k + 2) (k + 2)) = _ :=
    jonesE_succ (j := 0) (by omega) h₁
  rw [e₁]
  have v₀ : Valid (L := L) (!s) (k + 1)
      [Slice.cap 0, Slice.cup 1, Slice.cap 1, Slice.cup 0] (k + 1) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  have v₁ : Valid (L := L) (!s) (k + 1) [Slice.cap 1, Slice.cup 0] (k + 1) := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  exact (TangleB.ofWord_eq_of_step v₀ v₁
    ⟨[], [Slice.cap 1, Slice.cup 0], _, [], rfl, rfl,
      Or.inl ⟨⟨0, Or.inl rfl⟩, rfl⟩⟩).trans
    (TangleB.ofWord_eq_of_step (w' := []) v₁ rfl
      ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨0, Or.inr rfl⟩, rfl⟩⟩)

/-- Closing the one string of the identity tangle around the left gives a closed loop whose
outer region has the other shading. -/
theorem closeLeft_one {s : Bool} (h : Valid (L := L) (!s) 0 [Slice.cap 0, Slice.cup 0] 0) :
    (1 : TangleB L s 1 1).closeLeft = TangleB.ofWord [Slice.cap 0, Slice.cup 0] h :=
  rfl

/-- Adding a string on the left moves every slice one string to the right. -/
theorem addStrandLeft_ofWord {s : Bool} {a b : ℕ} (w : List (Slice L)) (h : Valid s a w b)
    (h' : Valid (!s) (a + 1) (w.map (Slice.shift 1)) (b + 1)) :
    (TangleB.ofWord w h).addStrandLeft = TangleB.ofWord (w.map (Slice.shift 1)) h' :=
  rfl

/-! ### The closure -/

/-- A tangle without end points is its own closure. -/
theorem closure_zero {s : Bool} (T : TangleB L s 0 0) : TangleB.closure 0 T = T :=
  rfl

/-- The closure closes the last string and then the others. -/
theorem closure_succ {s : Bool} (k : ℕ) (T : TangleB L s (k + 1) (k + 1)) :
    TangleB.closure (k + 1) T = TangleB.closure k T.closeRight :=
  rfl

/-- The closure of the identity tangle with one string is a closed loop. -/
theorem closure_one_one {s : Bool} (h : Valid (L := L) s 0 [Slice.cap 0, Slice.cup 0] 0) :
    TangleB.closure 1 (1 : TangleB L s 1 1) = TangleB.ofWord [Slice.cap 0, Slice.cup 0] h :=
  rfl

/-- The closure of a tangle with two strings: the closing strings are nested, the one of the
last string innermost. -/
theorem closure_two_ofWord {s : Bool} (w : List (Slice L)) (h : Valid s 2 w 2)
    (h' : Valid s 0 (Slice.cap 0 :: Slice.cap 1 :: (w ++ [Slice.cup 1, Slice.cup 0])) 0) :
    TangleB.closure 2 (TangleB.ofWord w h) =
      TangleB.ofWord (Slice.cap 0 :: Slice.cap 1 :: (w ++ [Slice.cup 1, Slice.cup 0])) h' := by
  refine ofWord_congr ?_ _ _
  show Slice.cap 0 :: ((Slice.cap 1 :: (w ++ [Slice.cup 1])) ++ [Slice.cup 0]) = _
  simp

/-- The closure of `E 1` on two strings is one closed loop. -/
theorem closure_jonesE {s : Bool} (h : Valid (L := L) s 0 [Slice.cap 0, Slice.cup 0] 0) :
    TangleB.closure 2 (TangleB.jonesE 2 1 : TangleB L s 2 2) =
      TangleB.ofWord [Slice.cap 0, Slice.cup 0] h := by
  rw [closure_succ, closeRight_jonesE]
  rfl

/-- The closure around the left of the identity tangle with one string is a closed loop whose
outer region has the other shading. -/
theorem closureLeft_one_one {s : Bool} (h : Valid (L := L) (!s) 0 [Slice.cap 0, Slice.cup 0] 0) :
    TangleB.closureLeft 1 (1 : TangleB L s 1 1) = TangleB.ofWord [Slice.cap 0, Slice.cup 0] h :=
  rfl

/-! ### Values under the tensor evaluation -/

section Eval

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I]

variable (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

omit [Fintype I] [DecidableEq I] in
/-- Moving a slice `i` strings to the right adds `i` to its position. -/
theorem shift_eq (i : ℕ) : (Slice.shift i : Slice L → Slice L) = fun g => (i + g.1, g.2) := by
  funext g
  rcases g with ⟨p, κ⟩
  rfl

/-- A single box evaluates to the matrix of its label. -/
theorem eval_box {k : ℕ} (x : L k) : eval τ (TangleB.box x) = τ k x :=
  toMat_box τ x

/-- The added string is an untouched last colour. -/
theorem eval_addStrand {s : Bool} {a b : ℕ} (T : TangleB L s a b) (α : Fin (a + 1) → I)
    (β : Fin (b + 1) → I) :
    eval τ T.addStrand α β =
      if α (Fin.last a) = β (Fin.last b) then eval τ T (Fin.init α) (Fin.init β) else 0 := by
  obtain ⟨w, hw⟩ := T
  exact congrFun (congrFun (toMat_wordOp_succ τ (wf_of_valid hw)) α) β

/-- Adding a string is injective on the tensor evaluations: two tangles with different
evaluations have different evaluations when a string is added on their right. -/
theorem eval_addStrand_injective [Nonempty I] {s : Bool} {a b : ℕ} (T T' : TangleB L s a b)
    (h : eval τ T.addStrand = eval τ T'.addStrand) : eval τ T = eval τ T' := by
  obtain ⟨c⟩ := ‹Nonempty I›
  funext α β
  have e := congrFun (congrFun h (Fin.snoc α c)) (Fin.snoc β c)
  rw [eval_addStrand, eval_addStrand] at e
  simpa using e

/-- Closing the last string around the right sums over the colours of the last point. -/
theorem eval_closeRight {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) (α : Fin a → I)
    (β : Fin b → I) :
    eval τ T.closeRight α β = ∑ c : I, eval τ T (Fin.snoc α c) (Fin.snoc β c) := by
  obtain ⟨w, hw⟩ := T
  exact congrFun (congrFun (toMat_closeRight τ (wf_of_valid hw)) α) β

/-- Closing the first string around the left sums over the colours of the first point. -/
theorem eval_closeLeft {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) (α : Fin a → I)
    (β : Fin b → I) :
    eval τ T.closeLeft α β = ∑ c : I, eval τ T (Fin.cons c α) (Fin.cons c β) := by
  obtain ⟨w, hw⟩ := T
  change toMat a b (wordOp τ ((0, Sum.inl true) ::
    (w.map (Slice.shift 1) ++ [(0, Sum.inl false)]))) α β = _
  rw [shift_eq]
  exact congrFun (congrFun (toMat_closeLeft τ (wf_of_valid hw)) α) β

/-- A string added on the left is an untouched first colour. -/
theorem eval_addStrandLeft {s : Bool} {a b : ℕ} (T : TangleB L s a b) (α : Fin (a + 1) → I)
    (β : Fin (b + 1) → I) :
    eval τ T.addStrandLeft α β =
      if α 0 = β 0 then eval τ T (Fin.tail α) (Fin.tail β) else 0 := by
  obtain ⟨w, hw⟩ := T
  change toMat (a + 1) (b + 1) (wordOp τ (w.map (Slice.shift 1))) α β = _
  rw [shift_eq]
  exact congrFun (congrFun (toMat_addStrandLeft τ a b w) α) β

/-- `capLeft` sums over the colours of the first point and adds an untouched first colour. -/
theorem eval_capLeft {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1))
    (α : Fin (a + 1) → I) (β : Fin (b + 1) → I) :
    eval τ T.capLeft α β =
      if α 0 = β 0 then
        ∑ c : I, eval τ T (Fin.cons c (Fin.tail α)) (Fin.cons c (Fin.tail β)) else 0 := by
  obtain ⟨w, hw⟩ := T
  change toMat (a + 1) (b + 1) (wordOp τ ((1, Sum.inl true) ::
    (w.map (Slice.shift 2) ++ [(1, Sum.inl false)]))) α β = _
  rw [shift_eq]
  exact congrFun (congrFun (toMat_capLeft τ (wf_of_valid hw)) α) β

/-- The closure evaluates to the trace. -/
theorem eval_closure {s : Bool} (k : ℕ) (T : TangleB L s k k) (α β : Fin 0 → I) :
    eval τ (TangleB.closure k T) α β = Matrix.trace (eval τ T) := by
  induction k with
  | zero =>
    change eval τ T α β = Matrix.trace (eval τ T)
    rw [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, Subsingleton.elim α default,
      Subsingleton.elim β default]
  | succ k ih =>
    change eval τ (TangleB.closure k T.closeRight) α β = _
    rw [ih]
    have e : eval τ T.closeRight = partialTrace (eval τ T) :=
      funext fun α => funext fun β => eval_closeRight τ T α β
    rw [e, trace_partialTrace]

/-- The closure around the left evaluates to the trace as well. -/
theorem eval_closureLeft {s : Bool} (k : ℕ) (T : TangleB L s k k) (α β : Fin 0 → I) :
    eval τ (TangleB.closureLeft k T) α β = Matrix.trace (eval τ T) := by
  obtain ⟨w, hw⟩ := T
  change toMat 0 0 (wordOp τ ((List.range k).map (fun t => (t, Sum.inl true)) ++
    (w.map (Slice.shift k) ++ (List.range k).reverse.map fun t => (t, Sum.inl false)))) α β = _
  rw [shift_eq]
  exact congrFun (congrFun (toMat_closureLeft τ (wf_of_valid hw)) α) β

/-- The closure of a product does not depend on the order of the factors, after evaluation. -/
theorem eval_closure_mul_comm {s : Bool} (k : ℕ) (T T' : TangleB L s k k) (α β : Fin 0 → I) :
    eval τ (TangleB.closure k (T * T')) α β = eval τ (TangleB.closure k (T' * T)) α β := by
  rw [eval_closure, eval_closure, eval_mul, eval_mul, Matrix.trace_mul_comm]

/-- The closure of a box evaluates to the trace of the matrix of its label. -/
theorem eval_closure_box {k : ℕ} (x : L k) (α β : Fin 0 → I) :
    eval τ (TangleB.closure k (TangleB.box x)) α β = Matrix.trace (τ k x) := by
  rw [eval_closure, eval_box]

/-- `E i * E i` evaluates to the number of colours times the value of `E i`. -/
theorem eval_jonesE_mul_self {s : Bool} {m j : ℕ} (hj : j ≤ m) :
    eval τ (TangleB.jonesE (m + 2) (j + 1) * TangleB.jonesE (m + 2) (j + 1) :
        TangleB L s (m + 2) (m + 2)) =
      (Fintype.card I : K) • eval τ (TangleB.jonesE (m + 2) (j + 1) : TangleB L s (m + 2) (m + 2)) := by
  have h₁ : Valid (L := L) s (m + 2) [Slice.cup j, Slice.cap j] (m + 2) :=
    valid_cup_cap s (by omega)
  have hcup : Valid (L := L) s (m + 2) [Slice.cup j] m := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.top, Slice.bot]
    omega
  have hloop : Valid (L := L) s m [Slice.cap j, Slice.cup j] m := by
    simp only [Valid, Slice.Fits, Slice.cup, Slice.cap, Slice.top, Slice.bot]
    omega
  have hcap : Valid (L := L) s m [Slice.cap j] (m + 2) := by
    simp only [Valid, Slice.Fits, Slice.cap, Slice.top, Slice.bot]
    omega
  rw [jonesE_succ (by omega) h₁]
  have e₁ : TangleB.ofWord [Slice.cup j, Slice.cap j] h₁ * TangleB.ofWord [Slice.cup j, Slice.cap j] h₁ =
      (TangleB.ofWord [Slice.cup j] hcup).comp
        ((TangleB.ofWord [Slice.cap j, Slice.cup j] hloop).comp (TangleB.ofWord [Slice.cap j] hcap)) :=
    rfl
  have e₂ : TangleB.ofWord [Slice.cup j, Slice.cap j] h₁ =
      (TangleB.ofWord [Slice.cup j] hcup).comp (TangleB.ofWord [Slice.cap j] hcap) :=
    rfl
  rw [e₁, eval_comp, eval_comp, eval_loop_at τ hj hloop, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, ← eval_comp, ← e₂]

/-- The entries of the value of `E 1` on two strings: one where the two colours on each edge
agree, zero elsewhere. -/
theorem eval_jonesE_two {s : Bool} (α β : Fin 2 → I) :
    eval τ (TangleB.jonesE 2 1 : TangleB L s 2 2) α β =
      if α 0 = α 1 ∧ β 0 = β 1 then 1 else 0 := by
  have h₁ : Valid (L := L) s 2 [Slice.cup 0, Slice.cap 0] 2 := valid_cup_cap s (Nat.le_refl 2)
  have e₁ : (TangleB.jonesE 2 1 : TangleB L s 2 2) = _ := jonesE_succ (j := 0) (Nat.le_refl 2) h₁
  rw [e₁]
  change cf (List.ofFn α) (wordOp τ [(0, Sum.inl false), (0, Sum.inl true)] (wd (List.ofFn β))) = _
  have hβ : List.ofFn β = [] ++ [β 0, β 1] ++ [] := by simp [List.ofFn_succ]
  have hα : List.ofFn α = [α 0, α 1] := by simp [List.ofFn_succ]
  rw [hβ, wordOp_cup_cap_wd τ (j := 0) (u := []) rfl (β 0) (β 1) [], hα]
  by_cases hb : β 0 = β 1
  · rw [if_pos hb, cf_sum]
    simp only [cf_wd, List.nil_append, List.append_nil]
    by_cases ha : α 0 = α 1
    · rw [if_pos ⟨ha, hb⟩, Finset.sum_eq_single (α 0)]
      · simp [ha]
      · intro c _ hc
        rw [if_neg]
        intro h
        exact hc (List.cons.inj h).1
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg fun h => ha h.1]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]
      intro h
      exact ha ((List.cons.inj h).1.symm.trans (List.cons.inj (List.cons.inj h).2).1)
  · rw [if_neg hb, if_neg fun h => hb h.2, cf_zero]

/-- The tensor model: matrices attached to the labels extend to an evaluation of all tangles by
matrices between colourings that turns stacking into the matrix product, a box into the matrix
of its label, an added string into an untouched last colour, and closing the last string into
the sum over its colours. -/
theorem exists_evaluation :
    ∃ ev : ∀ (s : Bool) (a b : ℕ), TangleB L s a b → Matrix (Fin a → I) (Fin b → I) K,
      (∀ s a b c (T : TangleB L s a b) (T' : TangleB L s b c),
        ev s a c (T.comp T') = ev s a b T * ev s b c T') ∧
      (∀ s k, ev s k k 1 = 1) ∧
      (∀ k (x : L k), ev false k k (TangleB.box x) = τ k x) ∧
      (∀ s a b (T : TangleB L s a b) α β, ev s (a + 1) (b + 1) T.addStrand α β =
        if α (Fin.last a) = β (Fin.last b) then ev s a b T (Fin.init α) (Fin.init β) else 0) ∧
      ∀ s a b (T : TangleB L s (a + 1) (b + 1)) α β, ev s a b T.closeRight α β =
        ∑ c : I, ev s (a + 1) (b + 1) T (Fin.snoc α c) (Fin.snoc β c) :=
  ⟨fun _ _ _ => eval τ, fun _ _ _ _ => eval_comp τ, fun _ => eval_one τ, fun _ => eval_box τ,
    fun _ _ _ => eval_addStrand τ, fun _ _ _ => eval_closeRight τ⟩

/-- The tensor model, continued: an evaluation that turns stacking into the matrix product and
a box into the matrix of its label also turns `capLeft` into the sum over the colours of the
first string beside an untouched first colour, the closure into the trace, and `E 1` on two
strings into the matrix with entry one where the two colours agree on each edge. -/
theorem exists_evaluation_capLeft :
    ∃ ev : ∀ (s : Bool) (a b : ℕ), TangleB L s a b → Matrix (Fin a → I) (Fin b → I) K,
      (∀ s a b c (T : TangleB L s a b) (T' : TangleB L s b c),
        ev s a c (T.comp T') = ev s a b T * ev s b c T') ∧
      (∀ k (x : L k), ev false k k (TangleB.box x) = τ k x) ∧
      (∀ s a b (T : TangleB L s (a + 1) (b + 1)) α β, ev s (a + 1) (b + 1) T.capLeft α β =
        if α 0 = β 0 then
          ∑ c : I, ev s (a + 1) (b + 1) T (Fin.cons c (Fin.tail α)) (Fin.cons c (Fin.tail β))
        else 0) ∧
      (∀ s k (T : TangleB L s k k) α β, ev s 0 0 (TangleB.closure k T) α β =
        Matrix.trace (ev s k k T)) ∧
      ∀ s (α β : Fin 2 → I), ev s 2 2 (TangleB.jonesE 2 1) α β =
        if α 0 = α 1 ∧ β 0 = β 1 then 1 else 0 :=
  ⟨fun _ _ _ => eval τ, fun _ _ _ _ => eval_comp τ, fun _ => eval_box τ,
    fun _ _ _ => eval_capLeft τ, fun _ => eval_closure τ, fun _ => eval_jonesE_two τ⟩

end Eval

/-! ### Tangles that are not isotopic -/

/-- Boxes with different labels are different tangles. -/
theorem box_injective (k : ℕ) : Function.Injective (TangleB.box : L k → TangleB L false k k) := by
  classical
  intro x y h
  by_contra hxy
  have e := congrArg (eval (K := ℚ) (I := Unit) fun _ z => if HEq z x then 1 else 0) h
  rw [eval_box, eval_box, if_pos HEq.rfl, if_neg fun h' => hxy (eq_of_heq h').symm] at e
  exact one_ne_zero e

/-- A box is not the identity tangle. -/
theorem box_ne_one {k : ℕ} (x : L k) : TangleB.box x ≠ 1 := by
  intro h
  have e := congrArg (eval (K := ℚ) (I := Unit) fun _ _ => 0) h
  rw [eval_box, eval_one] at e
  exact zero_ne_one e

/-- The tangles `E i` with `1 ≤ i < k` are not the identity tangle. -/
theorem jonesE_ne_one {s : Bool} {k i : ℕ} (hi : 1 ≤ i) (hk : i + 1 ≤ k) :
    (TangleB.jonesE k i : TangleB L s k k) ≠ 1 := by
  intro h
  have e := congrArg (eval (K := ℚ) (I := Bool) fun _ _ => 0) h
  rw [eval_one] at e
  unfold TangleB.jonesE at e
  rw [dif_pos ⟨hi, hk⟩] at e
  exact toMat_cup_cap_ne_one (K := ℚ) (fun _ _ => 0) (p := true) (q := false) (by decide)
    (by omega) e

/-- A closed loop is not the empty tangle: closing the string of the identity tangle does not
give the identity tangle. -/
theorem closeRight_one_ne_one {s : Bool} : (1 : TangleB L s 1 1).closeRight ≠ 1 := by
  intro h
  have e := congrArg (eval (K := ℚ) (I := Bool) fun _ _ => 0) h
  have v : Valid (L := L) s 0 [Slice.cap 0, Slice.cup 0] 0 := ⟨Nat.le_refl 0, Nat.le_refl 2, rfl⟩
  rw [closeRight_one v, eval_loop_at _ (Nat.le_refl 0) v, eval_one] at e
  have e' := congrFun (congrFun e Fin.elim0) Fin.elim0
  simp at e'

/-- `capLeft` does not fix the identity tangle with one string: it adds a closed loop. -/
theorem capLeft_one_ne_one {s : Bool} : (1 : TangleB L s 1 1).capLeft ≠ 1 := by
  intro h
  have e := congrArg (eval (K := ℚ) (I := Bool) fun _ _ => 0) h
  have v : Valid (L := L) s 1 [Slice.cap 1, Slice.cup 1] 1 := ⟨Nat.le_refl 1, Nat.le_refl 3, rfl⟩
  rw [capLeft_one v, eval_loop_at _ (Nat.le_refl 1) v, eval_one] at e
  have e' := congrFun (congrFun e fun _ => true) fun _ => true
  simp at e'

end OperationsSanity

end PlanarAlgebraB
