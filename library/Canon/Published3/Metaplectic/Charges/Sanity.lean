/-
Tests for the charges of simple objects of SO(N)₂ and for fusion with the boson.
-/
import Canon.Published3.Metaplectic.Charges
import Mathlib.Tactic.Ring

/-!
# Tests for the charges of simple objects

* Fusion with `Z`, as given by the fusion rules, is the permutation `fuseBoson`; its fixed points
  are the objects `Y_i`, and it commutes with all products.
* The charges of the objects for `N = 5`; two charges have the same object exactly when they agree
  up to sign.
* The product of the objects of charges `a` and `b` is the sum of those of charges `a + b` and
  `a - b`.
-/

namespace Published3.Metaplectic.ChargesSanity

open _root_.Metaplectic

variable {N : ℕ} {hN : Odd N}

/-! ### Fusion with the boson -/

@[simp]
theorem fuseBoson_one : fuseBoson N (.one : Label N hN) = .Z := rfl

@[simp]
theorem fuseBoson_Z : fuseBoson N (.Z : Label N hN) = .one := rfl

@[simp]
theorem fuseBoson_Y {i : ℕ} (hi : IsIndex N i) : fuseBoson N (.Y i hi : Label N hN) = .Y i hi := rfl

@[simp]
theorem fuseBoson_X (a : Fin 2) : fuseBoson N (.X a : Label N hN) = .X (1 - a) := rfl

theorem one_sub_eq_iff (a b : Fin 2) : 1 - a = b ↔ a ≠ b := by
  revert a b
  decide

/-- The product of `Z` with a simple object. -/
theorem fusion_Z (a : Label N hN) : fusion N .Z a = {fuseBoson N a} := by
  cases a <;> rfl

/-- The objects fixed by fusion with `Z`. -/
theorem fuseBoson_eq_self (a : Label N hN) : fuseBoson N a = a ↔ ∃ i hi, a = .Y i hi := by
  cases a with
  | Y i hi => exact ⟨fun _ => ⟨i, hi, rfl⟩, fun _ => rfl⟩
  | _ => simp [one_sub_eq_iff]

theorem map_yOf (m : ℕ) : (yOf N m : Multiset (Label N hN)).map (fuseBoson N) = yOf N m := by
  rw [yOf]
  split_ifs <;> rfl

theorem map_allY : (allY N : Multiset (Label N hN)).map (fuseBoson N) = allY N := by
  have h := map_sum (Multiset.mapAddMonoidHom (fuseBoson N (hN := hN))) (fun m => yOf N m)
    (Finset.Icc 1 ((N - 1) / 2))
  exact h.trans (Finset.sum_congr rfl fun m _ => map_yOf m)

/-- Fusion with `Z` commutes with the products. -/
theorem fusion_fuseBoson (a b : Label N hN) :
    fusion N (fuseBoson N a) b = (fusion N a b).map (fuseBoson N) := by
  have hX : ({.X 0, .X 1} : Multiset (Label N hN)) =
      Multiset.map (fuseBoson N) {.X 0, .X 1} := Multiset.pair_comm _ _
  cases a with
  | one => cases b <;> rfl
  | Z =>
    cases b with
    | X b => exact congrArg (fun c => {Label.X c}) (sub_sub_cancel 1 b).symm
    | _ => rfl
  | Y i hi =>
    cases b with
    | X b => exact hX
    | Y j hj =>
      rw [fuseBoson_Y, fusion]
      split_ifs
      · rw [Multiset.map_add, map_yOf]
        exact congrArg (· + _) (Multiset.pair_comm _ _)
      · rw [Multiset.map_add, map_yOf, map_yOf]
    | _ => rfl
  | X a =>
    cases b with
    | Y j hj => exact hX
    | X b =>
      rw [fuseBoson_X, fusion, fusion]
      by_cases h : a = b
      · rw [if_neg (mt (one_sub_eq_iff a b).1 (not_not.2 h)), if_pos h, Multiset.map_cons, map_allY]
        rfl
      · rw [if_pos ((one_sub_eq_iff a b).2 h), if_neg h, Multiset.map_cons, map_allY]
        rfl
    | _ => rfl

/-! ### Charges -/

/-- An object `Y_m` by its charge. -/
theorem yOf_eq {a : ZMod N} {m : ℕ} (hm : IsIndex N m) (h : (m : ZMod N) = a ∨ (m : ZMod N) = -a) :
    yOf N m = {chargeLabel hN a} := by
  obtain ⟨k, rfl⟩ := id hN
  have hm' : m ≤ (2 * k + 1) / 2 := by
    have := hm.2
    omega
  have h1 : a.valMinAbs.natAbs = m := by
    have h2 := congrArg Int.natAbs (ZMod.valMinAbs_natCast_of_le_half hm')
    rcases h with h | h
    · rwa [h] at h2
    · rwa [h, ZMod.natAbs_valMinAbs_neg] at h2
  have h0 : a ≠ 0 := by
    rintro rfl
    rw [ZMod.valMinAbs_zero] at h1
    exact absurd hm.1 (by omega)
  subst h1
  rw [yOf, dif_pos hm, chargeLabel, dif_neg h0]

/-- The objects of the five charges for `N = 5`. -/
theorem chargeLabel_five : ∀ h : Odd 5, chargeLabel h 0 = .one ∧
    chargeLabel h 1 = .Y 1 (by decide) ∧ chargeLabel h 2 = .Y 2 (by decide) ∧
      chargeLabel h 3 = .Y 2 (by decide) ∧ chargeLabel h 4 = .Y 1 (by decide) := by
  decide

theorem chargeLabel_zero : chargeLabel hN 0 = .one := dif_pos rfl

/-- An object of non-zero charge is an object `Y_i` for an `i` that is the charge up to sign. -/
theorem exists_chargeLabel_eq {a : ZMod N} (ha : a ≠ 0) :
    ∃ i hi, chargeLabel hN a = .Y i hi ∧ ((i : ZMod N) = a ∨ (i : ZMod N) = -a) := by
  have : NeZero N := ⟨hN.pos.ne'⟩
  refine ⟨_, _, dif_neg ha, ?_⟩
  rw [ZMod.natCast_natAbs_valMinAbs]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Charges with the same object agree up to sign. -/
theorem chargeLabel_eq_iff (a b : ZMod N) :
    chargeLabel hN a = chargeLabel hN b ↔ a = b ∨ a = -b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [ha, hb]
  · simp [ha, hb, chargeLabel, Ne.symm hb]
  · simp [ha, hb, chargeLabel]
  · rw [chargeLabel, chargeLabel, dif_neg ha, dif_neg hb, Label.Y.injEq,
      ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs]

/-- The product of two objects of different charges. -/
theorem fusion_chargeLabel {a b : ZMod N} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ b) (h' : a ≠ -b) :
    fusion N (chargeLabel hN a) (chargeLabel hN b) =
      {chargeLabel hN (a + b), chargeLabel hN (a - b)} := by
  obtain ⟨i, hi, hai, hi'⟩ := exists_chargeLabel_eq (hN := hN) ha
  obtain ⟨j, hj, hbj, hj'⟩ := exists_chargeLabel_eq (hN := hN) hb
  have hij : i ≠ j := by
    rintro rfl
    exact ((chargeLabel_eq_iff a b).1 (hai.trans hbj.symm)).elim h h'
  have hle : i + j ≤ N := by
    have := hi.2
    have := hj.2
    omega
  have hm : IsIndex N (min (i + j) (N - i - j)) := by
    obtain ⟨k, rfl⟩ := hN
    have := hi.1
    have := hi.2
    have := hj.2
    constructor <;> omega
  have hd : IsIndex N (Nat.dist i j) := by
    have := hi.2
    have := hj.2
    unfold Nat.dist
    constructor <;> omega
  have hm' : ((min (i + j) (N - i - j) : ℕ) : ZMod N) = i + j ∨
      ((min (i + j) (N - i - j) : ℕ) : ZMod N) = -(i + j) := by
    rcases min_choice (i + j) (N - i - j) with h | h <;> rw [h]
    · exact Or.inl (Nat.cast_add i j)
    · refine Or.inr ?_
      rw [Nat.sub_sub, Nat.cast_sub hle, ZMod.natCast_self, Nat.cast_add, zero_sub]
  have hd' : ((Nat.dist i j : ℕ) : ZMod N) = i - j ∨ ((Nat.dist i j : ℕ) : ZMod N) = -(i - j) := by
    rcases le_total i j with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
      exact Or.inr (neg_sub _ _).symm
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
      exact Or.inl rfl
  have key {m x y : ZMod N} (h : m = x ∨ m = -x) (hxy : x = y ∨ x = -y) : m = y ∨ m = -y := by
    rcases hxy with rfl | rfl
    · exact h
    · rwa [neg_neg, or_comm] at h
  rw [hai, hbj, fusion, if_neg hij]
  have h1 : (i + j : ZMod N) = a + b ∧ (i - j : ZMod N) = a - b ∨
      (i + j : ZMod N) = -(a + b) ∧ (i - j : ZMod N) = -(a - b) ∨
      (i + j : ZMod N) = a - b ∧ (i - j : ZMod N) = a + b ∨
      (i + j : ZMod N) = -(a - b) ∧ (i - j : ZMod N) = -(a + b) := by
    rcases hi' with h1 | h1 <;> rcases hj' with h2 | h2 <;> rw [h1, h2]
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by ring, by ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by ring, by ring⟩))
    · exact Or.inr (Or.inl ⟨by ring, by ring⟩)
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [yOf_eq hm (key hm' (Or.inl h1)), yOf_eq hd (key hd' (Or.inl h2))]
    rfl
  · rw [yOf_eq hm (key hm' (Or.inr h1)), yOf_eq hd (key hd' (Or.inr h2))]
    rfl
  · rw [yOf_eq hm (key hm' (Or.inl h1)), yOf_eq hd (key hd' (Or.inl h2)), add_comm]
    rfl
  · rw [yOf_eq hm (key hm' (Or.inr h1)), yOf_eq hd (key hd' (Or.inr h2)), add_comm]
    rfl

/-- The square of an object of non-zero charge. -/
theorem fusion_chargeLabel_self {a : ZMod N} (ha : a ≠ 0) :
    fusion N (chargeLabel hN a) (chargeLabel hN a) = {.one, .Z, chargeLabel hN (a + a)} := by
  obtain ⟨i, hi, hai, hi'⟩ := exists_chargeLabel_eq (hN := hN) ha
  have hm : IsIndex N (min (2 * i) (N - 2 * i)) := by
    obtain ⟨k, rfl⟩ := hN
    have := hi.1
    have := hi.2
    constructor <;> omega
  have hle : 2 * i ≤ N := by
    have := hi.2
    omega
  rw [hai, fusion, if_pos rfl, yOf_eq hm (a := a + a)]
  · rfl
  · have h : ((min (2 * i) (N - 2 * i) : ℕ) : ZMod N) = i + i ∨
        ((min (2 * i) (N - 2 * i) : ℕ) : ZMod N) = -(i + i) := by
      rcases min_choice (2 * i) (N - 2 * i) with h | h <;> rw [h]
      · exact Or.inl (by rw [two_mul, Nat.cast_add])
      · exact Or.inr (by rw [Nat.cast_sub hle, ZMod.natCast_self, two_mul, Nat.cast_add, zero_sub])
    rcases hi' with h1 | h1 <;> rw [h1] at h
    · exact h
    · rwa [← neg_add, neg_neg, or_comm] at h

end Published3.Metaplectic.ChargesSanity
