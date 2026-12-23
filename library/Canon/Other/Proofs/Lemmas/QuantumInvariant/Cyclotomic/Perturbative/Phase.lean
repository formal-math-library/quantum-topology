import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidParity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.StateSum

/-!
# The state sum of a closed braid at `A` times a fourth root of unity

Multiplying `A` by a unit `I` with `I ^ 2 = -1` multiplies the term of every closed state by one
power of `I`: the quadratic form of the word at the weights plus twice the sum of the weights over
the positions. For along the word the other exponents telescope modulo four. The quadratic form
does not see inserted commutators of pure words.

## Main results

* `Canon.BraidWord.braidValue_unit_mul`
* `Canon.BraidWord.linkForm_append_insertions`
-/

noncomputable section

open Finset

namespace Canon.BraidWord

open BraidGroup Perturbative

variable {R : Type*} [CommRing R] {m : ℕ} {C : Type*} {I : Rˣ}

private theorem zpow_four (hI : I ^ 2 = -1) (z : ℤ) : I ^ (4 * z) = 1 := by
  rw [zpow_mul, show I ^ (4 : ℤ) = 1 by
    rw [show (4 : ℤ) = ((2 * 2 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul, hI, neg_one_sq],
    one_zpow]

private theorem zpow_two_mul_congr (hI : I ^ 2 = -1) {a b : ℤ}
    (h : (a : ZMod 2) = (b : ZMod 2)) : I ^ (2 * a) = I ^ (2 * b) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b 2).1 h
  rw [show 2 * b = 2 * a + 4 * t by push_cast at ht; linarith, zpow_add, zpow_four hI, mul_one]

/-- The entry of a crossing at `I * A`. -/
theorem crossingEntry_unit_mul (hI : I ^ 2 = -1) (A : Rˣ) (pos : Bool) (N M a b : ℤ) (k : ℕ) :
    crossingEntry (I * A) pos N M a b k =
      ((I ^ (QHolonomicity.entryExponent pos (N - 1) (M - 1) a b k +
        2 * ((k : ℤ) * (N - 1) + (k.choose 2 : ℕ))) : Rˣ) : R) *
        crossingEntry A pos N M a b k := by
  have hsign : ∀ z : ℤ, ((z.negOnePow : ℤ) : R) = ((I ^ (2 * z) : Rˣ) : R) := fun z => by
    rw [zpow_mul, zpow_ofNat, hI]
    rcases Int.even_or_odd z with h | h
    · rw [Int.negOnePow_even _ h, h.neg_one_zpow]
      simp
    · rw [Int.negOnePow_odd _ h, h.neg_one_zpow]
      simp
  rw [crossingEntry, crossingEntry, show (I * A) ^ 2 = -A ^ 2 by rw [mul_pow, hI, neg_one_mul],
    fallFactor_neg_unit]
  refine (congrArg (fun t => _ * (t * _)) (hsign _)).trans ?_
  rw [mul_zpow, zpow_add, Units.val_mul, Units.val_mul]
  ring

variable [Fintype C] [DecidableEq C]

/-- The term of a state at `I * A`. -/
theorem exists_stateTerm_unit_mul (hI : I ^ 2 = -1) (A : Rˣ) (n : C → ℤ) :
    ∀ (w : BraidWord m) (k : Fin w.length → ℕ) (c : Fin m → C) (x : Fin m → ℤ), ∃ Z : ℤ,
      stateTerm (I * A) w k (n ∘ c) x =
          ((I ^ (linkForm w c (fun j => n j - 1) + 2 * Z) : Rˣ) : R) *
            stateTerm A w k (n ∘ c) x ∧
        (Z : ZMod 2) = ∑ j, ((n j - 1 : ℤ) : ZMod 2) *
          (potential j (c ∘ toPerm (ofWord w)) (afterLabels w k x) + potential j c x)
  | [], _, c, x => ⟨0, by simp [stateTerm, linkForm], by
      simp [afterLabels, CharTwo.add_self_eq_zero]⟩
  | l :: w, k, c, x => by
    obtain ⟨Z, hZ, hZ2⟩ := exists_stateTerm_unit_mul hI A n w (fun i => k i.succ)
      (c ∘ letterSwap l) (stepLabels l (k 0) x)
    have hchoose : ∀ r : ℕ, (r : ℤ) * (r - 1) = 2 * (r.choose 2 : ℕ) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith
    set a := x (upperPos l) with ha
    set b := x (lowerPos l) with hb
    set νu := n (c (upperPos l)) - 1 with hνu
    set νl := n (c (lowerPos l)) - 1 with hνl
    obtain ⟨K, hK, hK2⟩ : ∃ K : ℤ,
        QHolonomicity.entryExponent l.2 νu νl a b (k 0) +
            2 * ((k 0 : ℤ) * νu + ((k 0).choose 2 : ℕ)) =
          letterSign l * (νu * νl) + 2 * K ∧
        (K : ZMod 2) = if l.2 then (νl : ZMod 2) * a + (νu : ZMod 2) * ((b : ZMod 2) + (k 0 : ℕ))
          else (νu : ZMod 2) * b + (νl : ZMod 2) * ((a : ZMod 2) + (k 0 : ℕ)) := by
      have h2 : (2 : ZMod 2) = 0 := rfl
      have hc := hchoose (k 0)
      cases hl : l.2
      · refine ⟨(a - k 0) * νl + (b + k 0) * νu - 2 * ((a - k 0) * (b + k 0)) + (k 0 : ℤ) * νu,
          ?_, ?_⟩
        · simp [QHolonomicity.entryExponent, letterSign, hl]
          linear_combination -hc
        · push_cast
          linear_combination ((k 0 : ZMod 2) * νu - ((a : ZMod 2) - (k 0 : ℕ)) *
            ((b : ZMod 2) + (k 0 : ℕ)) - (k 0 : ℕ) * νl) * h2
      · refine ⟨-(a * νl) - b * νu + 2 * (a * b) + 2 * ((k 0).choose 2 : ℕ) + (k 0 : ℤ) * νu,
          ?_, ?_⟩
        · simp [QHolonomicity.entryExponent, letterSign, hl]
          linear_combination hc
        · push_cast
          rw [if_pos rfl]
          linear_combination (-(a : ZMod 2) * νl - (b : ZMod 2) * νu + a * b +
            ((k 0).choose 2 : ℕ)) * h2
    refine ⟨K + Z, ?_, ?_⟩
    · rw [stateTerm, stateTerm, crossingEntry_unit_mul hI,
        show (n ∘ c) ∘ letterSwap l = n ∘ (c ∘ letterSwap l) from rfl, hZ]
      simp only [linkForm, Function.comp_apply, ← ha, ← hb, ← hνu, ← hνl]
      rw [hK, show letterSign l * (νu * νl) +
          linkForm w (c ∘ letterSwap l) (fun j => n j - 1) + 2 * (K + Z) =
        (letterSign l * (νu * νl) + 2 * K) +
          (linkForm w (c ∘ letterSwap l) (fun j => n j - 1) + 2 * Z) by ring, zpow_add _ (_ + _),
        Units.val_mul]
      ring
    · have hperm : (c ∘ letterSwap l) ∘ toPerm (ofWord w) = c ∘ toPerm (ofWord (l :: w)) :=
        funext fun p => by simp only [Function.comp_apply, toPerm_ofWord_cons_apply]
      rw [Int.cast_add, hZ2, hperm]
      simp only [afterLabels, potential_step, mul_add, sum_add_distrib, mul_ite, mul_zero,
        sum_ite_eq, mem_univ, if_true]
      rw [hK2]
      obtain ⟨i, pos⟩ := l
      cases pos <;> simp only [upperPos, lowerPos, Bool.false_eq_true, if_false, if_true, hνu, hνl,
        ha, hb] <;> push_cast <;> ring_nf <;>
        simp [show (2 : ZMod 2) = 0 from rfl]

/-- The state sum at `I * A` is a power of `I` times that at `A`. -/
theorem braidValue_unit_mul (hI : I ^ 2 = -1) (A : Rˣ) (w : BraidWord m) (c : Fin m → C)
    (hc : c ∘ toPerm (ofWord w) = c) (n : C → ℕ) :
    braidValue (I * A) w c n =
      ((I ^ (linkForm w c (fun j => (n j : ℤ) - 1) + 2 * ∑ p, ((n (c p) : ℤ) - 1)) : Rˣ) : R) *
        braidValue A w c n := by
  simp only [braidValue, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hpivot : ∏ q, pivot (I * A) (n (c q)) (x q) =
      ((I ^ (2 * ∑ p, ((n (c p) : ℤ) - 1)) : Rˣ) : R) * ∏ q, pivot A (n (c q)) (x q) := by
    have hsum : ∀ t : Finset (Fin m), (I ^ (2 * ∑ p ∈ t, ((n (c p) : ℤ) - 1)) : Rˣ) =
        ∏ p ∈ t, I ^ (2 * ((n (c p) : ℤ) - 1)) := fun t => by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons p t hp ih => rw [sum_cons, prod_cons, mul_add, zpow_add, ih]
    rw [hsum, Units.coe_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun q _ => ?_
    rw [pivot, pivot, mul_pow, mul_zpow, ← zpow_natCast I 2, ← zpow_mul, Units.val_mul,
      show ((2 : ℕ) : ℤ) * -((n (c q) : ℤ) - 1 - 2 * x q) =
        2 * ((n (c q) : ℤ) - 1) + 4 * (x q - ((n (c q) : ℤ) - 1)) by push_cast; ring,
      zpow_add, zpow_four hI, mul_one]
  have hterm : ∀ k : Fin w.length → ℕ, afterLabels w k x = x →
      stateTerm (I * A) w k (fun p => (n (c p) : ℤ)) x =
        ((I ^ linkForm w c (fun j => (n j : ℤ) - 1) : Rˣ) : R) *
          stateTerm A w k (fun p => (n (c p) : ℤ)) x := fun k hk => by
    obtain ⟨Z, hZ, hZ2⟩ := exists_stateTerm_unit_mul hI A (fun j => (n j : ℤ)) w k c x
    rw [hc, hk] at hZ2
    simp only [CharTwo.add_self_eq_zero, mul_zero, sum_const_zero] at hZ2
    rw [zpow_add, zpow_two_mul_congr hI (b := 0) (by simpa using hZ2), mul_zero, zpow_zero,
      mul_one] at hZ
    exact hZ
  have hclosed : closedSum (I * A) w c n x =
      ((I ^ linkForm w c (fun j => (n j : ℤ) - 1) : Rˣ) : R) * closedSum A w c n x := by
    rw [closedSum, closedSum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with h
    exacts [hterm k h, (mul_zero _).symm]
  rw [hpivot, hclosed, zpow_add, Units.val_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm, mul_sum]

omit [Fintype C] [DecidableEq C] in
/-- The quadratic form of a concatenation. -/
theorem linkForm_append (X : C → ℤ) : ∀ (v w : BraidWord m) (c : Fin m → C),
    linkForm (v ++ w) c X = linkForm v c X + linkForm w (c ∘ toPerm (ofWord v)) X
  | [], w, c => by simp [linkForm]
  | l :: v, w, c => by
    rw [List.cons_append, linkForm, linkForm, linkForm_append X v w, add_assoc]
    refine congrArg (_ + ·) (congrArg (_ + ·) (congrArg (linkForm w · X) (funext fun p => ?_)))
    simp only [Function.comp_apply, toPerm_ofWord_cons_apply]

omit [Fintype C] [DecidableEq C] in
/-- A word and its inverse have opposite forms. -/
theorem linkForm_append_invWord (X : C → ℤ) : ∀ (w : BraidWord m) (c : Fin m → C),
    linkForm w c X + linkForm (invWord w) (c ∘ toPerm (ofWord w)) X = 0
  | [], c => by simp [invWord, linkForm]
  | (i, pos) :: w, c => by
    have h := linkForm_append_invWord X w (c ∘ letterSwap (i, pos))
    have hperm : (c ∘ letterSwap (i, pos)) ∘ toPerm (ofWord w) =
        c ∘ toPerm (ofWord ((i, pos) :: w)) :=
      funext fun p => by simp only [Function.comp_apply, toPerm_ofWord_cons_apply]
    rw [hperm] at h
    rw [show invWord ((i, pos) :: w) = invWord w ++ [(i, !pos)] by simp [invWord], linkForm_append,
      linkForm]
    have hback : (c ∘ toPerm (ofWord ((i, pos) :: w))) ∘ toPerm (ofWord (invWord w)) =
        c ∘ letterSwap (i, pos) := funext fun p => by
      simp only [Function.comp_apply, toPerm_ofWord_invWord, toPerm_ofWord_cons_apply]
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [hback]
    cases pos <;> simp only [linkForm, letterSign, upperPos, lowerPos, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, if_false, if_true, Function.comp_apply, letterSwap,
        Equiv.swap_apply_left, Equiv.swap_apply_right] at h ⊢ <;>
      linarith

omit [Fintype C] [DecidableEq C] in
/-- Inserted commutators of pure words do not change the form. -/
theorem linkForm_append_insertions {d : ℕ} (β : BraidWord m) (g u v : Fin d → BraidWord m)
    (hu : ∀ i, toPerm (ofWord (u i)) = 1) (hv : ∀ i, toPerm (ofWord (v i)) = 1)
    (s : Fin d → Bool) (c : Fin m → C) (X : C → ℤ) :
    linkForm (β ++ (List.ofFn fun i =>
      if s i then [] else commutatorWord (g i) (u i) (v i)).flatten) c X = linkForm β c X := by
  rw [linkForm_append, add_eq_left]
  suffices ∀ (L : List (BraidWord m)) (e : Fin m → C),
      (∀ w ∈ L, toPerm (ofWord w) = 1 ∧ ∀ e, linkForm w e X = 0) → linkForm L.flatten e X = 0 by
    refine this _ _ fun w hw => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
    split_ifs
    · exact ⟨by simp, fun e => by simp [linkForm]⟩
    refine ⟨toPerm_ofWord_commutatorWord _ (hu i) (hv i), fun e => ?_⟩
    have hg := linkForm_append_invWord X (g i) e
    have hu' := linkForm_append_invWord X (u i) (e ∘ toPerm (ofWord (g i)))
    have hv' := linkForm_append_invWord X (v i) (e ∘ toPerm (ofWord (g i)))
    simp only [hu, hv, Equiv.Perm.coe_one, Function.comp_id] at hu' hv'
    simp only [commutatorWord, linkForm_append, toPerm_ofWord_invWord, hu, hv, inv_one,
      Equiv.Perm.coe_one, Function.comp_id]
    linarith
  intro L e hL
  induction L generalizing e with
  | nil => simp [linkForm]
  | cons w L ih =>
    rw [List.flatten_cons, linkForm_append, (hL w (by simp)).2 e,
      ih _ fun x hx => hL x (by simp [hx]), add_zero]

end Canon.BraidWord

end
