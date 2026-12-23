import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidTerm
import Canon.Other.Proofs.Lemmas.FiniteType.ConwayWeight.GaussSum

/-!
# The term of a state splits into the components

Write the labels as one label `a j` for each component plus offsets. Then the term of a state is a
monomial, linear in the `X j = n j - 1 - 2 a j` when the linking numbers and self-writhes vanish,
times the falls of each component. The exponent at `X j` plus the total fall of `j` is even, and a
component without self-writhe has an odd number of strands.

## Main definitions

* `Canon.BraidWord.linkForm`: the quadratic form of the signs of the crossings.
* `Canon.BraidWord.linExp`, `Canon.BraidWord.constExp`: the linear and the constant exponent.

## Main results

* `Canon.BraidWord.stateTerm_eq`, `Canon.BraidWord.even_linExp_add_fallTotal`,
  `Canon.BraidWord.odd_card_component`.
-/

noncomputable section

open Finset

namespace Canon.BraidWord

open BraidGroup Equiv

variable {R : Type*} [CommRing R] {m : ℕ} {C : Type*} [DecidableEq C]

/-- The sign of a letter. -/
def letterSign (l : Fin (m - 1) × Bool) : ℤ := if l.2 then 1 else -1

/-- The sum over the crossings of the sign times the values at the two components. -/
def linkForm : BraidWord m → (Fin m → C) → (C → ℤ) → ℤ
  | [], _, _ => 0
  | l :: w, c, X =>
    letterSign l * (X (c (upperPos l)) * X (c (lowerPos l))) + linkForm w (c ∘ letterSwap l) X

/-- The offset of the upper strand that enters the exponent of a crossing. -/
def upperOffset (l : Fin (m - 1) × Bool) (k : ℕ) (o : Fin m → ℤ) : ℤ :=
  if l.2 then o (upperPos l) else o (upperPos l) - k

/-- The offset of the lower strand that enters the exponent of a crossing. -/
def lowerOffset (l : Fin (m - 1) × Bool) (k : ℕ) (o : Fin m → ℤ) : ℤ :=
  if l.2 then o (lowerPos l) else o (lowerPos l) + k

/-- The exponent at a component of a state given by offsets. -/
def linExp (j : C) : (w : BraidWord m) → (Fin w.length → ℕ) → (Fin m → C) → (Fin m → ℤ) → ℤ
  | [], _, _, _ => 0
  | l :: w, k, c, o =>
    letterSign l * ((if c (upperPos l) = j then lowerOffset l (k 0) o else 0) +
        if c (lowerPos l) = j then upperOffset l (k 0) o else 0) +
      linExp j w (fun i => k i.succ) (c ∘ letterSwap l) (stepLabels l (k 0) o)

/-- The exponent of a state given by offsets that does not depend on the components. -/
def constExp : (w : BraidWord m) → (Fin w.length → ℕ) → (Fin m → ℤ) → ℤ
  | [], _, _ => 0
  | l :: w, k, o =>
    letterSign l * (2 * (upperOffset l (k 0) o * lowerOffset l (k 0) o) + ((k 0).choose 2 : ℕ)) +
      constExp w (fun i => k i.succ) (stepLabels l (k 0) o)

/-- The total fall at the negative crossings. -/
def negSteps : (w : BraidWord m) → (Fin w.length → ℕ) → ℕ
  | [], _ => 0
  | l :: w, k => (if l.2 then 0 else k 0) + negSteps w fun i => k i.succ

/-- The total fall of a component. -/
def fallTotal (j : C) : (w : BraidWord m) → (Fin w.length → ℕ) → (Fin m → C) → ℕ
  | [], _, _ => 0
  | l :: w, k, c =>
    (if c (upperPos l) = j then k 0 else 0) +
      fallTotal j w (fun i => k i.succ) (c ∘ letterSwap l)

omit [DecidableEq C] in
lemma stepLabels_add_comp (l : Fin (m - 1) × Bool) (k : ℕ) (a : C → ℤ) (c : Fin m → C)
    (o : Fin m → ℤ) : stepLabels l k (a ∘ c + o) = a ∘ (c ∘ letterSwap l) + stepLabels l k o := by
  ext p
  simp only [stepLabels, Pi.add_apply, Function.comp_apply]
  ring

/-- The term of a state is a monomial times the falls of the components. -/
theorem stateTerm_eq [Fintype C] (A : Rˣ) (n a : C → ℤ) : ∀ (w : BraidWord m)
    (k : Fin w.length → ℕ) (c : Fin m → C) (o : Fin m → ℤ),
    stateTerm A w k (n ∘ c) (a ∘ c + o) =
      (-1) ^ negSteps w k * ((A ^ linkForm w c (fun j => n j - 1 - 2 * a j) : Rˣ) : R) *
        (((A ^ 2) ^ (constExp w k o - ∑ j, (n j - 1 - 2 * a j) * linExp j w k c o) : Rˣ) : R) *
        ∏ j, fallProd (A ^ 2) j (n j) w k c (a ∘ c + o)
  | [], _, _, _ => by simp [stateTerm, negSteps, linkForm, constExp, linExp, fallProd]
  | l :: w, k, c, o => by
    have hfall : ∏ j, (if c (upperPos l) = j then
          fallFactor (A ^ 2) (n j) ((a ∘ c + o) (upperPos l)) (k 0) else 1) =
        fallFactor (A ^ 2) (n (c (upperPos l))) ((a ∘ c + o) (upperPos l)) (k 0) := by
      rw [prod_ite_eq, if_pos (mem_univ _)]
    rw [stateTerm, stepLabels_add_comp, show (n ∘ c) ∘ letterSwap l = n ∘ (c ∘ letterSwap l) from
      rfl, stateTerm_eq A n a w]
    simp only [fallProd, negSteps, linkForm, constExp, linExp, prod_mul_distrib, hfall,
      stepLabels_add_comp, crossingEntry, Function.comp_apply, pow_add]
    set X : C → ℤ := fun j => n j - 1 - 2 * a j with hX
    have hsum : ∑ j, (n j - 1 - 2 * a j) *
          (letterSign l * ((if c (upperPos l) = j then lowerOffset l (k 0) o else 0) +
            if c (lowerPos l) = j then upperOffset l (k 0) o else 0) +
            linExp j w (fun i => k i.succ) (c ∘ letterSwap l) (stepLabels l (k 0) o)) =
        letterSign l * (X (c (upperPos l)) * lowerOffset l (k 0) o +
            X (c (lowerPos l)) * upperOffset l (k 0) o) +
          ∑ j, (n j - 1 - 2 * a j) *
            linExp j w (fun i => k i.succ) (c ∘ letterSwap l) (stepLabels l (k 0) o) := by
      simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq, mem_univ, if_true, hX]
      ring
    have hexp : QHolonomicity.entryExponent l.2 (n (c (upperPos l)) - 1) (n (c (lowerPos l)) - 1)
          ((a ∘ c + o) (upperPos l)) ((a ∘ c + o) (lowerPos l)) (k 0) =
        letterSign l * (X (c (upperPos l)) * X (c (lowerPos l))) + 2 * (letterSign l *
          (2 * (upperOffset l (k 0) o * lowerOffset l (k 0) o) + ((k 0).choose 2 : ℕ)) -
            letterSign l * (X (c (upperPos l)) * lowerOffset l (k 0) o +
              X (c (lowerPos l)) * upperOffset l (k 0) o)) := by
      have hc : ∀ r : ℕ, (r : ℤ) * (r - 1) = 2 * (r.choose 2 : ℕ) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; linarith
      have hc := hc (k 0)
      cases hl : l.2 <;> simp only [QHolonomicity.entryExponent, letterSign, upperOffset,
        lowerOffset, hl, if_true, if_false, Bool.false_eq_true, Pi.add_apply, Function.comp_apply,
        hX]
      · linear_combination -hc
      · linear_combination hc
    rw [hsum]
    simp only [Pi.add_apply, Function.comp_apply] at hexp ⊢
    rw [hexp]
    have hsq : ∀ z : ℤ, (A ^ 2 : Rˣ) ^ z = A ^ (2 * z) := fun z => by
      rw [zpow_mul, zpow_ofNat]
    have hsign : (if l.2 then 1 else -1 : R) ^ k 0 = (-1) ^ (if l.2 then 0 else k 0) := by
      cases l.2 <;> simp
    simp only [hsq, hsign, hX]
    simp only [mul_add, mul_sub, zpow_add, zpow_sub, mul_inv_rev, Units.val_mul]
    ring

/-- Exchanging two neighbouring positions reverses the order of that pair alone. -/
lemma swap_lt_swap_iff (l : Fin (m - 1) × Bool) (q p : Fin m) :
    letterSwap l q < letterSwap l p ↔
      (q < p ∧ ¬(q = left l.1 ∧ p = right l.1)) ∨ (q = right l.1 ∧ p = left l.1) := by
  simp only [letterSwap, swap_apply_def, Fin.lt_def, Fin.ext_iff, left, right,
    apply_ite Fin.val]
  split_ifs <;> omega

omit [DecidableEq C] in
lemma sum_sum_ite_and {M : Type*} [AddCommMonoid M] (a b : Fin m) (P : Fin m → Fin m → Prop)
    [∀ q p, Decidable (P q p)] (f : Fin m → Fin m → M) :
    ∑ q, ∑ p, (if q = a ∧ p = b ∧ P q p then f q p else 0) = if P a b then f a b else 0 := by
  rw [sum_eq_single a (fun q _ h => sum_eq_zero fun p _ => by simp [h]) (by simp),
    sum_eq_single b (fun p _ h => by simp [h]) (by simp)]
  simp

/-- The parity potential of a component: the offsets right of its strands. -/
def potential (j : C) (c : Fin m → C) (o : Fin m → ℤ) : ZMod 2 :=
  ∑ q, ∑ p, if q < p ∧ c q = j then (o p : ZMod 2) else 0

lemma potential_step (j : C) (l : Fin (m - 1) × Bool) (k : ℕ) (c : Fin m → C) (o : Fin m → ℤ) :
    potential j (c ∘ letterSwap l) (stepLabels l k o) = potential j c o +
      ((if c (left l.1) = j then (o (right l.1) : ZMod 2) else 0) +
        ((if c (right l.1) = j then (o (left l.1) : ZMod 2) + k else 0))) := by
  set r := left l.1 with hr
  set r' := right l.1 with hr'
  have hlt : r < r' := by simp [r, r', Fin.lt_def, left, right]
  have hswap : letterSwap l = swap r r' := rfl
  have hδ : ∀ p, (stepLabels l k o p : ZMod 2) =
      (o (swap r r' p) : ZMod 2) + if p = r ∨ p = r' then (k : ZMod 2) else 0 := by
    intro p
    rw [stepLabels, hswap]
    obtain ⟨i, b⟩ := l
    cases b <;> simp only [upperPos, lowerPos, r, r', Bool.false_eq_true, if_false, if_true] <;>
      split_ifs <;> simp_all [CharTwo.neg_eq]
  have hord : ∀ q p : Fin m, (swap r r' q < swap r r' p ↔
      (q < p ∧ ¬(q = r ∧ p = r')) ∨ (q = r' ∧ p = r)) := swap_lt_swap_iff l
  have h1 : ∑ q, ∑ p, (if q < p ∧ c (swap r r' q) = j then (o (swap r r' p) : ZMod 2) else 0) =
      ∑ q, ∑ p, ((if q < p ∧ c q = j then (o p : ZMod 2) else 0) +
        ((if q = r ∧ p = r' ∧ c q = j then (o p : ZMod 2) else 0) +
          if q = r' ∧ p = r ∧ c q = j then (o p : ZMod 2) else 0)) := by
    rw [← Equiv.sum_comp (swap r r')]
    refine sum_congr rfl fun q _ => ?_
    rw [← Equiv.sum_comp (swap r r')]
    refine sum_congr rfl fun p _ => ?_
    simp only [swap_apply_self, hord]
    by_cases hA : q = r ∧ p = r'
    · obtain ⟨rfl, rfl⟩ := hA
      simp [hlt, hlt.ne, CharTwo.add_self_eq_zero]
    by_cases hB : q = r' ∧ p = r
    · obtain ⟨rfl, rfl⟩ := hB
      simp [hlt.ne, hlt.not_gt]
    · simp [← and_assoc, hA, hB]
  have h2 : ∑ q, ∑ p, (if q < p ∧ c (swap r r' q) = j then
        (if p = r ∨ p = r' then (k : ZMod 2) else 0) else 0) =
      if c r' = j then (k : ZMod 2) else 0 := by
    have : ∀ q p : Fin m, (if q < p ∧ c (swap r r' q) = j then
          (if p = r ∨ p = r' then (k : ZMod 2) else 0) else 0) =
        (if p = r then (if q < r ∧ c (swap r r' q) = j then (k : ZMod 2) else 0) else 0) +
          if p = r' then (if q < r' ∧ c (swap r r' q) = j then (k : ZMod 2) else 0) else 0 := by
      intro q p
      rcases eq_or_ne p r with rfl | h
      · simp [hlt.ne]
      · rcases eq_or_ne p r' with rfl | h' <;> simp_all
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    rw [← sum_add_distrib, sum_eq_single r]
    · simp [hlt, swap_apply_left]
    · intro q _ hq
      by_cases hqr : q < r
      · simp only [hqr, hqr.trans hlt, true_and]
        exact CharTwo.add_self_eq_zero _
      · have hq' : (q : ℕ) ≠ l.1 := fun h => hq (Fin.ext h)
        have : ¬ q < r' := by
          simp only [r, r', Fin.lt_def, left, right] at hqr ⊢
          omega
        simp [hqr, this]
    · simp
  calc potential j (c ∘ letterSwap l) (stepLabels l k o)
      = (∑ q, ∑ p, (if q < p ∧ c (swap r r' q) = j then (o (swap r r' p) : ZMod 2) else 0)) +
          ∑ q, ∑ p, (if q < p ∧ c (swap r r' q) = j then
            (if p = r ∨ p = r' then (k : ZMod 2) else 0) else 0) := by
        simp only [potential, Function.comp_apply, hswap, hδ, ← sum_add_distrib]
        refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
        by_cases h : q < p ∧ c (swap r r' q) = j <;> simp [h]
    _ = _ := by
        rw [h1, h2]
        simp only [sum_add_distrib, potential]
        rw [sum_sum_ite_and r r' (fun q _ => c q = j) fun _ p => (o p : ZMod 2),
          sum_sum_ite_and r' r (fun q _ => c q = j) fun _ p => (o p : ZMod 2)]
        split_ifs <;> ring

/-- The exponent at a component and its total fall change the potential. -/
theorem linExp_add_fallTotal (j : C) : ∀ (w : BraidWord m) (k : Fin w.length → ℕ)
    (c : Fin m → C) (o : Fin m → ℤ),
    (linExp j w k c o : ZMod 2) + (fallTotal j w k c : ZMod 2) =
      potential j (c ∘ toPerm (ofWord w)) (afterLabels w k o) - potential j c o
  | [], _, c, o => by simp [linExp, fallTotal, afterLabels]
  | l :: w, k, c, o => by
    have ih := linExp_add_fallTotal j w (fun i => k i.succ) (c ∘ letterSwap l)
      (stepLabels l (k 0) o)
    rw [show (c ∘ letterSwap l) ∘ toPerm (ofWord w) = c ∘ toPerm (ofWord (l :: w)) from
      funext fun p => congrArg c (toPerm_ofWord_cons_apply l w p).symm, potential_step] at ih
    simp only [linExp, fallTotal, afterLabels]
    push_cast
    obtain ⟨i, b⟩ := l
    cases b <;> simp only [letterSign, upperOffset, lowerOffset, upperPos, lowerPos,
      Bool.false_eq_true, if_false, if_true, Int.cast_neg, Int.cast_one,
      CharTwo.neg_eq] at ih ⊢ <;> split_ifs at ih ⊢ <;> push_cast at ih ⊢ <;>
      linear_combination (norm := (ring_nf; try simp [CharTwo.two_eq_zero])) ih

/-- In a closed state the exponent at a component plus its total fall is even. -/
theorem even_linExp_add_fallTotal (j : C) {w : BraidWord m} {k : Fin w.length → ℕ}
    {c : Fin m → C} {o : Fin m → ℤ} (hc : c ∘ toPerm (ofWord w) = c)
    (ho : afterLabels w k o = o) : Even (linExp j w k c o + fallTotal j w k c) := by
  have h := linExp_add_fallTotal j w k c o
  rw [hc, ho, sub_self] at h
  rw [← ZMod.intCast_eq_zero_iff_even]
  push_cast
  exact h

/-- The pairs of strands of a component that are in the order opposite to that of their origins,
at a level given by the origins of the positions. -/
def componentInversions (j : C) (c : Fin m → C) (τ : Fin m → Fin m) : ZMod 2 :=
  ∑ q, ∑ p, if q < p ∧ τ p < τ q ∧ c (τ q) = j ∧ c (τ p) = j then 1 else 0

lemma componentInversions_step (j : C) (l : Fin (m - 1) × Bool) (c : Fin m → C)
    (τ : Perm (Fin m)) :
    componentInversions j c (τ * letterSwap l : Perm (Fin m)) = componentInversions j c τ +
      if c (τ (left l.1)) = j ∧ c (τ (right l.1)) = j then 1 else 0 := by
  set r := left l.1 with hr
  set r' := right l.1 with hr'
  have hlt : r < r' := by simp [r, r', Fin.lt_def, left, right]
  have hord : ∀ q p : Fin m, (swap r r' q < swap r r' p ↔
      (q < p ∧ ¬(q = r ∧ p = r')) ∨ (q = r' ∧ p = r)) := swap_lt_swap_iff l
  have hne : τ r ≠ τ r' := τ.injective.ne hlt.ne
  calc componentInversions j c (τ * letterSwap l : Perm (Fin m))
      = ∑ q, ∑ p, ((if q < p ∧ τ p < τ q ∧ c (τ q) = j ∧ c (τ p) = j then (1 : ZMod 2) else 0) +
          ((if q = r ∧ p = r' ∧ τ p < τ q ∧ c (τ q) = j ∧ c (τ p) = j then 1 else 0) +
            if q = r' ∧ p = r ∧ τ p < τ q ∧ c (τ q) = j ∧ c (τ p) = j then 1 else 0)) := by
        rw [componentInversions, ← Equiv.sum_comp (swap r r')]
        refine sum_congr rfl fun q _ => ?_
        rw [← Equiv.sum_comp (swap r r')]
        refine sum_congr rfl fun p _ => ?_
        simp only [Perm.mul_apply, show letterSwap l = swap r r' from rfl, swap_apply_self, hord]
        by_cases hA : q = r ∧ p = r'
        · obtain ⟨rfl, rfl⟩ := hA
          simp [hlt, hlt.ne, CharTwo.add_self_eq_zero]
        by_cases hB : q = r' ∧ p = r
        · obtain ⟨rfl, rfl⟩ := hB
          simp [hlt.ne, hlt.not_gt]
        · simp [← and_assoc, hA, hB]
    _ = _ := by
        simp only [sum_add_distrib, componentInversions]
        rw [sum_sum_ite_and r r' (fun q p => τ p < τ q ∧ c (τ q) = j ∧ c (τ p) = j)
            fun _ _ => (1 : ZMod 2),
          sum_sum_ite_and r' r (fun q p => τ p < τ q ∧ c (τ q) = j ∧ c (τ p) = j)
            fun _ _ => (1 : ZMod 2)]
        congr 1
        rcases lt_or_gt_of_ne hne with h | h <;>
          by_cases h₁ : c (τ r) = j <;> by_cases h₂ : c (τ r') = j <;>
          simp [h, h.not_gt, h₁, h₂]

lemma linkForm_indicator (j : C) : ∀ (w : BraidWord m) (c : Fin m → C) (τ : Perm (Fin m)),
    (linkForm w (c ∘ τ) (fun i => if i = j then 1 else 0) : ZMod 2) =
      componentInversions j c (τ * toPerm (ofWord w) : Perm (Fin m)) -
        componentInversions j c τ
  | [], _, _ => by simp [linkForm]
  | l :: w, c, τ => by
    have ih := linkForm_indicator j w c (τ * letterSwap l)
    rw [componentInversions_step, show τ * letterSwap l * toPerm (ofWord w) =
      τ * toPerm (ofWord (l :: w)) from Equiv.ext fun p => by
        simp only [Perm.mul_apply, toPerm_ofWord_cons_apply], Perm.coe_mul τ (letterSwap l)] at ih
    simp only [linkForm]
    push_cast
    rw [show (c ∘ τ) ∘ letterSwap l = c ∘ (τ ∘ letterSwap l) from rfl]
    obtain ⟨i, b⟩ := l
    cases b <;> simp only [letterSign, upperPos, lowerPos, Function.comp_apply,
      Bool.false_eq_true, if_false, if_true, Int.cast_neg, Int.cast_one, CharTwo.neg_eq,
      one_mul] <;>
      by_cases h₁ : c (τ (left i)) = j <;> by_cases h₂ : c (τ (right i)) = j <;>
      simp only [h₁, h₂, and_self, and_true, and_false, if_true, if_false] at ih ⊢ <;>
      linear_combination (norm := (ring_nf; simp)) ih

/-- A component whose self-writhe vanishes has an odd number of strands. -/
theorem odd_card_component (j : C) {w : BraidWord m} {c : Fin m → C}
    (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q) (hj : ∃ p, c p = j)
    (hw : linkForm w c (fun i => if i = j then 1 else 0) = 0) :
    Odd (univ.filter fun p => c p = j).card := by
  obtain ⟨p₀, hp₀⟩ := hj
  set ρ := toPerm (ofWord w)
  have hinv : ∀ p, c (ρ p) = c p := fun p => ((hc _ _).2 ⟨1, by simp⟩).symm
  have hA : ρ.IsCycleOn ((univ.filter fun p => c p = j : Finset (Fin m)) : Set (Fin m)) := by
    refine ⟨Set.BijOn.mk (fun p hp => by simpa [hinv] using hp) ρ.injective.injOn
      fun p hp => ⟨ρ.symm p, ?_, by simp⟩, fun p hp q hq => (hc p q).1 ?_⟩
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      rw [← hinv, apply_symm_apply, hp]
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    rw [hp, hq]
  have h := FiniteType.sum_inversions_of_isCycleOn ρ ⟨p₀, by simp [hp₀]⟩ hA
  have h' := linkForm_indicator j w c 1
  rw [Perm.coe_one, Function.comp_id, hw, Int.cast_zero, one_mul] at h'
  have h0 : componentInversions j c id = 0 := by
    refine sum_eq_zero fun q _ => sum_eq_zero fun p _ => if_neg ?_
    rintro ⟨h₁, h₂, -⟩
    exact lt_asymm h₁ h₂
  rw [h0, sub_zero] at h'
  have hsum : componentInversions j c ρ =
      ((univ.filter fun p => c p = j).card : ZMod 2) + 1 := by
    rw [← h, componentInversions, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_filter]
    split_ifs with hq
    · refine sum_congr rfl fun p _ => ?_
      simp only [hinv, hq, true_and]
      split_ifs <;> simp_all
    · exact sum_eq_zero fun p _ => if_neg fun h => hq (by rw [← hinv]; exact h.2.2.1)
  rw [← h'] at hsum
  rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even]
  intro h0'
  rw [h0', zero_add] at hsum
  exact zero_ne_one hsum

end Canon.BraidWord

end
