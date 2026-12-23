import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.IrreducibleEntry
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Basic
import Canon.Other.Proofs.Braid.Basic

/-!
# The terms of the state sum of a braid in integral colours

A state of a braid word on strands coloured by the irreducible modules of the quantum `sl₂` is
given by the labels at the top and the step of each crossing. Its term is a product of entries
that are integral Laurent polynomials in `A` and make sense in all integral colours. A label
never falls across zero or across the colour of its strand, and shifting the labels of a strand
by its colour turns the colour into its negative.

## Main definitions

* `Canon.crossingEntry`: the entry of a crossing in integral colours.
* `Canon.BraidWord.stateTerm`: the product of the entries of a state.
* `Canon.BraidWord.fallProd`: the product of the falls of one component.

## Main results

* `Canon.BraidWord.le_iff_of_sameCycle`: along a state with a nonzero term the labels stay on one
  side of zero and of their dimensions.
-/

noncomputable section

open Finset

namespace Canon

open QHolonomicity (entryExponent)

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The factor of a fall by `k` from the label `a` on a strand of dimension `N`. -/
def fallFactor (v : Rˣ) (N a : ℤ) (k : ℕ) : R := qChoose v a k * qBraceProd v (N - 1 - a + k) k

lemma map_fallFactor {S : Type*} [CommRing S] (φ : R →+* S) (v : Rˣ) (N a : ℤ) (k : ℕ) :
    φ (fallFactor v N a k) = fallFactor (Units.map (φ : R →* S) v) N a k := by
  simp [fallFactor, map_qChoose, map_qBraceProd]

/-- A label cannot fall across zero. -/
lemma fallFactor_eq_zero_of_lt (v : Rˣ) {N a : ℤ} {k : ℕ} (ha : 0 ≤ a) (hk : a < k) :
    fallFactor v N a k = 0 := by
  lift a to ℕ using ha
  rw [fallFactor, qChoose_natCast, qBinom_eq_zero_of_lt _ (by omega), zero_mul]

/-- A label cannot fall across its colour. -/
lemma fallFactor_eq_zero_of_cross (v : Rˣ) {N a : ℤ} {k : ℕ} (ha : N ≤ a) (hk : a < N + k) :
    fallFactor v N a k = 0 := by
  rw [fallFactor, qBraceProd_eq_zero _ (j := (N - 1 - a + k).toNat) (by omega)
    (by rw [Int.toNat_of_nonneg (by omega), sub_self]; exact qBrace_zero _), mul_zero]

/-- `{k - a - 1}_k = (-1)^k {a}_k`. -/
lemma qBraceProd_neg (v : Rˣ) (a : ℤ) (k : ℕ) :
    qBraceProd v ((k : ℤ) - a - 1) k = (-1) ^ k * qBraceProd v a k := by
  rw [qBraceProd, qBraceProd, ← prod_range_reflect,
    show (-1 : R) ^ k = ∏ _j ∈ range k, (-1 : R) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), neg_one_mul, ← qBrace_neg]
  push_cast
  ring_nf

/-- Shifting the labels of a strand by its colour negates the colour. -/
lemma fallFactor_neg (v : Rˣ) (N a : ℤ) (k : ℕ) :
    fallFactor v (-N) a k = fallFactor v N (a + N) k := by
  rw [fallFactor, fallFactor, show -N - 1 - a + (k : ℤ) = k - (N + a) - 1 by ring,
    show N - 1 - (a + N) + (k : ℤ) = k - a - 1 by ring, qBraceProd_neg, qBraceProd_neg,
    add_comm a N, qBraceProd_eq_qChoose_mul v a, qBraceProd_eq_qChoose_mul v (N + a)]
  ring

/-- The entry at step `k` of a crossing, its upper strand of dimension `N` in the label `a` and
its lower one of dimension `M` in the label `b`; the upper label falls by `k`, the lower rises. -/
def crossingEntry (pos : Bool) (N M a b : ℤ) (k : ℕ) : R :=
  (if pos then 1 else -1) ^ k * ((A ^ entryExponent pos (N - 1) (M - 1) a b k : Rˣ) : R) *
    fallFactor (A ^ 2) N a k

lemma map_crossingEntry {S : Type*} [CommRing S] (φ : R →+* S) (pos : Bool) (N M a b : ℤ) (k : ℕ) :
    φ (crossingEntry A pos N M a b k) =
      crossingEntry (Units.map (φ : R →* S) A) pos N M a b k := by
  have h2 : Units.map (φ : R →* S) (A ^ 2) = Units.map (φ : R →* S) A ^ 2 := map_pow _ _ _
  simp only [crossingEntry, map_mul, map_pow, map_fallFactor, h2]
  cases pos <;> simp [← map_zpow]

namespace BraidWord

open BraidGroup Equiv

variable {m : ℕ}

/-- The position of the upper strand above a letter. -/
def upperPos (l : Fin (m - 1) × Bool) : Fin m := if l.2 then right l.1 else left l.1

/-- The position of the lower strand above a letter. -/
def lowerPos (l : Fin (m - 1) × Bool) : Fin m := if l.2 then left l.1 else right l.1

/-- The transposition of a letter. -/
def letterSwap (l : Fin (m - 1) × Bool) : Perm (Fin m) := swap (left l.1) (right l.1)

lemma letterSwap_upperPos (l : Fin (m - 1) × Bool) : letterSwap l (upperPos l) = lowerPos l := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [letterSwap, upperPos, lowerPos]

lemma letterSwap_lowerPos (l : Fin (m - 1) × Bool) : letterSwap l (lowerPos l) = upperPos l := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [letterSwap, upperPos, lowerPos]

lemma upperPos_ne_lowerPos (l : Fin (m - 1) × Bool) : upperPos l ≠ lowerPos l := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [upperPos, lowerPos, left, right, Fin.ext_iff]

lemma letterSwap_of_ne {l : Fin (m - 1) × Bool} {p : Fin m} (h₁ : p ≠ upperPos l)
    (h₂ : p ≠ lowerPos l) : letterSwap l p = p := by
  obtain ⟨i, b⟩ := l
  refine swap_apply_of_ne_of_ne ?_ ?_ <;> cases b <;> simp_all [upperPos, lowerPos]

lemma toPerm_ofWord_cons_apply (l : Fin (m - 1) × Bool) (w : BraidWord m) (p : Fin m) :
    toPerm (ofWord (l :: w)) p = letterSwap l (toPerm (ofWord w) p) := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [letterSwap, swap_inv]

/-- The labels below a letter: the upper strand arrives lower by `k`, the lower higher by `k`. -/
def stepLabels (l : Fin (m - 1) × Bool) (k : ℕ) (x : Fin m → ℤ) (p : Fin m) : ℤ :=
  x (letterSwap l p) + if p = upperPos l then (k : ℤ) else if p = lowerPos l then -(k : ℤ) else 0

lemma stepLabels_upperPos (l : Fin (m - 1) × Bool) (k : ℕ) (x : Fin m → ℤ) :
    stepLabels l k x (upperPos l) = x (lowerPos l) + k := by
  rw [stepLabels, letterSwap_upperPos, if_pos rfl]

lemma stepLabels_lowerPos (l : Fin (m - 1) × Bool) (k : ℕ) (x : Fin m → ℤ) :
    stepLabels l k x (lowerPos l) = x (upperPos l) - k := by
  rw [stepLabels, letterSwap_lowerPos, if_neg (upperPos_ne_lowerPos l).symm, if_pos rfl,
    sub_eq_add_neg]

lemma stepLabels_of_ne {l : Fin (m - 1) × Bool} (k : ℕ) (x : Fin m → ℤ) {p : Fin m}
    (h₁ : p ≠ upperPos l) (h₂ : p ≠ lowerPos l) : stepLabels l k x p = x p := by
  rw [stepLabels, letterSwap_of_ne h₁ h₂, if_neg h₁, if_neg h₂, add_zero]

/-- The labels at the bottom of a word, from those at the top and the steps of the crossings. -/
def afterLabels : (w : BraidWord m) → (Fin w.length → ℕ) → (Fin m → ℤ) → Fin m → ℤ
  | [], _, x => x
  | l :: w, k, x => afterLabels w (fun i => k i.succ) (stepLabels l (k 0) x)

/-- The product of the falls of the strands of one component `j`, given by the component of each
position at the top, at the dimension `n` of that component. -/
def fallProd {C : Type*} [DecidableEq C] (v : Rˣ) (j : C) (n : ℤ) :
    (w : BraidWord m) → (Fin w.length → ℕ) → (Fin m → C) → (Fin m → ℤ) → R
  | [], _, _, _ => 1
  | l :: w, k, c, x =>
    (if c (upperPos l) = j then fallFactor v n (x (upperPos l)) (k 0) else 1) *
      fallProd v j n w (fun i => k i.succ) (c ∘ letterSwap l) (stepLabels l (k 0) x)

/-- The product of the entries of a state, given by the labels at the top and the steps. -/
def stateTerm : (w : BraidWord m) → (Fin w.length → ℕ) → (Fin m → ℤ) → (Fin m → ℤ) → R
  | [], _, _, _ => 1
  | l :: w, k, N, x =>
    crossingEntry A l.2 (N (upperPos l)) (N (lowerPos l)) (x (upperPos l)) (x (lowerPos l)) (k 0) *
      stateTerm w (fun i => k i.succ) (N ∘ letterSwap l) (stepLabels l (k 0) x)

/-- A change of the top labels moves with the strands. -/
lemma afterLabels_add : ∀ (w : BraidWord m) (k : Fin w.length → ℕ) (x y : Fin m → ℤ),
    afterLabels w k (x + y) = afterLabels w k x + y ∘ toPerm (ofWord w)
  | [], _, x, y => by simp [afterLabels]
  | l :: w, k, x, y => by
    have h : stepLabels l (k 0) (x + y) = stepLabels l (k 0) x + y ∘ letterSwap l := by
      ext p
      simp only [stepLabels, Pi.add_apply, Function.comp_apply]
      ring
    rw [afterLabels, afterLabels, h, afterLabels_add w]
    refine congrArg _ (funext fun p => ?_)
    simp only [Function.comp_apply]
    rw [toPerm_ofWord_cons_apply]

lemma map_stateTerm {S : Type*} [CommRing S] (φ : R →+* S) :
    ∀ (w : BraidWord m) (k : Fin w.length → ℕ) (N x : Fin m → ℤ),
      φ (stateTerm A w k N x) = stateTerm (Units.map (φ : R →* S) A) w k N x
  | [], _, _, _ => by simp [stateTerm]
  | l :: w, k, N, x => by simp [stateTerm, map_crossingEntry, map_stateTerm φ w]

variable {C : Type*} [DecidableEq C] {v : Rˣ} {j : C} {n : ℤ}

/-- A label of the component at or above a threshold, zero or the dimension, stays there. -/
lemma le_afterLabels {θ : ℤ} (hθ : θ = 0 ∨ θ = n) :
    ∀ {w : BraidWord m} {k : Fin w.length → ℕ} {c : Fin m → C} {x : Fin m → ℤ},
      fallProd v j n w k c x ≠ 0 → ∀ p, c (toPerm (ofWord w) p) = j →
        θ ≤ x (toPerm (ofWord w) p) → θ ≤ afterLabels w k x p
  | [], _, _, _, _, p, _, h => by simpa [afterLabels] using h
  | l :: w, k, c, x, ht, p, hc, h => by
    rw [fallProd] at ht
    rw [toPerm_ofWord_cons_apply] at h hc
    refine le_afterLabels hθ (right_ne_zero_of_mul ht) p hc ?_
    set q := toPerm (ofWord w) p
    rcases eq_or_ne q (upperPos l) with hu | hu
    · rw [hu, letterSwap_upperPos] at h
      rw [hu, stepLabels_upperPos]
      omega
    rcases eq_or_ne q (lowerPos l) with hd | hd
    · rw [hd, letterSwap_lowerPos] at h hc
      rw [hd, stepLabels_lowerPos]
      by_contra hlt
      refine left_ne_zero_of_mul ht ?_
      rw [if_pos hc]
      rcases hθ with e | e <;> rw [e] at h hlt
      · exact fallFactor_eq_zero_of_lt v h (by omega)
      · exact fallFactor_eq_zero_of_cross v h (by omega)
    · rw [stepLabels_of_ne _ _ hu hd]
      rwa [letterSwap_of_ne hu hd] at h

/-- In a closed state with nonzero falls the labels of one component lie on one side of zero and
of the dimension. -/
lemma le_iff_of_sameCycle {θ : ℤ} (hθ : θ = 0 ∨ θ = n) {w : BraidWord m} {k : Fin w.length → ℕ}
    {c : Fin m → C} {x : Fin m → ℤ} (ht : fallProd v j n w k c x ≠ 0)
    (hclosed : afterLabels w k x = x) (hc : c ∘ toPerm (ofWord w) = c) {p q : Fin m}
    (hpq : (toPerm (ofWord w)).SameCycle p q) (hp : c p = j) : θ ≤ x p ↔ θ ≤ x q := by
  have hstep : ∀ r, c r = j → θ ≤ x (toPerm (ofWord w) r) → θ ≤ x r := fun r hr h => by
    have h' := le_afterLabels hθ ht r (by rw [← hr]; exact congrFun hc r) h
    rwa [hclosed] at h'
  have key : ∀ r, c r = j → ∀ i : ℕ,
      c (((toPerm (ofWord w)) ^ i) r) = j ∧ (θ ≤ x (((toPerm (ofWord w)) ^ i) r) → θ ≤ x r) := by
    intro r hr i
    induction i with
    | zero => exact ⟨hr, fun h => h⟩
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ⟨(congrFun hc _).trans ih.1, fun h => ih.2 (hstep _ ih.1 h)⟩
  obtain ⟨i, rfl⟩ := hpq.exists_nat_pow_eq
  obtain ⟨i', hi'⟩ := hpq.symm.exists_nat_pow_eq
  refine ⟨fun h => ?_, (key p hp i).2⟩
  exact (key _ (key p hp i).1 i').2 (by rwa [hi'])

/-- A fall is at most the dimension, for labels inside the box at the top and the bottom. -/
lemma lt_of_fallProd_ne_zero : ∀ {w : BraidWord m} {k : Fin w.length → ℕ} {c : Fin m → C}
    {x : Fin m → ℤ}, fallProd v j n w k c x ≠ 0 →
    (∀ q, c q = j → 0 ≤ x q) →
    (∀ q, c (toPerm (ofWord w) q) = j → afterLabels w k x q < n) →
    ∀ i : Fin w.length, c (toPerm (ofWord (w.take i)) (upperPos (w.get i))) = j → (k i : ℤ) < n
  | [], _, _, _, _, _, _, i => i.elim0
  | l :: w, k, c, x, ht, h0, hn, i => by
    rw [fallProd] at ht
    have ht' := right_ne_zero_of_mul ht
    cases i using Fin.cases with
    | zero =>
      intro hc
      have hu : c (upperPos l) = j := by simpa using hc
      have hne := left_ne_zero_of_mul ht
      rw [if_pos hu] at hne
      have hk : (k 0 : ℤ) ≤ x (upperPos l) := by
        by_contra hlt
        exact hne (fallFactor_eq_zero_of_lt v (h0 _ hu) (by omega))
      have hxn : x (upperPos l) < n := by
        by_contra hle
        have hle : n ≤ x (upperPos l) := by omega
        have hge : n ≤ x (upperPos l) - (k 0 : ℤ) := by
          by_contra hlt
          exact hne (fallFactor_eq_zero_of_cross v hle (by omega))
        obtain ⟨p, hp⟩ := (toPerm (ofWord w)).surjective (lowerPos l)
        have hcp : (c ∘ letterSwap l) (toPerm (ofWord w) p) = j := by
          rw [hp, Function.comp_apply, letterSwap_lowerPos, hu]
        have h := le_afterLabels (θ := n) (.inr rfl) ht' p hcp
          (by rw [hp, stepLabels_lowerPos]; exact hge)
        exact absurd (hn p (by rw [toPerm_ofWord_cons_apply, hp, letterSwap_lowerPos, hu]))
          (not_lt.2 h)
      omega
    | succ i =>
      intro hc
      refine lt_of_fallProd_ne_zero ht' (fun q hq => ?_) (fun q hq => ?_) i ?_
      · rcases eq_or_ne q (upperPos l) with rfl | h₁
        · rw [Function.comp_apply, letterSwap_upperPos] at hq
          rw [stepLabels_upperPos]
          have := h0 _ hq
          omega
        rcases eq_or_ne q (lowerPos l) with rfl | h₂
        · rw [Function.comp_apply, letterSwap_lowerPos] at hq
          rw [stepLabels_lowerPos]
          have hne := left_ne_zero_of_mul ht
          rw [if_pos hq] at hne
          by_contra hlt
          exact hne (fallFactor_eq_zero_of_lt v (h0 _ hq) (by omega))
        · rw [stepLabels_of_ne _ _ h₁ h₂]
          rw [Function.comp_apply, letterSwap_of_ne h₁ h₂] at hq
          exact h0 _ hq
      · rw [Function.comp_apply] at hq
        exact hn q (by rwa [toPerm_ofWord_cons_apply])
      · simp only [Fin.val_succ, List.take_succ_cons, List.get_eq_getElem,
          List.getElem_cons_succ] at hc
        rw [toPerm_ofWord_cons_apply] at hc
        simpa using hc

/-- Shifting the labels of the component by its dimension negates the dimension. -/
lemma fallProd_neg : ∀ (w : BraidWord m) (k : Fin w.length → ℕ) (c : Fin m → C)
    (x : Fin m → ℤ), fallProd v j (-n) w k c x =
      fallProd v j n w k c (x + fun q => if c q = j then n else 0)
  | [], _, _, _ => rfl
  | l :: w, k, c, x => by
    rw [fallProd, fallProd, fallProd_neg w]
    congr 1
    · by_cases h : c (upperPos l) = j
      · simp [h, fallFactor_neg]
      · simp [h]
    · congr 1
      ext q
      simp only [stepLabels, Pi.add_apply, Function.comp_apply]
      ring

end BraidWord

end Canon

end
