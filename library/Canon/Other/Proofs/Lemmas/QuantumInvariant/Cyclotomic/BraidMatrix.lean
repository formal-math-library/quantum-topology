import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureNetwork
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.IrreducibleBraiding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidSum

/-!
# The matrices of a braid on irreducible modules of several dimensions

For `A` of infinite order the braiding of two irreducible modules has the integral entries of a
crossing. So the matrix of a word on the sum of the irreducible modules of the colours is, between
two labellings inside the boxes, the sum over the steps of the terms of the states: a state whose
labels leave the boxes on the way counts for nothing.

## Main results

* `Canon.BraidWord.wordMatrix_colourWeight`, `Canon.BraidWord.sum_mul_wordMatrix_colourWeight`.
-/

noncomputable section

open Finset

namespace Canon.BraidWord

open BraidGroup QHolonomicity
open MelvinMorton (letterMatrix wordMatrix)

section Ring

variable {R : Type*} [CommRing R] {m : ℕ}

/-- A state with a label at or above its dimension at the top and inside the boxes at the bottom
has no weight. -/
theorem stateTerm_eq_zero_of_le (A : Rˣ) : ∀ (w : BraidWord m) (k : Fin w.length → ℕ)
    (N x : Fin m → ℤ),
    (∃ p, N p ≤ x p) → (∀ p, afterLabels w k x p < N (toPerm (ofWord w) p)) →
    stateTerm A w k N x = 0
  | [], k, N, x, ⟨p, hp⟩, h => by
    have := h p
    simp only [afterLabels, show toPerm (ofWord ([] : BraidWord m)) p = p by simp] at this
    omega
  | l :: w, k, N, x, ⟨p, hp⟩, h => by
    rw [stateTerm]
    refine (eq_or_ne _ 0).elim (fun h0 => mul_eq_zero_of_left h0 _)
      fun hne => mul_eq_zero_of_right _ ?_
    refine stateTerm_eq_zero_of_le A w _ _ _ ?_ fun q => ?_
    · rcases eq_or_ne p (upperPos l) with rfl | hu
      · refine ⟨lowerPos l, ?_⟩
        rw [stepLabels_lowerPos, Function.comp_apply, letterSwap_lowerPos]
        by_contra hlt
        exact hne (mul_eq_zero_of_right _ (fallFactor_eq_zero_of_cross _ hp (by omega)))
      rcases eq_or_ne p (lowerPos l) with rfl | hd
      · refine ⟨upperPos l, ?_⟩
        rw [stepLabels_upperPos, Function.comp_apply, letterSwap_upperPos]
        omega
      · exact ⟨p, by rwa [stepLabels_of_ne _ _ hu hd, Function.comp_apply,
          letterSwap_of_ne hu hd]⟩
    · rw [Function.comp_apply, ← toPerm_ofWord_cons_apply]
      exact h q

end Ring

variable {K : Type*} [Field K] {m : ℕ} {C : Type*}

/-- The crossing weights on the sum of the irreducible modules of the dimensions `n`. -/
def colourWeight [DecidableEq C] [Fintype C] (A : Kˣ) (n : C → ℕ) (pos : Bool) :
    (Σ j, Fin (n j)) → (Σ j, Fin (n j)) → (Σ j, Fin (n j)) → (Σ j, Fin (n j)) → K :=
  WeightModule.braiding A pos (WeightModule.sum fun j => WeightModule.irreducible A (n j))
    (WeightModule.sum fun j => WeightModule.irreducible A (n j))

/-- The braiding of two irreducible modules has the integral entries of a crossing. -/
theorem transitionEntry_eq_crossingEntry {A : Kˣ} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (pos : Bool)
    {N M a b a' b' : ℕ} (ha : a < N) (hb' : b' < M) :
    transitionEntry A pos ((N : ℤ) - 1) ((M : ℤ) - 1) (a : ℕ) (b : ℕ) (a' : ℕ) (b' : ℕ) =
      if a' ≤ a ∧ a' + b' = a + b then crossingEntry A pos N M a b (a - a') else 0 := by
  rw [transitionEntry]
  by_cases h : a' ≤ a ∧ a' + b' = a + b
  swap
  · rw [if_neg h]
    split_ifs with h'
    · rw [irreducibleEntry, cutOff_of_neg (fun n => raisingScalar A pos ^ n) (by omega)]
      simp
    · rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
  rw [if_pos h, if_pos (by omega), Nat.add_sub_cancel_left,
    show ((a' + k : ℕ) : ℤ) - (a' : ℕ) = (k : ℕ) by push_cast; ring,
    show (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) by omega,
    show (M : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) by omega,
    irreducibleEntry_natCast A (by omega) (by omega) (by omega), crossingEntry, fallFactor,
    qChoose_natCast, show (N : ℤ) - 1 - ((a' + k : ℕ) : ℤ) + (k : ℕ) =
      ((N - 1 - (a' + k) + k : ℕ) : ℤ) by omega,
    show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega, show ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 by omega,
    qBraceProd_eq_qBinom_mul]
  set v := quantumUnit A
  have hself : ∀ j : ℕ, qBraceProd v j j = ((v : K) - ((v⁻¹ : Kˣ) : K)) ^ j * qFactorial v j := by
    intro j
    induction j with
    | zero => simp [qFactorial_zero]
    | succ j ih =>
      rw [qBraceProd_succ', qBrace_natCast, Nat.cast_succ, add_sub_cancel_right, ih,
        qFactorial_succ, pow_succ]
      ring
  have h₁ := qBinom_mul_qFactorial v k a'
  have h₂ := qBinom_mul_qFactorial v k (N - 1 - (a' + k))
  rw [show k + a' = a' + k by ring] at h₁
  rw [show k + (N - 1 - (a' + k)) = N - 1 - (a' + k) + k by ring] at h₂
  rw [hself, Nat.add_sub_cancel, ← h₁, ← h₂]
  have n₂ : qFactorial v a' ≠ 0 := qFactorial_quantumUnit_ne_zero hA a'
  have n₃ : qFactorial v (N - 1 - (a' + k)) ≠ 0 :=
    qFactorial_quantumUnit_ne_zero hA (N - 1 - (a' + k))
  have hr : raisingScalar A pos ^ k =
      (if pos then (1 : K) else -1) ^ k * ((v : K) - ((v⁻¹ : Kˣ) : K)) ^ k := by
    rw [← mul_pow]
    congr 1
    cases pos <;> simp [raisingScalar, v]
  rw [hr, show A ^ 2 = v from rfl]
  field_simp

variable [DecidableEq C] [Fintype C] {A : Kˣ} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) {n : C → ℕ}
include hA

/-- The weight of a crossing keeps the colours of the strands. -/
theorem colourWeight_apply (pos : Bool) (u l u' l' : Σ j, Fin (n j)) :
    colourWeight A n pos u l u' l' =
      if u'.1 = u.1 ∧ l'.1 = l.1 ∧ (u'.2 : ℕ) ≤ u.2 ∧ (u'.2 : ℕ) + l'.2 = u.2 + l.2 then
        crossingEntry A pos (n u.1) (n l.1) (u.2 : ℕ) (l.2 : ℕ) ((u.2 : ℕ) - u'.2)
      else 0 := by
  obtain ⟨j, a⟩ := u
  obtain ⟨i, b⟩ := l
  obtain ⟨j', a'⟩ := u'
  obtain ⟨i', b'⟩ := l'
  rw [colourWeight, WeightModule.braiding_sum]
  by_cases h : j' = j ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := h
    rw [dif_pos ⟨rfl, rfl⟩, WeightModule.braiding_irreducible hA]
    exact (transitionEntry_eq_crossingEntry hA pos a.isLt b'.isLt).trans
      (if_congr (by simp) rfl rfl)
  · rw [dif_neg h, if_neg fun e => h ⟨e.1, e.2.1⟩]

/-- The matrix of a letter sends a labelling to the labellings that the steps give. -/
theorem letterMatrix_colourWeight {B : ℕ} (hB : ∀ j, n j ≤ B) (l : Fin (m - 1) × Bool)
    (s t : Fin m → Σ j, Fin (n j)) :
    letterMatrix (colourWeight A n) l s t = ∑ k ∈ range B,
      if (fun p => (t p).1) = (fun p => (s p).1) ∘ letterSwap l ∧
          (fun p => ((t p).2 : ℤ)) = stepLabels l k (fun p => ((s p).2 : ℤ)) then
        crossingEntry A l.2 (n (s (upperPos l)).1) (n (s (lowerPos l)).1)
          ((s (upperPos l)).2 : ℕ) ((s (lowerPos l)).2 : ℕ) k
      else 0 := by
  have hsame : ∀ {x y : Σ j, Fin (n j)}, x.1 = y.1 → ((x.2 : ℕ) : ℤ) = (y.2 : ℕ) → x = y := by
    rintro ⟨j, a⟩ ⟨i, b⟩ (rfl : j = i) h
    exact congrArg _ (Fin.ext (by exact_mod_cast h))
  set P : Prop := (∀ p, p ≠ upperPos l → p ≠ lowerPos l → t p = s p) ∧
    (t (lowerPos l)).1 = (s (upperPos l)).1 ∧ (t (upperPos l)).1 = (s (lowerPos l)).1 ∧
    ((t (lowerPos l)).2 : ℕ) ≤ (s (upperPos l)).2 ∧
    ((t (lowerPos l)).2 : ℕ) + (t (upperPos l)).2 = (s (upperPos l)).2 + (s (lowerPos l)).2
  have hlhs : letterMatrix (colourWeight A n) l s t = if P then
      crossingEntry A l.2 (n (s (upperPos l)).1) (n (s (lowerPos l)).1) ((s (upperPos l)).2 : ℕ)
        ((s (lowerPos l)).2 : ℕ) (((s (upperPos l)).2 : ℕ) - (t (lowerPos l)).2) else 0 := by
    obtain ⟨i, b⟩ := l
    cases b <;> simp only [letterMatrix, Matrix.of_apply, upperPos, lowerPos, Bool.false_eq_true,
      if_false, if_true, colourWeight_apply hA, P, ← ite_and] <;>
      exact if_congr (and_congr_left fun _ => forall_congr' fun p => by tauto) rfl rfl
  have hiff : ∀ k : ℕ, ((fun p => (t p).1) = (fun p => (s p).1) ∘ letterSwap l ∧
      (fun p => ((t p).2 : ℤ)) = stepLabels l k (fun p => ((s p).2 : ℤ))) ↔
      P ∧ k = ((s (upperPos l)).2 : ℕ) - (t (lowerPos l)).2 := by
    intro k
    constructor
    · rintro ⟨h₁, h₂⟩
      have c₁ := congrFun h₁ (upperPos l)
      have c₂ := congrFun h₁ (lowerPos l)
      have e₁ := congrFun h₂ (upperPos l)
      have e₂ := congrFun h₂ (lowerPos l)
      simp only [Function.comp_apply, letterSwap_upperPos, letterSwap_lowerPos,
        stepLabels_upperPos, stepLabels_lowerPos] at c₁ c₂ e₁ e₂
      refine ⟨⟨fun p hu hd => hsame ?_ ?_, c₂, c₁, by omega, by omega⟩, by omega⟩
      · simpa [letterSwap_of_ne hu hd] using congrFun h₁ p
      · simpa [stepLabels_of_ne _ _ hu hd] using congrFun h₂ p
    · rintro ⟨⟨hrest, c₂, c₁, hle, hsum⟩, rfl⟩
      refine ⟨funext fun p => ?_, funext fun p => ?_⟩ <;>
        rcases eq_or_ne p (upperPos l) with rfl | hu
      · simpa [letterSwap_upperPos] using c₁
      · rcases eq_or_ne p (lowerPos l) with rfl | hd
        · simpa [letterSwap_lowerPos] using c₂
        · simp [letterSwap_of_ne hu hd, hrest p hu hd]
      · rw [stepLabels_upperPos]
        omega
      · rcases eq_or_ne p (lowerPos l) with rfl | hd
        · rw [stepLabels_lowerPos]
          omega
        · rw [stepLabels_of_ne _ _ hu hd, hrest p hu hd]
  rw [hlhs]
  simp only [hiff]
  split_ifs with h
  · rw [sum_eq_single (((s (upperPos l)).2 : ℕ) - (t (lowerPos l)).2)]
    · rw [if_pos ⟨h, rfl⟩]
    · intro k _ hk
      rw [if_neg fun e => hk e.2]
    · intro hk
      have := hB (s (upperPos l)).1
      have := (s (upperPos l)).2.isLt
      exact absurd (mem_range.2 (by omega)) hk
  · exact (sum_eq_zero fun k _ => if_neg fun e => h e.1).symm

/-- The matrix of a word between two labellings is the sum over the steps of the terms of the
states. -/
theorem wordMatrix_colourWeight {B : ℕ} (hB : ∀ j, n j ≤ B) :
    ∀ (w : BraidWord m) (s t : Fin m → Σ j, Fin (n j)),
      wordMatrix w (colourWeight A n) s t =
        if (fun p => (t p).1) = (fun p => (s p).1) ∘ toPerm (ofWord w) then
          ∑ k ∈ Fintype.piFinset (fun _ : Fin w.length => range B),
            if afterLabels w k (fun p => ((s p).2 : ℤ)) = (fun p => ((t p).2 : ℤ)) then
              stateTerm A w k (fun p => (n (s p).1 : ℤ)) (fun p => ((s p).2 : ℤ)) else 0
        else 0
  | [], s, t => by
    have hs : s = t ↔ (fun p => (t p).1) = (fun p => (s p).1) ∧
        (fun p => ((s p).2 : ℤ)) = fun p => ((t p).2 : ℤ) := by
      refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ => funext fun p => ?_⟩
      exact Sigma.ext (congrFun h₁ p).symm ((Fin.heq_ext_iff
        (congrArg n (congrFun h₁ p).symm)).2 (by exact_mod_cast congrFun h₂ p))
    rw [wordMatrix, List.map_nil, List.prod_nil, Matrix.one_apply,
      show (fun p => (s p).1) ∘ toPerm (ofWord ([] : BraidWord m)) = fun p => (s p).1 by
        funext p; simp]
    simp only [List.length_nil, Fintype.piFinset_of_isEmpty, univ_unique, sum_singleton,
      afterLabels, stateTerm]
    by_cases h : s = t
    · rw [if_pos h]
      exact ((if_pos (hs.1 h).1).trans (if_pos (hs.1 h).2)).symm
    · rw [if_neg h]
      exact (ite_eq_right_iff.2 fun h₁ => ite_eq_right_iff.2 fun h₂ =>
        absurd (hs.2 ⟨h₁, h₂⟩) h).symm
  | l :: w, s, t => by
    set cs := fun p => (s p).1
    set xs := fun p => ((s p).2 : ℤ)
    have hperm : cs ∘ toPerm (ofWord (l :: w)) = (cs ∘ letterSwap l) ∘ toPerm (ofWord w) :=
      funext fun p => congrArg cs (toPerm_ofWord_cons_apply l w p)
    rw [wordMatrix, List.map_cons, List.prod_cons, Matrix.mul_apply]
    simp only [show (w.map (letterMatrix (colourWeight A n))).prod = wordMatrix w (colourWeight A n)
      from rfl, letterMatrix_colourWeight hA hB l, wordMatrix_colourWeight hB w,
      Finset.sum_mul, ite_mul, zero_mul]
    rw [sum_comm, hperm]
    by_cases hc : (fun p => (t p).1) = (cs ∘ letterSwap l) ∘ toPerm (ofWord w)
    swap
    · rw [if_neg hc]
      refine sum_eq_zero fun k _ => sum_eq_zero fun r _ => ?_
      split_ifs with hr hr'
      · exact absurd (hr'.trans (congrArg (· ∘ _) hr.1)) hc
      · exact mul_zero _
      · rfl
    rw [if_pos hc]
    have hcons : ∀ f : (Fin (l :: w).length → ℕ) → K,
        ∑ k ∈ Fintype.piFinset (fun _ : Fin (l :: w).length => range B), f k =
          ∑ k ∈ range B, ∑ k' ∈ Fintype.piFinset (fun _ : Fin w.length => range B),
            f (Fin.cons k k') := fun f => by
      rw [← sum_product']
      refine sum_nbij' (fun k => (k 0, Fin.tail k)) (fun q => Fin.cons q.1 q.2) ?_ ?_ ?_ ?_ ?_
      · exact fun k hk => mem_product.2 ⟨Fintype.mem_piFinset.1 hk 0,
          Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 hk i.succ⟩
      · refine fun q hq => Fintype.mem_piFinset.2 fun i => ?_
        rcases mem_product.1 hq with ⟨h0, h1⟩
        cases i using Fin.cases with
        | zero => simpa using h0
        | succ i => simpa using Fintype.mem_piFinset.1 h1 i
      · exact fun k _ => Fin.cons_self_tail k
      · exact fun q _ => by simp
      · exact fun k _ => by simp
    rw [hcons]
    refine sum_congr rfl fun k _ => ?_
    simp only [afterLabels, stateTerm, Fin.cons_zero, Fin.cons_succ]
    by_cases hbox : ∀ p, 0 ≤ stepLabels l k xs p ∧ stepLabels l k xs p < n ((cs ∘ letterSwap l) p)
    · let r : Fin m → Σ j, Fin (n j) := fun p => ⟨(cs ∘ letterSwap l) p,
        ⟨(stepLabels l k xs p).toNat, by have := hbox p; omega⟩⟩
      have hr₂ : (fun p => ((r p).2 : ℤ)) = stepLabels l k xs :=
        funext fun p => by simp [r, Int.toNat_of_nonneg (hbox p).1]
      rw [sum_eq_single r]
      · rw [if_pos ⟨rfl, hr₂⟩, if_pos hc, hr₂, mul_sum]
        refine sum_congr rfl fun k' _ => ?_
        simp only [mul_ite, mul_zero]
        rfl
      · intro q _ hq
        refine if_neg fun ⟨h₁, h₂⟩ => hq (funext fun p => ?_)
        exact Sigma.ext (congrFun h₁ p) ((Fin.heq_ext_iff (congrArg n (congrFun h₁ p))).2
          (by exact_mod_cast (congrFun h₂ p).trans (congrFun hr₂ p).symm))
      · simp
    refine (sum_eq_zero fun q _ => if_neg fun e => hbox fun p => ?_).trans ?_
    · rw [← congrFun e.2 p, ← congrFun e.1 p]
      exact ⟨by positivity, by exact_mod_cast (q p).2.isLt⟩
    refine (sum_eq_zero fun k' _ => ?_).symm
    split_ifs with haft
    swap
    · rfl
    by_cases hk : (k : ℤ) ≤ xs (upperPos l)
    swap
    · rw [show xs (upperPos l) = ((s (upperPos l)).2 : ℕ) from rfl] at hk ⊢
      rw [crossingEntry, fallFactor_eq_zero_of_lt _ (by positivity) (by omega), mul_zero,
        zero_mul]
    push Not at hbox
    obtain ⟨p, hp⟩ := hbox
    have h0 : 0 ≤ stepLabels l k xs p := by
      rcases eq_or_ne p (upperPos l) with rfl | hu
      · rw [stepLabels_upperPos]; positivity
      rcases eq_or_ne p (lowerPos l) with rfl | hd
      · rw [stepLabels_lowerPos]; omega
      · rw [stepLabels_of_ne _ _ hu hd]; positivity
    rw [stateTerm_eq_zero_of_le A w k' _ _ ⟨p, hp h0⟩ fun q => ?_, mul_zero]
    rw [haft]
    simp only [Function.comp_apply]
    rw [show (s (letterSwap l (toPerm (ofWord w) q))).1 = (t q).1 from (congrFun hc q).symm]
    exact_mod_cast (t q).2.isLt

/-- A weighted trace of the matrix of a word over the labellings of the colours `c`. -/
theorem sum_mul_wordMatrix_colourWeight (w : BraidWord m) (c : Fin m → C)
    (hc : c ∘ toPerm (ofWord w) = c) (f : (Fin m → ℤ) → K) :
    ∑ s : Fin m → Σ j, Fin (n j),
        (if (fun p => (s p).1) = c then f (fun p => ((s p).2 : ℤ)) else 0) *
          wordMatrix w (colourWeight A n) s s =
      ∑ x ∈ colourBox c n, f x * closedSum A w c n x := by
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_bij (fun s _ p => ((s p).2 : ℤ)) ?_ ?_ ?_ ?_
  · intro s hs
    obtain rfl := (mem_filter.1 hs).2
    exact Fintype.mem_piFinset.2 fun p => mem_Ico.2 ⟨by positivity, by exact_mod_cast (s p).2.isLt⟩
  · intro s hs t ht h
    have e := (mem_filter.1 hs).2.trans (mem_filter.1 ht).2.symm
    funext p
    exact Sigma.ext (congrFun e p) ((Fin.heq_ext_iff (congrArg n (congrFun e p))).2
      (by exact_mod_cast congrFun h p))
  · intro x hx
    refine ⟨fun p => ⟨c p, ⟨(x p).toNat, ?_⟩⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, funext fun p => ?_⟩
    · have := mem_Ico.1 (Fintype.mem_piFinset.1 hx p)
      omega
    · exact Int.toNat_of_nonneg (mem_Ico.1 (Fintype.mem_piFinset.1 hx p)).1
  · intro s hs
    obtain rfl := (mem_filter.1 hs).2
    rw [wordMatrix_colourWeight hA (fun j => le_sup (mem_univ j)) w s s, if_pos hc.symm, closedSum]

end Canon.BraidWord

end
