import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidMatrix

/-!
# Letters of opposite signs have inverse matrices

Two crossings of opposite signs of the same strands, the same one on top, cancel: the falls by `k`
and then by `r - k` add up to a sum `∑ (-1) ^ k v ^ (± k (r - 1)) [r, k]`, zero for `r > 0`. So
the matrices of two letters of opposite signs at the same positions are inverse to each other.

## Main results

* `Canon.sum_crossingEntry_mul_crossingEntry_not`
* `Canon.BraidWord.letterMatrix_mul_inverse`
-/

noncomputable section

open Finset

namespace Canon

open QHolonomicity

section Entry

variable {R : Type*} [CommRing R] [IsDomain R] (A : Rˣ)

omit [IsDomain R] in
/-- When `A` is not a root of unity the braces of `A ^ 2` do not vanish. -/
lemma qBrace_sq_ne_zero {A : Rˣ} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) {i : ℕ} (hi : 0 < i) :
    qBrace (A ^ 2) i ≠ 0 := fun h => by
  have e : (A ^ 2) ^ (i : ℤ) = (A ^ 2) ^ (-(i : ℤ)) := Units.ext (sub_eq_zero.1 h)
  rw [← zpow_natCast A 2, ← zpow_mul, ← zpow_mul, ← mul_inv_eq_one, ← zpow_neg, ← zpow_add] at e
  have := hA _ e
  omega

/-- `[a, k] [a - k, r - k] = [a, r] [r, k]`. -/
lemma qChoose_mul_qChoose (v : Rˣ) (hv : ∀ i : ℕ, 0 < i → qBrace v i ≠ 0) (a : ℤ) {k r : ℕ}
    (hk : k ≤ r) :
    qChoose v a k * qChoose v (a - k) (r - k) = qChoose v a r * qBinom v r k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  have hne : ∀ t : ℕ, qBraceProd v t t ≠ 0 := fun t => prod_ne_zero_iff.2 fun j hj => by
    rw [← Nat.cast_sub (mem_range.1 hj).le]
    exact hv _ (by have := mem_range.1 hj; omega)
  refine mul_right_cancel₀ (mul_ne_zero (hne k) (hne s)) ?_
  have h₁ := qBraceProd_eq_qChoose_mul v a (k + s)
  have h₂ := qBraceProd_eq_qBinom_mul v (k + s) k
  rw [qBraceProd_add v ((k + s : ℕ) : ℤ) k s,
    show ((k + s : ℕ) : ℤ) - k = s by push_cast; ring, qBraceProd_add v a k s,
    qBraceProd_eq_qChoose_mul v a k, qBraceProd_eq_qChoose_mul v (a - k) s] at h₁
  linear_combination h₁ + qChoose v a (k + s) * qBraceProd v s s * h₂

/-- Two crossings of opposite signs of the same two strands, the same one on top: the falls by
`k` and then by `r - k` cancel unless `r = 0`. -/
theorem sum_crossingEntry_mul_crossingEntry_not (hv : ∀ i : ℕ, 0 < i → qBrace (A ^ 2) i ≠ 0)
    (pos : Bool) (N M a b : ℤ) (r : ℕ) :
    ∑ k ∈ range (r + 1), crossingEntry A pos N M a b k *
        crossingEntry A (!pos) N M (a - k) (b + k) (r - k) =
      if r = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h : entryExponent pos (N - 1) (M - 1) a b 0 +
        entryExponent (!pos) (N - 1) (M - 1) a b 0 = 0 := by
      cases pos <;> simp [entryExponent]
    simp [crossingEntry, fallFactor, ← Units.val_mul, ← zpow_add, h]
  rw [if_neg hr.ne']
  set F := qChoose (A ^ 2) a r * qBraceProd (A ^ 2) (N - 1 - a + r) r
  have hF : ∀ k ≤ r, fallFactor (A ^ 2) N a k * fallFactor (A ^ 2) N (a - k) (r - k) =
      F * qBinom (A ^ 2) r k := by
    intro k hk
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h := qChoose_mul_qChoose (A ^ 2) hv a hk
    rw [Nat.add_sub_cancel_left] at h ⊢
    simp only [F, fallFactor]
    rw [show qBraceProd (A ^ 2) (N - 1 - a + ((k + s : ℕ) : ℤ)) (k + s) =
      qBraceProd (A ^ 2) (N - 1 - a + ((k + s : ℕ) : ℤ)) (s + k) by rw [add_comm k s],
      qBraceProd_add (A ^ 2) _ s k]
    push_cast
    rw [show N - 1 - a + ((k : ℤ) + s) - s = N - 1 - a + k by ring,
      show N - 1 - a + ((k : ℤ) + s) = N - 1 - (a - k) + s by ring]
    linear_combination qBraceProd (A ^ 2) (N - 1 - (a - k) + s) s *
      qBraceProd (A ^ 2) (N - 1 - a + k) k * h
  have hsq : ∀ i : ℤ, ((A ^ 2) ^ i : Rˣ) = A ^ (2 * i) := fun i => by
    rw [← zpow_natCast A 2, ← zpow_mul]
    norm_num
  cases pos
  · have key : ∀ k ∈ range (r + 1), crossingEntry A false N M a b k *
        crossingEntry A (!false) N M (a - k) (b + k) (r - k) =
        ((A ^ ((r : ℤ) * (r - 1)) : Rˣ) : R) * F *
          ((-1) ^ k * (((A ^ 2) ^ (-((k : ℤ) * ((r : ℤ) - 1))) : Rˣ) : R) *
            qBinom (A ^ 2) r k) := by
      intro k hk
      have hk' : k ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hk)
      simp only [crossingEntry, Bool.not_false, Bool.false_eq_true, if_false, if_true, one_pow,
        one_mul, entryExponent, hsq, Nat.cast_sub hk']
      rw [mul_mul_mul_comm, hF k hk', mul_assoc ((-1 : R) ^ k), ← Units.val_mul, ← zpow_add,
        show -((N - 1 - 2 * (a - (k : ℤ))) * (M - 1 - 2 * (b + k))) - (k : ℤ) * (k - 1) +
          ((N - 1 - 2 * (a - k)) * (M - 1 - 2 * (b + k)) +
            ((r : ℤ) - k) * ((r : ℤ) - k - 1)) =
          (r : ℤ) * (r - 1) + 2 * -((k : ℤ) * ((r : ℤ) - 1)) by ring, zpow_add, Units.val_mul]
      ring
    rw [sum_congr rfl key, ← mul_sum, sum_neg_one_pow_mul_qBinom _ hr, mul_zero]
  · have key : ∀ k ∈ range (r + 1), crossingEntry A true N M a b k *
        crossingEntry A (!true) N M (a - k) (b + k) (r - k) =
        (-1) ^ r * ((A ^ ((N - 1 - 2 * a) * (M - 1 - 2 * b) -
            (N - 1 - 2 * (a - r)) * (M - 1 - 2 * (b + r)) - (r : ℤ) * (r - 1)) : Rˣ) : R) * F *
          ((-1) ^ k * (((A ^ 2) ^ ((k : ℤ) * ((r : ℤ) - 1)) : Rˣ) : R) *
            qBinom (A ^ 2) r k) := by
      intro k hk
      have hk' : k ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hk)
      simp only [crossingEntry, Bool.not_true, Bool.false_eq_true, if_false, if_true, one_pow,
        one_mul, entryExponent, hsq, Nat.cast_sub hk']
      rw [mul_mul_mul_comm, hF k hk', ← mul_assoc _ ((-1 : R) ^ (r - k)),
        mul_comm _ ((-1 : R) ^ (r - k)), mul_assoc ((-1 : R) ^ (r - k)), ← Units.val_mul,
        ← zpow_add,
        show (N - 1 - 2 * a) * (M - 1 - 2 * b) + (k : ℤ) * (k - 1) +
          (-((N - 1 - 2 * (a - k - ((r : ℤ) - k))) * (M - 1 - 2 * (b + k + ((r : ℤ) - k)))) -
            ((r : ℤ) - k) * ((r : ℤ) - k - 1)) =
          ((N - 1 - 2 * a) * (M - 1 - 2 * b) -
            (N - 1 - 2 * (a - r)) * (M - 1 - 2 * (b + r)) - (r : ℤ) * (r - 1)) +
            2 * ((k : ℤ) * ((r : ℤ) - 1)) by ring, zpow_add, Units.val_mul]
      have hs : (-1 : R) ^ (r - k) = (-1) ^ r * (-1) ^ k := by
        rw [← pow_add, show r + k = r - k + 2 * k by omega, pow_add, pow_mul]; simp
      rw [hs]
      ring
    rw [sum_congr rfl key, ← mul_sum, sum_neg_one_pow_mul_qBinom' _ hr, mul_zero]

end Entry

namespace BraidWord

open BraidGroup Equiv
open MelvinMorton (letterMatrix wordMatrix)

variable {K : Type*} [Field K] {C : Type*} {m : ℕ} (n : C → ℕ)

/-- The colours of a state. -/
def stateColour (s : Fin m → Σ j, Fin (n j)) (p : Fin m) : C := (s p).1

/-- The labels of a state. -/
def stateLabel (s : Fin m → Σ j, Fin (n j)) (p : Fin m) : ℤ := ((s p).2 : ℕ)

/-- A state is its colours and labels. -/
lemma state_ext {s t : Fin m → Σ j, Fin (n j)} (hc : stateColour n s = stateColour n t)
    (hl : stateLabel n s = stateLabel n t) : s = t := funext fun p => by
  have h₁ := congrFun hc p
  have h₂ := congrFun hl p
  simp only [stateColour, stateLabel, Nat.cast_inj] at h₁ h₂
  revert h₁ h₂
  generalize s p = x
  generalize t p = y
  obtain ⟨i, u⟩ := x
  obtain ⟨j, v⟩ := y
  rintro (rfl : i = j) h₂
  exact congrArg _ (Fin.ext h₂)

/-- The labels after a letter and then the letter of opposite sign. -/
lemma stepLabels_stepLabels_not (i : Fin (m - 1)) (pos : Bool) (k k' : ℕ) (x : Fin m → ℤ) :
    stepLabels (i, !pos) k' (stepLabels (i, pos) k x) = fun p =>
      if p = upperPos (i, pos) then x p - (k + k')
      else if p = lowerPos (i, pos) then x p + (k + k') else x p := by
  have hu : upperPos (i, !pos) = lowerPos (i, pos) := by cases pos <;> rfl
  have hl : lowerPos (i, !pos) = upperPos (i, pos) := by cases pos <;> rfl
  funext p
  by_cases h₁ : p = upperPos (i, pos)
  · subst h₁
    rw [if_pos rfl]
    conv_lhs => rw [← hl]
    rw [stepLabels_lowerPos, hu, stepLabels_lowerPos]
    ring
  rw [if_neg h₁]
  by_cases h₂ : p = lowerPos (i, pos)
  · subst h₂
    rw [if_pos rfl]
    conv_lhs => rw [← hu]
    rw [stepLabels_upperPos, hl, stepLabels_upperPos]
    ring
  rw [if_neg h₂, stepLabels_of_ne _ _ (by rwa [hu]) (by rwa [hl]), stepLabels_of_ne _ _ h₁ h₂]

variable [Fintype C] [DecidableEq C]

/-- Letters of opposite sign at the same positions have inverse matrices. -/
theorem letterMatrix_mul_inverse {A : Kˣ} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (i : Fin (m - 1))
    (pos : Bool) :
    letterMatrix (colourWeight A n) (i, pos) * letterMatrix (colourWeight A n) (i, !pos) =
      (1 : Matrix (Fin m → Σ j, Fin (n j)) _ K) := by
  refine Matrix.ext fun s u => ?_
  set B := univ.sup n
  have hB : ∀ j, n j ≤ B := fun j => le_sup (mem_univ j)
  set w : BraidWord m := [(i, pos), (i, !pos)]
  have hw : (letterMatrix (colourWeight A n) (i, pos) *
      letterMatrix (colourWeight A n) (i, !pos)) = wordMatrix w (colourWeight A n) := by
    simp [wordMatrix, w]
  have hperm : stateColour n s ∘ toPerm (ofWord w) = stateColour n s := funext fun p => by
    show stateColour n s (toPerm (ofWord w) p) = _
    simp only [w, toPerm_ofWord_cons_apply]
    simp [letterSwap]
  rw [hw, Matrix.one_apply]
  refine (wordMatrix_colourWeight hA hB w s u).trans ?_
  show (if stateColour n u = stateColour n s ∘ toPerm (ofWord w) then _ else _) = _
  rw [hperm]
  by_cases hc : stateColour n u = stateColour n s
  swap
  · rw [if_neg hc, if_neg fun h => hc (by rw [h])]
  rw [if_pos hc]
  set x := stateLabel n s
  set U := upperPos (i, pos) with hU
  set L := lowerPos (i, pos) with hL
  have hne : U ≠ L := upperPos_ne_lowerPos (i, pos)
  have hU' : upperPos (i, !pos) = L := by simp only [hL]; cases pos <;> rfl
  have hL' : lowerPos (i, !pos) = U := by simp only [hU]; cases pos <;> rfl
  have hafter : ∀ k : Fin 2 → ℕ, afterLabels w k x = fun p =>
      if p = U then x p - (k 0 + k 1 : ℕ) else if p = L then x p + (k 0 + k 1 : ℕ) else x p := by
    intro k
    show stepLabels (i, !pos) (k 1) (stepLabels (i, pos) (k 0) x) = _
    rw [stepLabels_stepLabels_not]
    simp only [Nat.cast_add]
    rfl
  have hterm : ∀ k : Fin 2 → ℕ, stateTerm A w k (fun p => (n (stateColour n s p) : ℤ)) x =
      crossingEntry A pos (n (stateColour n s U)) (n (stateColour n s L)) (x U) (x L) (k 0) *
        crossingEntry A (!pos) (n (stateColour n s U)) (n (stateColour n s L)) (x U - k 0)
          (x L + k 0) (k 1) := by
    intro k
    show crossingEntry A pos (n (stateColour n s U)) (n (stateColour n s L)) (x U) (x L) (k 0) *
      (crossingEntry A (!pos)
        (((fun p => (n (stateColour n s p) : ℤ)) ∘ letterSwap (i, pos)) (upperPos (i, !pos)))
        (((fun p => (n (stateColour n s p) : ℤ)) ∘ letterSwap (i, pos)) (lowerPos (i, !pos)))
        (stepLabels (i, pos) (k 0) x (upperPos (i, !pos)))
        (stepLabels (i, pos) (k 0) x (lowerPos (i, !pos))) (k 1) * 1) = _
    rw [hU', hL', mul_one, Function.comp_apply, Function.comp_apply]
    simp only [hU, hL, letterSwap_upperPos, letterSwap_lowerPos, stepLabels_upperPos,
      stepLabels_lowerPos]
  show (∑ k ∈ Fintype.piFinset (fun _ : Fin 2 => range B),
    if afterLabels w k x = stateLabel n u then
      stateTerm A w k (fun p => (n (stateColour n s p) : ℤ)) x else 0) = _
  simp only [hafter, hterm]
  by_cases hr : ∃ r : ℕ, (fun p => if p = U then x p - r else if p = L then x p + r else x p) =
      stateLabel n u
  swap
  · rw [sum_eq_zero fun k _ => if_neg fun h => hr ⟨_, h⟩, if_neg fun h => hr ⟨0, ?_⟩]
    subst h
    funext p
    split_ifs <;> simp [x]
  obtain ⟨r, hr⟩ := hr
  have hiff : ∀ t : ℕ,
      ((fun p => if p = U then x p - t else if p = L then x p + t else x p) = stateLabel n u) ↔
        t = r := by
    intro t
    refine ⟨fun h => ?_, fun h => h ▸ hr⟩
    have h' := congrFun (h.trans hr.symm) U
    simp only [if_true] at h'
    omega
  simp only [hiff]
  have hrB : r < B := by
    have h₁ := congrFun hr U
    simp only [if_true] at h₁
    have h₂ : (0 : ℤ) ≤ stateLabel n u U := Int.natCast_nonneg _
    have h₃ : x U < n (stateColour n s U) := Int.ofNat_lt.2 (s U).2.isLt
    have := hB (stateColour n s U)
    omega
  have hsu : s = u ↔ r = 0 := by
    refine ⟨fun h => (hiff 0).1 ?_ |>.symm, fun h => state_ext n hc.symm ?_⟩
    · subst h
      funext p
      split_ifs <;> simp [x]
    · subst h
      rw [← hr]
      funext p
      split_ifs <;> simp [x]
  rw [← sum_filter]
  simp only [hsu]
  refine Eq.trans ?_ (sum_crossingEntry_mul_crossingEntry_not A
    (fun t ht => qBrace_sq_ne_zero hA ht) pos (n (stateColour n s U)) (n (stateColour n s L)) (x U)
    (x L) r)
  refine sum_nbij' (fun k => k 0) (fun t => ![t, r - t]) (fun k hk => ?_) (fun t ht => ?_)
    (fun k hk => funext fun j => ?_) (fun t _ => rfl) fun k hk => ?_
  · simp only [mem_filter] at hk
    exact mem_range.2 (by omega)
  · simp only [mem_filter, Fintype.mem_piFinset, mem_range] at ht ⊢
    refine ⟨fun j => ?_, by simp; omega⟩
    fin_cases j <;> simp <;> omega
  · simp only [mem_filter] at hk
    fin_cases j <;> simp; omega
  · simp only [mem_filter] at hk
    rw [show k 1 = r - k 0 by omega]

end BraidWord

end Canon

end
