import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Entry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.WordCommute
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GrowthBridge
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidInverse
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidTermSplit
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidValue

/-!
# Cutting the state sum of a coloured closed braid

The state sum of a closed word is the weighted trace of its matrix on coloured states. The matrix
commutes with the lowering operator of the power of the sum of the irreducible modules and keeps
the colours, so the state sum cut at the first position does not depend on the label there. A
conjugate of the word puts any component at the first position, with the same linking form and
the same state sum.

## Main results

* `Canon.BraidWord.cutValue_eq_cutValue`
* `Canon.BraidWord.exists_conjugate_apply_zero`
-/

noncomputable section

open Finset

namespace Canon

open QHolonomicity MelvinMorton BraidGroup Equiv

namespace QHolonomicity.WeightModule

variable {K : Type*} [Field K] {A : Kˣ} {S : Type*} [Fintype S] [DecidableEq S] {ι : S → Type*}
  [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]

/-- A sum of modules with the commutator relation has it. -/
theorem hasCommutatorRelation_sum {M : ∀ s, WeightModule K (ι s)}
    (h : ∀ s, (M s).HasCommutatorRelation A) : (WeightModule.sum M).HasCommutatorRelation A := by
  have hw : ∀ k : ℤ, (WeightModule.sum M).weightPow A k =
      Matrix.blockDiagonal' fun s => (M s).weightPow A k := fun k => by
    simp only [weightPow, WeightModule.sum, Matrix.blockDiagonal'_diagonal]
  rw [HasCommutatorRelation, hw, hw]
  simp only [WeightModule.sum, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_sub,
    ← Matrix.blockDiagonal'_smul]
  exact congrArg _ (funext h)

omit [Fintype S] [∀ s, Fintype (ι s)] in
/-- The lowering operator of a power of a sum keeps the summand of each position. -/
theorem fst_eq_of_lower_power_ne_zero (M : ∀ s, WeightModule K (ι s)) :
    ∀ {n : ℕ} {x y : Fin n → Σ s, ι s},
      ((WeightModule.sum M).power A n).lower x y ≠ 0 → ∀ p, (x p).1 = (y p).1
  | 0, _, _, _, p => p.elim0
  | n + 1, x, y, h, p => by
    obtain ⟨⟨a, r⟩, rfl⟩ := (Fin.consEquiv fun _ => Σ s, ι s).surjective x
    obtain ⟨⟨b, t⟩, rfl⟩ := (Fin.consEquiv fun _ => Σ s, ι s).surjective y
    rw [lower_power_succ, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply] at h
    by_cases h₁ : (WeightModule.sum M).lower a b * (1 : Matrix _ _ K) r t = 0
    · rw [h₁, zero_add] at h
      have hab : a = b := by
        by_contra hne
        exact left_ne_zero_of_mul h (by rw [weightPow, Matrix.diagonal_apply_ne _ hne])
      cases p using Fin.cases with
      | zero => simp [hab]
      | succ q => simpa using fst_eq_of_lower_power_ne_zero M (right_ne_zero_of_mul h) q
    · have hab : a.1 = b.1 := by
        by_contra hne
        exact left_ne_zero_of_mul h₁
          (Matrix.blockDiagonal'_apply_ne (fun s => (M s).lower) a.2 b.2 hne)
      have hrt : r = t := by
        by_contra hne
        exact right_ne_zero_of_mul h₁ (Matrix.one_apply_ne hne)
      cases p using Fin.cases with
      | zero => simpa using hab
      | succ q => simp [hrt]

end QHolonomicity.WeightModule

namespace BraidWord

variable {m : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

section Ring

variable {R : Type*} [CommRing R] (A : Rˣ) (n : C → ℕ)

/-- The pivot of a state at a position. -/
def statePivot (x : Σ j, Fin (n j)) : R := pivot A (n x.1) ((x.2 : ℕ) : ℤ)

omit [DecidableEq C] in
lemma map_closedSum {S : Type*} [CommRing S] (φ : R →+* S) (w : BraidWord m) (c : Fin m → C)
    (x : Fin m → ℤ) :
    φ (closedSum A w c n x) = closedSum (Units.map (φ : R →* S) A) w c n x := by
  simp only [closedSum, map_sum, apply_ite φ, map_stateTerm, map_zero]

omit [DecidableEq C] in
lemma map_cutValue {S : Type*} [CommRing S] (φ : R →+* S) (w : BraidWord m) (c : Fin m → C)
    (p₀ : Fin m) (a : ℤ) :
    φ (cutValue A w c n p₀ a) = cutValue (Units.map (φ : R →* S) A) w c n p₀ a := by
  simp only [cutValue, map_sum, map_mul, map_prod, map_closedSum]
  refine sum_congr rfl fun x _ => congrArg (· * _) (prod_congr rfl fun q _ => ?_)
  simp only [pivot, ← map_pow, ← map_zpow, Units.coe_map, MonoidHom.coe_coe]

omit [Fintype C] [DecidableEq C] in
/-- The colours and labels after a letter have the same total weight. -/
lemma sum_stepLabels (l : Fin (m - 1) × Bool) (k : ℕ) (x : Fin m → ℤ) :
    ∑ p, stepLabels l k x p = ∑ p, x p := by
  have h : ∀ p, stepLabels l k x p = x (letterSwap l p) +
      ((if p = upperPos l then (k : ℤ) else 0) - if p = lowerPos l then (k : ℤ) else 0) := by
    intro p
    rcases eq_or_ne p (upperPos l) with rfl | hu
    · rw [stepLabels_upperPos, letterSwap_upperPos, if_pos rfl,
        if_neg (upperPos_ne_lowerPos l)]
      ring
    rcases eq_or_ne p (lowerPos l) with rfl | hd
    · rw [stepLabels_lowerPos, letterSwap_lowerPos, if_pos rfl,
        if_neg (upperPos_ne_lowerPos l).symm]
      ring
    rw [stepLabels_of_ne k x hu hd, letterSwap_of_ne hu hd, if_neg hu, if_neg hd]
    ring
  simp only [h, sum_add_distrib, sum_sub_distrib, Equiv.sum_comp (letterSwap l) x,
    sum_ite_eq', mem_univ, if_true, sub_self, add_zero]

omit [Fintype C] [DecidableEq C] in
lemma linkForm_concat : ∀ (w : BraidWord m) (l : Fin (m - 1) × Bool) (c : Fin m → C) (X : C → ℤ),
    linkForm (w ++ [l]) c X = linkForm w c X + linkForm [l] (c ∘ toPerm (ofWord w)) X
  | [], l, c, X => by simp [linkForm]
  | a :: w, l, c, X => by
    rw [List.cons_append, linkForm, linkForm, linkForm_concat w, add_assoc, Function.comp_assoc]
    congr 4
    exact funext fun p => (toPerm_ofWord_cons_apply a w p).symm

end Ring

section Field

variable {K : Type*} [Field K] {A : Kˣ} (n : C → ℕ) {w : BraidWord m} {c : Fin m → C}

/-- The weights of the states of given colours in the weighted trace. -/
def colourTrace (A : Kˣ) (c : Fin m → C) :
    Matrix (Fin m → Σ j, Fin (n j)) (Fin m → Σ j, Fin (n j)) K :=
  Matrix.diagonal fun s => if stateColour n s = c then ∏ q, statePivot A n (s q) else 0

/-- The state sum is the weighted trace of the matrix on coloured states. -/
theorem braidValue_eq_trace (hA : ∀ k : ℤ, A ^ k = 1 → k = 0)
    (hc : c ∘ toPerm (ofWord w) = c) :
    braidValue A w c n = (colourTrace n A c * wordMatrix w (colourWeight A n)).trace := by
  rw [braidValue, ← sum_mul_wordMatrix_colourWeight hA w c hc
    (fun x => ∏ q, pivot A (n (c q)) (x q))]
  simp only [Matrix.trace, Matrix.diag, colourTrace, Matrix.diagonal_mul]
  refine sum_congr rfl fun s _ => congrArg (· * _) ?_
  refine ite_congr rfl (fun hs => ?_) fun _ => rfl
  subst hs
  rfl

/-- A letter moves the weights of the colours to those of the swapped colours. -/
lemma colourTrace_mul_letterMatrix (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (l : Fin (m - 1) × Bool) :
    colourTrace n A (c ∘ letterSwap l) * letterMatrix (colourWeight A n) l =
      letterMatrix (colourWeight A n) l * colourTrace n A c := by
  refine Matrix.ext fun s t => ?_
  rw [colourTrace, colourTrace, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : letterMatrix (colourWeight A n) l s t = 0
  · simp [h]
  rw [mul_comm]
  refine congrArg _ ?_
  rw [letterMatrix_colourWeight hA (fun j => le_sup (f := n) (mem_univ j))] at h
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hcol, hlab⟩ : stateColour n t = stateColour n s ∘ letterSwap l ∧
      stateLabel n t = stepLabels l k (stateLabel n s) := (ite_ne_right_iff.1 hk).1
  have hiff : stateColour n s = c ∘ letterSwap l ↔ stateColour n t = c := by
    rw [hcol]
    constructor <;> intro h'
    · rw [h', Function.comp_assoc]
      exact funext fun p => congrArg c (Equiv.swap_apply_self _ _ p)
    · rw [← h', Function.comp_assoc]
      exact funext fun p => congrArg (stateColour n s) (Equiv.swap_apply_self _ _ p).symm
  refine if_congr hiff ?_ rfl
  simp only [statePivot, pivot]
  rw [prod_val_zpow, prod_val_zpow]
  refine congrArg (fun e : ℤ => (((A ^ 2) ^ e : Kˣ) : K)) ?_
  simp only [sum_neg_distrib, sum_sub_distrib, ← mul_sum, neg_inj]
  refine congrArg₂ (· - ·) (congrArg (· - _) ?_) (congrArg _ ?_)
  · have h₁ := Equiv.sum_comp (letterSwap l) fun q => (n (stateColour n s q) : ℤ)
    refine h₁.symm.trans (sum_congr rfl fun q _ => ?_)
    exact congrArg (fun j => (n j : ℤ)) (congrFun hcol q).symm
  · exact ((congrArg (fun f : Fin m → ℤ => ∑ q, f q) hlab).trans (sum_stepLabels l k _)).symm

/-- Conjugating the word by a letter keeps the state sum, in a field. -/
theorem braidValue_conjugate_of_field (hA : ∀ k : ℤ, A ^ k = 1 → k = 0)
    (hc : c ∘ toPerm (ofWord w) = c) (i : Fin (m - 1)) (pos : Bool)
    (hc' : (c ∘ letterSwap (i, pos)) ∘ toPerm (ofWord ((i, pos) :: (w ++ [(i, !pos)]))) =
      c ∘ letterSwap (i, pos)) :
    braidValue A ((i, pos) :: (w ++ [(i, !pos)])) (c ∘ letterSwap (i, pos)) n =
      braidValue A w c n := by
  set L := letterMatrix (colourWeight A n) (i, pos) (n := m)
  set L' := letterMatrix (colourWeight A n) (i, !pos) (n := m)
  have hW : wordMatrix ((i, pos) :: (w ++ [(i, !pos)])) (colourWeight A n) =
      L * wordMatrix w (colourWeight A n) * L' := by
    simp [wordMatrix, mul_assoc, L, L']
  have hLL : L' * L = 1 := by simpa [L, L'] using letterMatrix_mul_inverse n hA i (!pos)
  rw [braidValue_eq_trace n hA hc', braidValue_eq_trace n hA hc, hW, ← mul_assoc, ← mul_assoc,
    colourTrace_mul_letterMatrix n hA, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, hLL,
    one_mul]

/-- The state sum cut at the first position does not depend on the label there, in a field. -/
theorem cutValue_eq_cutValue_of_field {m : ℕ} {w : BraidWord (m + 1)} {c : Fin (m + 1) → C}
    (hA : ∀ k : ℤ, A ^ k = 1 → k = 0) (hc : c ∘ toPerm (ofWord w) = c) (a : ℕ)
    (ha : a < n (c 0)) : cutValue A w c n 0 a = cutValue A w c n 0 0 := by
  set M := WeightModule.sum fun j => WeightModule.irreducible A (n j)
  set P : Matrix (Fin (m + 1) → Σ j, Fin (n j)) (Fin (m + 1) → Σ j, Fin (n j)) K :=
    Matrix.diagonal fun s => if stateColour n s = c then 1 else 0
  set W := (wordMatrix w (colourWeight A n)).transpose
  set X := P * W * P
  have hnat : ∀ k : ℕ, k ≠ 0 → (A : K) ^ k ≠ 1 := fun k hk h => hk (by
    have := hA (k : ℤ) (Units.ext (by simpa using h))
    omega)
  have hP : Commute P (M.power A (m + 1)).lower := by
    refine Matrix.ext fun s t => ?_
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : (M.power A (m + 1)).lower s t = 0
    · simp [h]
    have hcol : stateColour n s = stateColour n t :=
      funext (WeightModule.fst_eq_of_lower_power_ne_zero _ h)
    rw [hcol, mul_comm]
  have hX : Commute X (M.power A (m + 1)).lower :=
    (hP.mul_left (commute_transpose_wordMatrix hnat (WeightModule.hasCommutatorRelation_sum
      fun j => WeightModule.hasCommutatorRelation_irreducible A (n j)) w)).mul_left hP
  have hXapply : ∀ s t, X s t =
      if stateColour n s = c ∧ stateColour n t = c then W s t else 0 := fun s t => by
    simp only [X, P, Matrix.mul_diagonal, Matrix.diagonal_mul]
    split_ifs <;> simp_all
  have hwX : PreservesWeight (M.power A (m + 1)).wt X := fun s t h => by
    rw [hXapply] at h
    exact preservesWeight_transpose_wordMatrix A M w (ite_ne_right_iff.1 h).2
  set ε : K := ∏ q : Fin m, (((-1 : Kˣ) ^ (-((n (c q.succ) : ℤ) - 1)) : Kˣ) : K)
  have hcut : ∀ (x : Fin (n (c 0))),
      M.cutEntry A X ⟨c 0, x⟩ = ε * cutValue A w c n 0 ((x : ℕ) : ℤ) := by
    intro x
    have htr : cutValue A w c n 0 ((x : ℕ) : ℤ) = ∑ s : Fin (m + 1) → Σ j, Fin (n j),
        (if stateColour n s = c then (if stateLabel n s 0 = ((x : ℕ) : ℤ) then
          ∏ q ∈ univ.erase 0, pivot A (n (c q)) (stateLabel n s q) else 0) else 0) *
            wordMatrix w (colourWeight A n) s s := by
      rw [cutValue, sum_filter]
      refine Eq.trans ?_ (sum_mul_wordMatrix_colourWeight hA w c hc
        fun y => if y 0 = ((x : ℕ) : ℤ) then
          ∏ q ∈ univ.erase 0, pivot A (n (c q)) (y q) else 0).symm
      simp only [ite_mul, zero_mul]
    rw [htr, ← (Fin.consEquiv fun _ : Fin (m + 1) => Σ j, Fin (n j)).sum_comp,
      Fintype.sum_prod_type, sum_eq_single (⟨c 0, x⟩ : Σ j, Fin (n j)) (fun y _ hy => ?_)
        (fun h => absurd (mem_univ _) h), WeightModule.cutEntry, mul_sum]
    swap
    · refine sum_eq_zero fun r _ => ?_
      split_ifs with h₁ h₂
      · refine absurd ?_ hy
        have h₀ := congrFun h₁ 0
        simp only [stateColour, stateLabel, Fin.consEquiv_apply, Fin.cons_zero, Nat.cast_inj]
          at h₀ h₂
        obtain ⟨j, u⟩ := y
        obtain rfl : j = c 0 := h₀
        exact congrArg _ (Fin.ext h₂)
      all_goals exact zero_mul _
    refine sum_congr rfl fun r _ => ?_
    set s : Fin (m + 1) → Σ j, Fin (n j) := Fin.cons ⟨c 0, x⟩ r
    have hs0 : stateLabel n s 0 = ((x : ℕ) : ℤ) := rfl
    show _ = ε * ((if stateColour n s = c then (if stateLabel n s 0 = ((x : ℕ) : ℤ) then
      ∏ q ∈ univ.erase 0, pivot A (n (c q)) (stateLabel n s q) else 0) else 0) *
        wordMatrix w (colourWeight A n) s s)
    rw [hXapply]
    by_cases hs : stateColour n s = c
    swap
    · rw [if_neg (fun h => hs h.1), if_neg hs, mul_zero, zero_mul, mul_zero]
    rw [if_pos ⟨hs, hs⟩, if_pos hs, if_pos hs0,
      show W s s = wordMatrix w (colourWeight A n) s s from rfl, ← mul_assoc]
    refine congrArg (· * _) ?_
    have he : univ.erase (0 : Fin (m + 1)) = univ.map (Fin.succEmb m) := by
      ext q
      simp [Fin.exists_succ_eq]
    rw [he, prod_map, WeightModule.wt_power, ← sum_neg_distrib, ← prod_val_zpow, ← prod_mul_distrib]
    refine prod_congr rfl fun q _ => ?_
    have hq : (r q).1 = c q.succ := by simpa [s, stateColour] using congrFun hs q.succ
    have hlab : stateLabel n s q.succ = (((r q).2 : ℕ) : ℤ) := by
      simp only [s, stateLabel]
      rw [Fin.cons_succ]
    rw [Fin.coe_succEmb, hlab, pivot, ← hq, ← Units.val_mul,
      show M.wt (r q) = (n (r q).1 : ℤ) - 1 - 2 * ((r q).2 : ℕ) from rfl]
    refine congrArg Units.val ?_
    rw [← neg_one_mul (A ^ 2), mul_zpow]
    refine congrArg (· * _) ?_
    rw [show -((n (r q).1 : ℤ) - 1 - 2 * ((r q).2 : ℕ)) =
      -((n (r q).1 : ℤ) - 1) + 2 * ((r q).2 : ℕ) by ring, zpow_add, zpow_mul]
    simp
  have hε : ε ≠ 0 := prod_ne_zero_iff.2 fun q _ => Units.ne_zero _
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [← ih (by omega)]
    refine mul_left_cancel₀ hε ?_
    rw [← hcut ⟨a + 1, ha⟩, ← hcut ⟨a, by omega⟩]
    refine WeightModule.cutEntry_eq_of_lower_ne_zero ?_ hwX hX ?_
    · rintro ⟨i, u⟩ ⟨j, v⟩ r h hwt
      rw [hXapply] at h
      obtain ⟨⟨h₁, h₂⟩, -⟩ := ite_ne_right_iff.1 h
      have e₁ := congrFun h₁ 0
      have e₂ := congrFun h₂ 0
      simp only [stateColour, Fin.cons_zero] at e₁ e₂
      subst e₁ e₂
      exact congrArg _ (WeightModule.injective_wt_irreducible A _ hwt)
    · simp [M, WeightModule.sum, Matrix.blockDiagonal'_apply_eq, WeightModule.irreducible]

end Field

section Transfer

variable {R : Type*} [CommRing R] (A : Rˣ) (n : C → ℕ)

/-- An identity between state sums that holds at a variable of `ℚ(X)` holds at every unit. -/
lemma eq_of_bracketUnit {f : ∀ {S : Type} [CommRing S], Sˣ → S} {F : Rˣ → R}
    {f' : ∀ {S : Type} [CommRing S], Sˣ → S} {F' : Rˣ → R}
    (hf : ∀ {S : Type} [CommRing S] (φ : LaurentPolynomial ℤ →+* S) (u : (LaurentPolynomial ℤ)ˣ),
      φ (f u) = f (Units.map (φ : LaurentPolynomial ℤ →* S) u))
    (hf' : ∀ {S : Type} [CommRing S] (φ : LaurentPolynomial ℤ →+* S) (u : (LaurentPolynomial ℤ)ˣ),
      φ (f' u) = f' (Units.map (φ : LaurentPolynomial ℤ →* S) u))
    (hF : ∀ (φ : LaurentPolynomial ℤ →+* R) (u : (LaurentPolynomial ℤ)ˣ),
      φ (f u) = F (Units.map (φ : LaurentPolynomial ℤ →* R) u))
    (hF' : ∀ (φ : LaurentPolynomial ℤ →+* R) (u : (LaurentPolynomial ℤ)ˣ),
      φ (f' u) = F' (Units.map (φ : LaurentPolynomial ℤ →* R) u))
    (h : f bracketUnit = f' bracketUnit) : F A = F' A := by
  set u : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  have hu : f u = f' u := intLaurentToRatFunc_injective (by
    rw [hf, hf', show Units.map (intLaurentToRatFunc : LaurentPolynomial ℤ →* RatFunc ℚ) u =
      bracketUnit from Units.ext ((intLaurentToRatFunc_T 1).trans (by rw [zpow_one]))]
    exact h)
  have he : Units.map (LaurentPolynomial.eval₂ (Int.castRingHom R) A :
      LaurentPolynomial ℤ →* R) u = A := Units.ext (by simp [u])
  rw [← he, ← hF, ← hF', hu]

/-- The state sum cut at the first position does not depend on the label there. -/
theorem cutValue_eq_cutValue {w : BraidWord m} {c : Fin m → C}
    (hc : c ∘ toPerm (ofWord w) = c) {p₀ : Fin m} (hp₀ : (p₀ : ℕ) = 0) {a a' : ℤ}
    (ha : a ∈ Ico (0 : ℤ) (n (c p₀))) (ha' : a' ∈ Ico (0 : ℤ) (n (c p₀))) :
    cutValue A w c n p₀ a = cutValue A w c n p₀ a' := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := p₀.isLt; omega⟩
  obtain rfl : p₀ = 0 := Fin.ext hp₀
  rw [mem_Ico] at ha ha'
  lift a to ℕ using ha.1
  lift a' to ℕ using ha'.1
  refine eq_of_bracketUnit A (f := fun {S} _ u => cutValue u w c n 0 a)
    (F := fun u => cutValue u w c n 0 a) (f' := fun {S} _ u => cutValue u w c n 0 a')
    (F' := fun u => cutValue u w c n 0 a') (fun φ u => map_cutValue u n φ w c 0 a)
    (fun φ u => map_cutValue u n φ w c 0 a') (fun φ u => map_cutValue u n φ w c 0 a)
    (fun φ u => map_cutValue u n φ w c 0 a') ?_
  rw [cutValue_eq_cutValue_of_field n (fun _ => bracketUnit_zpow_eq_one) hc a (by omega),
    cutValue_eq_cutValue_of_field n (fun _ => bracketUnit_zpow_eq_one) hc a' (by omega)]

omit [Fintype C] [DecidableEq C] in
/-- The colours of a conjugated word. -/
lemma comp_toPerm_conjugate {w : BraidWord m} (i : Fin (m - 1)) (pos : Bool) (p : Fin m) :
    toPerm (ofWord ((i, pos) :: (w ++ [(i, !pos)]))) p =
      letterSwap (i, pos) (toPerm (ofWord w) (letterSwap (i, pos) p)) := by
  rw [toPerm_ofWord_cons_apply]
  refine congrArg (letterSwap (i, pos)) ?_
  have happ : ofWord (w ++ [(i, !pos)]) = ofWord w * ofWord [(i, !pos)] := by simp [ofWord]
  rw [happ, map_mul, Perm.mul_apply, toPerm_ofWord_cons_apply]
  simp [letterSwap]

/-- Conjugating the word by a letter keeps the state sum. -/
theorem braidValue_conjugate {w : BraidWord m} {c : Fin m → C}
    (hc : c ∘ toPerm (ofWord w) = c) (i : Fin (m - 1)) (pos : Bool) :
    braidValue A ((i, pos) :: (w ++ [(i, !pos)])) (c ∘ letterSwap (i, pos)) n =
      braidValue A w c n := by
  have hc' : (c ∘ letterSwap (i, pos)) ∘ toPerm (ofWord ((i, pos) :: (w ++ [(i, !pos)]))) =
      c ∘ letterSwap (i, pos) := funext fun p => by
    simp only [Function.comp_apply, comp_toPerm_conjugate]
    rw [show ∀ q, letterSwap (i, pos) (letterSwap (i, pos) q) = q from
      fun q => Equiv.swap_apply_self _ _ q]
    exact congrFun hc _
  exact eq_of_bracketUnit A
    (f := fun {S} _ u => braidValue u ((i, pos) :: (w ++ [(i, !pos)])) (c ∘ letterSwap (i, pos)) n)
    (F := fun u => braidValue u ((i, pos) :: (w ++ [(i, !pos)])) (c ∘ letterSwap (i, pos)) n)
    (f' := fun {S} _ u => braidValue u w c n) (F' := fun u => braidValue u w c n)
    (fun φ u => map_braidValue φ u _ _ n) (fun φ u => map_braidValue φ u _ _ n)
    (fun φ u => map_braidValue φ u _ _ n) (fun φ u => map_braidValue φ u _ _ n)
    (braidValue_conjugate_of_field n (fun _ => bracketUnit_zpow_eq_one) hc i pos hc')

/-- A conjugate word has the component of any position at the first one, the same components, the
same linking form and the same state sum. -/
theorem exists_conjugate_apply_zero {w : BraidWord m} {c : Fin m → C}
    (hc : ∀ p q, c p = c q ↔ (toPerm (ofWord w)).SameCycle p q) (p₀ p : Fin m)
    (hp₀ : (p₀ : ℕ) = 0) :
    ∃ (w' : BraidWord m) (c' : Fin m → C), c' p₀ = c p ∧ Set.range c' = Set.range c ∧
      (∀ p q, c' p = c' q ↔ (toPerm (ofWord w')).SameCycle p q) ∧
      (∀ X, linkForm w' c' X = linkForm w c X) ∧
      ∀ (R' : Type*) [CommRing R'] (A' : R'ˣ) (n : C → ℕ),
        braidValue A' w' c' n = braidValue A' w c n := by
  obtain ⟨k, hk⟩ : ∃ k, (p : ℕ) = k := ⟨_, rfl⟩
  induction k generalizing p w c with
  | zero => exact ⟨w, c, congrArg c (Fin.ext (hp₀.trans hk.symm)), rfl, hc, fun _ => rfl,
      fun _ _ _ _ => rfl⟩
  | succ k ih =>
    have hkm : k < m - 1 := by have := p.isLt; omega
    set i : Fin (m - 1) := ⟨k, hkm⟩
    set σ := letterSwap (i, true) (m := m)
    have hσσ : ∀ q, σ (σ q) = q := fun q => Equiv.swap_apply_self _ _ q
    have hcomp : c ∘ toPerm (ofWord w) = c := funext fun q =>
      ((hc _ _).2 (Perm.SameCycle.symm (Perm.sameCycle_apply_right.2 (.refl _ _))))
    have hperm : toPerm (ofWord ((i, true) :: (w ++ [(i, !true)]))) =
        σ * toPerm (ofWord w) * σ⁻¹ := Equiv.ext fun q => by
      rw [comp_toPerm_conjugate]
      simp [σ, letterSwap]
    have hc₁ : ∀ q q', (c ∘ σ) q = (c ∘ σ) q' ↔
        (toPerm (ofWord ((i, true) :: (w ++ [(i, !true)])))).SameCycle q q' := by
      intro q q'
      rw [hperm, Perm.sameCycle_conj, Function.comp_apply, Function.comp_apply, hc]
      simp [σ, letterSwap]
    have hp : (p : Fin m) = right i := Fin.ext (by simp [i, right, hk])
    obtain ⟨w', c', h₀, hrange, hc', hlink, hval⟩ := ih (p := left i) hc₁ (by simp [i, left])
    refine ⟨w', c', ?_, hrange.trans (σ.surjective.range_comp c), hc', fun X => ?_,
      fun R' _ A' n => ?_⟩
    · rw [h₀, Function.comp_apply, hp]
      simp [σ, letterSwap]
    · have hσ : (c ∘ σ) ∘ σ = c := funext fun q => congrArg c (hσσ q)
      rw [hlink, linkForm, hσ, linkForm_concat, hcomp]
      simp only [linkForm, letterSign, upperPos, lowerPos, σ, letterSwap, Bool.not_true,
        Bool.false_eq_true, if_false, if_true, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring
    · rw [hval, braidValue_conjugate A' n hcomp]

end Transfer

end BraidWord

end Canon

end
