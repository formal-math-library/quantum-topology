import Canon.RingTheory.NilHecke.Schubert.Calculus

noncomputable section

open Equiv

namespace MvPolynomial.Schubert

variable (n : ℕ)

/-- `sᵢ` reverses the order of the values `i, i + 1` and keeps the order of every other pair. -/
theorem coxeterGen_lt_iff (i : Fin n) (x y : Fin (n + 1)) :
    Perm.coxeterGen n i y < Perm.coxeterGen n i x ↔
      (x = i.castSucc ∧ y = i.succ) ∨ (y < x ∧ ¬(y = i.castSucc ∧ x = i.succ)) := by
  rw [Perm.coxeterGen, swap_apply_def, swap_apply_def]
  split_ifs <;>
    simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;>
    omega

/-- `w (w⁻¹ y) = y`. -/
theorem apply_inv_apply (w : Perm (Fin (n + 1))) (y : Fin (n + 1)) : w (w⁻¹ y) = y :=
  Perm.eq_inv_iff_eq.mp rfl

/-- The positions of the values `i` and `i + 1` differ. -/
theorem inv_castSucc_ne_inv_succ (i : Fin n) (w : Perm (Fin (n + 1))) :
    w⁻¹ i.castSucc ≠ w⁻¹ i.succ := fun h =>
  (Fin.castSucc_lt_succ (i := i)).ne (w⁻¹.injective h)

/-- `(sᵢ w)⁻¹ x = w⁻¹ (sᵢ x)`. -/
theorem inv_coxeterGen_mul_apply (i : Fin n) (w : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    (Perm.coxeterGen n i * w)⁻¹ x = w⁻¹ (Perm.coxeterGen n i x) := by
  rw [mul_inv_rev, Perm.mul_apply, Perm.coxeterGen, swap_inv]

/-- `sᵢ (sᵢ w) = w`. -/
theorem coxeterGen_mul_coxeterGen_mul (i : Fin n) (w : Perm (Fin (n + 1))) :
    Perm.coxeterGen n i * (Perm.coxeterGen n i * w) = w := by
  rw [Perm.coxeterGen, swap_mul_self_mul]

/-- No left descent at `i`: `sᵢ * w` has one inversion more than `w`. -/
theorem inversionCount_coxeterGen_mul_of_lt (i : Fin n) (w : Perm (Fin (n + 1)))
    (h : w⁻¹ i.castSucc < w⁻¹ i.succ) :
    inversionCount n (Perm.coxeterGen n i * w) = inversionCount n w + 1 := by
  have ea : ∀ x, w x = i.castSucc ↔ x = w⁻¹ i.castSucc := fun x => Perm.eq_inv_iff_eq.symm
  have eb : ∀ x, w x = i.succ ↔ x = w⁻¹ i.succ := fun x => Perm.eq_inv_iff_eq.symm
  have hmem : (w⁻¹ i.castSucc, w⁻¹ i.succ) ∉ Finset.univ.filter
      fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 ∧ w p.2 < w p.1 := by
    rw [Finset.mem_filter, apply_inv_apply, apply_inv_apply]
    exact fun hc => (lt_asymm hc.2.2) Fin.castSucc_lt_succ
  rw [inversionCount, inversionCount, ← Finset.card_insert_of_notMem hmem]
  congr 1
  ext ⟨p, q⟩
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Prod.mk.injEq, Perm.mul_apply]
  rw [coxeterGen_lt_iff, ea p, eb q, ea q, eb p]
  constructor
  · rintro ⟨hpq, ⟨hp, hq⟩ | ⟨h1, -⟩⟩
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨hpq, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hpq, h1⟩)
    · exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨hpq, Or.inr ⟨h1, ?_⟩⟩
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hpq h

/-- A left descent at `i`: `sᵢ * w` has one inversion fewer than `w`. -/
theorem inversionCount_coxeterGen_mul_of_gt (i : Fin n) (w : Perm (Fin (n + 1)))
    (h : w⁻¹ i.succ < w⁻¹ i.castSucc) :
    inversionCount n (Perm.coxeterGen n i * w) + 1 = inversionCount n w := by
  have hv : (Perm.coxeterGen n i * w)⁻¹ i.castSucc < (Perm.coxeterGen n i * w)⁻¹ i.succ := by
    rw [inv_coxeterGen_mul_apply, inv_coxeterGen_mul_apply, Perm.coxeterGen, swap_apply_left,
      swap_apply_right]
    exact h
  have e := inversionCount_coxeterGen_mul_of_lt n i _ hv
  rw [coxeterGen_mul_coxeterGen_mul] at e
  exact e.symm

/-- `inv(sᵢ w) = inv(w) ± 1`. -/
theorem inversionCount_coxeterGen_mul (i : Fin n) (w : Perm (Fin (n + 1))) :
    inversionCount n (Perm.coxeterGen n i * w) = inversionCount n w + 1 ∨
      inversionCount n (Perm.coxeterGen n i * w) + 1 = inversionCount n w := by
  rcases lt_or_gt_of_ne (inv_castSucc_ne_inv_succ n i w) with h | h
  · exact Or.inl (inversionCount_coxeterGen_mul_of_lt n i w h)
  · exact Or.inr (inversionCount_coxeterGen_mul_of_gt n i w h)

/-- The identity has no inversion. -/
theorem inversionCount_one : inversionCount n (1 : Perm (Fin (n + 1))) = 0 := by
  rw [inversionCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun p _ hp => lt_asymm hp.1 hp.2

/-- A word has at least as many letters as its product has inversions. -/
theorem inversionCount_prod_le (l : List (Fin n)) :
    inversionCount n (l.map (Perm.coxeterGen n)).prod ≤ l.length := by
  induction l with
  | nil => exact (inversionCount_one n).le
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    rcases inversionCount_coxeterGen_mul n i (l.map (Perm.coxeterGen n)).prod with h | h <;>
      omega

/-- `inv(w) ≤ ℓ(w)`. -/
theorem inversionCount_le_coxeterLength (w : Perm (Fin (n + 1))) :
    inversionCount n w ≤ Perm.coxeterLength n w := by
  obtain ⟨l, hl, hp⟩ := exists_word_length n w
  have h := inversionCount_prod_le n l
  rwa [hp, hl] at h

/-- `ℓ(sᵢ w) ≤ ℓ(w) + 1`. -/
theorem coxeterLength_coxeterGen_mul_le (i : Fin n) (w : Perm (Fin (n + 1))) :
    Perm.coxeterLength n (Perm.coxeterGen n i * w) ≤ Perm.coxeterLength n w + 1 := by
  obtain ⟨l, hl, hp⟩ := exists_word_length n w
  have h := coxeterLength_le n (i :: l)
  rwa [List.map_cons, List.prod_cons, hp, List.length_cons, hl] at h

/-- A permutation other than `1` has a left descent. -/
theorem exists_descent (w : Perm (Fin (n + 1))) (hw : w ≠ 1) :
    ∃ i : Fin n, w⁻¹ i.succ < w⁻¹ i.castSucc := by
  by_contra hc
  refine hw (inv_eq_one.mp (Perm.ext fun x => ?_))
  have hm : StrictMono (⇑w⁻¹) := Fin.strictMono_iff_lt_succ.2 fun i =>
    lt_of_le_of_ne (not_lt.mp fun h => hc ⟨i, h⟩) (inv_castSucc_ne_inv_succ n i w)
  have e := Subsingleton.elim (StrictMono.orderIsoOfSurjective (⇑w⁻¹) hm w⁻¹.surjective)
    (OrderIso.refl (Fin (n + 1)))
  have ex := DFunLike.congr_fun e x
  rwa [StrictMono.coe_orderIsoOfSurjective, OrderIso.refl_apply] at ex

/-- `ℓ(w) ≤ inv(w)`, by strong induction on `inv(w)` through a left descent. -/
theorem coxeterLength_le_inversionCount (k : ℕ) :
    ∀ w : Perm (Fin (n + 1)), inversionCount n w = k → Perm.coxeterLength n w ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hw
    by_cases h1 : w = 1
    · rw [h1, coxeterLength_one]
      exact Nat.zero_le k
    obtain ⟨i, hi⟩ := exists_descent n w h1
    have hd := inversionCount_coxeterGen_mul_of_gt n i w hi
    have h2 := ih (inversionCount n (Perm.coxeterGen n i * w)) (by omega) _ rfl
    have h3 := coxeterLength_coxeterGen_mul_le n i (Perm.coxeterGen n i * w)
    rw [coxeterGen_mul_coxeterGen_mul] at h3
    omega

/-- A1 holds for every `n`: the Coxeter length is the inversion number. -/
theorem hLenInv : HLenInv n := fun w =>
  le_antisymm (coxeterLength_le_inversionCount n _ w rfl) (inversionCount_le_coxeterLength n w)

/-- A2 holds for every `n`. -/
theorem hGenMul : HGenMul n := by
  intro i w
  rw [hLenInv n, hLenInv n]
  exact inversionCount_coxeterGen_mul n i w

/-- A length drop under `sᵢ * ·` is a left descent at `i`. -/
theorem descent_of_coxeterLength (i : Fin n) (w : Perm (Fin (n + 1)))
    (h : Perm.coxeterLength n (Perm.coxeterGen n i * w) + 1 = Perm.coxeterLength n w) :
    w⁻¹ i.succ < w⁻¹ i.castSucc := by
  rw [hLenInv n, hLenInv n] at h
  refine lt_of_le_of_ne (not_lt.mp fun hc => ?_) (inv_castSucc_ne_inv_succ n i w).symm
  have e := inversionCount_coxeterGen_mul_of_lt n i w hc
  omega

/-- A5 holds for every `n`: far descents `i + 1 < j` of `w`, `ℓ(sᵢ sⱼ w) = ℓ(w) - 2`. -/
theorem hDesc2 : HDesc2 n := by
  intro i j w hij h1 h2
  have di := descent_of_coxeterLength n i w h1
  have hj := h2
  rw [hLenInv n, hLenInv n] at hj
  have hv : (Perm.coxeterGen n j * w)⁻¹ i.succ < (Perm.coxeterGen n j * w)⁻¹ i.castSucc := by
    rw [inv_coxeterGen_mul_apply, inv_coxeterGen_mul_apply]
    have ea : Perm.coxeterGen n j i.castSucc = i.castSucc := by
      rw [Perm.coxeterGen, swap_apply_def]
      split_ifs <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    have eb : Perm.coxeterGen n j i.succ = i.succ := by
      rw [Perm.coxeterGen, swap_apply_def]
      split_ifs <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    rw [ea, eb]
    exact di
  have e := inversionCount_coxeterGen_mul_of_gt n i _ hv
  rw [hLenInv n, hLenInv n]
  omega

/-- The values of `sᵢ sⱼ` at `i`, `i + 1` when `j = i + 1`. -/
theorem coxeterGen_coxeterGen_adjacent (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    Perm.coxeterGen n i (Perm.coxeterGen n j i.castSucc) = i.succ ∧
      Perm.coxeterGen n i (Perm.coxeterGen n j i.succ) = j.succ := by
  rw [Perm.coxeterGen, Perm.coxeterGen, Fin.ext_iff, Fin.ext_iff]
  constructor <;> rw [swap_apply_def, swap_apply_def] <;> split_ifs <;>
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, not_true_eq_false] at * <;> omega

/-- A6 holds for every `n`: adjacent descents `j = i + 1` of `w`, `ℓ(sᵢ sⱼ sᵢ w) = ℓ(w) - 3`. -/
theorem hDesc3 : HDesc3 n := by
  intro i j w hij h1 h2
  have di := descent_of_coxeterLength n i w h1
  have dj := descent_of_coxeterLength n j w h2
  have eB : j.castSucc = i.succ := Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ, hij])
  rw [eB] at dj
  have e1 := inversionCount_coxeterGen_mul_of_gt n i w di
  have v1 : (Perm.coxeterGen n i * w)⁻¹ j.succ < (Perm.coxeterGen n i * w)⁻¹ j.castSucc := by
    rw [inv_coxeterGen_mul_apply, inv_coxeterGen_mul_apply, eB]
    have ec : Perm.coxeterGen n i j.succ = j.succ := by
      rw [Perm.coxeterGen, swap_apply_def]
      split_ifs <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    rw [ec, Perm.coxeterGen, swap_apply_right]
    exact dj.trans di
  have e2 := inversionCount_coxeterGen_mul_of_gt n j _ v1
  have v2 : (Perm.coxeterGen n j * (Perm.coxeterGen n i * w))⁻¹ i.succ <
      (Perm.coxeterGen n j * (Perm.coxeterGen n i * w))⁻¹ i.castSucc := by
    rw [inv_coxeterGen_mul_apply, inv_coxeterGen_mul_apply, inv_coxeterGen_mul_apply,
      inv_coxeterGen_mul_apply]
    obtain ⟨ea, eb⟩ := coxeterGen_coxeterGen_adjacent n i j hij
    rw [ea, eb]
    exact dj
  have e3 := inversionCount_coxeterGen_mul_of_gt n i _ v2
  rw [hLenInv n, hLenInv n]
  omega

/-- The number `N = n(n+1)/2` of pairs of positions `p < q`. -/
def pairCount : ℕ :=
  (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2).card

/-- `rev * w` reverses the values of `w`: its inversions are the non-inversions of `w`. -/
theorem inversionCount_revPerm_mul (w : Perm (Fin (n + 1))) :
    inversionCount n (Fin.revPerm * w) + inversionCount n w = pairCount n := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2)
    (fun p : Fin (n + 1) × Fin (n + 1) => w p.2 < w p.1)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  rw [pairCount, ← h, inversionCount, inversionCount, add_comm]
  congr 2
  ext p
  rw [Finset.mem_filter, Finset.mem_filter, Perm.mul_apply, Perm.mul_apply, Fin.revPerm_apply,
    Fin.revPerm_apply, Fin.rev_lt_rev, not_lt]
  exact and_congr_right fun _ => and_congr_right fun hpq =>
    ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (w.injective.ne hpq.ne)⟩

/-- `ℓ(w⁻¹) ≤ ℓ(w)`: a reduced word read backwards. -/
theorem coxeterLength_inv_le (w : Perm (Fin (n + 1))) :
    Perm.coxeterLength n w⁻¹ ≤ Perm.coxeterLength n w := by
  have hrev : ∀ l : List (Fin n),
      (l.reverse.map (Perm.coxeterGen n)).prod = (l.map (Perm.coxeterGen n)).prod⁻¹ := by
    intro l
    induction l with
    | nil => rw [List.reverse_nil, List.map_nil, List.prod_nil, inv_one]
    | cons a l ih =>
      rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_singleton,
        List.prod_singleton, List.map_cons, List.prod_cons, mul_inv_rev, Perm.coxeterGen,
        swap_inv]
  obtain ⟨l, hl, hp⟩ := exists_word_length n w
  have h := coxeterLength_le n l.reverse
  rwa [hrev, hp, List.length_reverse, hl] at h

/-- `ℓ(w⁻¹) = ℓ(w)`. -/
theorem coxeterLength_inv (w : Perm (Fin (n + 1))) :
    Perm.coxeterLength n w⁻¹ = Perm.coxeterLength n w := by
  have h := coxeterLength_inv_le n w⁻¹
  rw [inv_inv] at h
  exact le_antisymm (coxeterLength_inv_le n w) h

/-- `ℓ(rev) = N`. -/
theorem coxeterLength_revPerm : Perm.coxeterLength n Fin.revPerm = pairCount n := by
  have h := inversionCount_revPerm_mul n 1
  rw [mul_one, inversionCount_one, add_zero] at h
  rw [hLenInv n, h]

/-- `revPerm⁻¹ = revPerm`. -/
theorem revPerm_inv : (Fin.revPerm : Perm (Fin (n + 1)))⁻¹ = Fin.revPerm := by
  rw [Perm.inv_def, Fin.revPerm_symm]

/-- `revPerm` is the only permutation with `N` inversions. -/
theorem eq_revPerm_of_inversionCount (w : Perm (Fin (n + 1)))
    (h : inversionCount n w = pairCount n) : w = Fin.revPerm := by
  have h0 := inversionCount_revPerm_mul n w
  have h1 : Fin.revPerm * w = 1 := hLenZero n _ (by rw [hLenInv n]; omega)
  rw [eq_inv_of_mul_eq_one_right h1, revPerm_inv]

/-- A3 holds for every `n`: `w₀ = revPerm` and `ℓ(w⁻¹ w₀) + ℓ(w) = ℓ(w₀)`. -/
theorem hLongest : HLongest n := by
  have h0 : Perm.longestElement n = Fin.revPerm := by
    refine eq_revPerm_of_inversionCount n _ (le_antisymm ?_ ?_)
    · have := inversionCount_revPerm_mul n (Perm.longestElement n)
      omega
    · rw [← hLenInv n, ← coxeterLength_revPerm]
      exact coxeterLength_le_longestElement n _
  refine ⟨h0, fun w => ?_⟩
  rw [h0, ← coxeterLength_inv n (w⁻¹ * Fin.revPerm), mul_inv_rev, inv_inv, revPerm_inv,
    coxeterLength_revPerm, hLenInv n, hLenInv n]
  exact inversionCount_revPerm_mul n w

end MvPolynomial.Schubert
