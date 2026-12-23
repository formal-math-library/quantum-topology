import Canon.Topology.Knot.Braid.BandCrossing
import Canon.Topology.Knot.Braid.Permutation
import Mathlib.Algebra.Group.Int.TypeTags

namespace BraidGroup.CrossingBraidSanity

namespace Plumbing

/-- The band swap of `Fin (m + n)`: a position `i < m` goes to `i + n`, a position `m + k` goes
to `k`. It is Mathlib's `finAddFlip` with its target recast. -/
def bandSwap (m n : ℕ) : Equiv.Perm (Fin (m + n)) :=
  finAddFlip.trans (finCongr (Nat.add_comm n m))

/-- The value of the band swap on a position. -/
theorem bandSwap_val (m n : ℕ) (i : Fin (m + n)) :
    (bandSwap m n i).val = if i.val < m then i.val + n else i.val - m := by
  obtain ⟨i, hi⟩ := i
  simp only [bandSwap, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]
    simp only
    omega
  · rw [finAddFlip_apply_mk_right (by omega) hi]

/-- The value of the inverse band swap on a position. -/
theorem bandSwap_inv_val (m n : ℕ) (i : Fin (m + n)) :
    ((bandSwap m n)⁻¹ i).val = if i.val < n then i.val + m else i.val - n := by
  set y := (bandSwap m n)⁻¹ i with hy
  have h : bandSwap m n y = i := by rw [hy]; exact (bandSwap m n).apply_symm_apply i
  have hv := bandSwap_val m n y
  rw [h] at hv
  have := y.isLt
  split_ifs at hv ⊢ <;> omega

/-- The Coxeter braid relation of type `A_{n-1}` for `i, j`, read in `B_n`. -/
theorem sigma_braidWord {n : ℕ} (i j : Fin (n - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map (sigma (n := n))).prod =
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map (sigma (n := n))).prod := by
  have := PresentedGroup.one_of_mem (rels := (CoxeterMatrix.A (n - 1)).braidRelationsSet)
    ⟨(i, j), rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    map_list_prod, List.map_map] at this
  exact mul_inv_eq_one.1 this

/-- The braid relation `σ_1 σ_2 σ_1 = σ_2 σ_1 σ_2` in `B_3`. -/
theorem sigma_braid_three :
    (sigma 0 * sigma 1 * sigma 0 : BraidGroup 3) = sigma 1 * sigma 0 * sigma 1 := by
  have hm : ∀ a b : Fin (3 - 1), a.val + 1 = b.val ∨ b.val + 1 = a.val →
      CoxeterMatrix.A (3 - 1) a b = 3 := by
    intro a b hab
    show (if a = b then 1 else _) = 3
    rw [if_neg (by rintro rfl; omega), if_pos (by omega)]
  have := sigma_braidWord (n := 3) 0 1
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hm 0 1 (.inl rfl),
    hm 1 0 (.inr rfl)] at this
  simpa only [mul_assoc, CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    using this.symm

/-- The exponent sum `σ_i ↦ 1` respects every relator of `B_n`. -/
theorem exponentSum_respects (n : ℕ) : ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet,
    FreeGroup.lift (fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    map_list_prod, List.map_map, Function.comp_def, FreeGroup.lift_apply_of, List.map_const',
    List.prod_replicate, CoxeterSystem.length_alternatingWord, (CoxeterMatrix.A _).symmetric i j,
    mul_inv_cancel]

/-- The exponent sum `B_n → ℤ`, sending every `σ_i` to `1`. -/
def exponentSum (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (exponentSum_respects n)

/-- The exponent sum of a generator is `1`. -/
theorem exponentSum_sigma {n : ℕ} (i : Fin (n - 1)) :
    exponentSum n (sigma i) = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of (exponentSum_respects n)

/-- `toPerm n` sends `σ_i` to the transposition of the positions `i, i + 1`. -/
theorem toPerm_sigma {n : ℕ} (i : Fin (n - 1)) :
    toPerm n (sigma i) = Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ :=
  PresentedGroup.toGroup.of _

/-- The value at `(2, 1)`, read off the definition's list product. -/
theorem crossingBraid_two_one : crossingBraid 2 1 = (sigma 0 * sigma 1 : BraidGroup 3) := by
  simp [crossingBraid, List.finRange_succ]

/-- The value at `(1, 2)`, read off the definition's list product. -/
theorem crossingBraid_one_two : crossingBraid 1 2 = (sigma 1 * sigma 0 : BraidGroup 3) := by
  simp [crossingBraid, List.finRange_succ]

/-- The value at `(3, 2)`, read off the definition's list product. -/
theorem crossingBraid_three_two : crossingBraid 3 2 =
    (sigma 1 * sigma 0 * sigma 2 * sigma 1 * sigma 3 * sigma 2 : BraidGroup 5) := by
  simp [crossingBraid, List.finRange_succ, mul_assoc]

/-- The number of positions left of `x` that the inverse band swap sends to the right of the
image of `x`: none for `x < n`, all `n` positions of the `n`-band otherwise. -/
theorem card_inversions_bandSwap_inv (m n : ℕ) (x : Fin (m + n)) :
    (Finset.univ.filter fun i : Fin (m + n) =>
        i < x ∧ (bandSwap m n)⁻¹ x < (bandSwap m n)⁻¹ i).card =
      if x.val < n then 0 else n := by
  have hx := x.isLt
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨hi, hlt⟩
    rw [Fin.lt_def, bandSwap_inv_val, bandSwap_inv_val, if_pos h] at hlt
    rw [Fin.lt_def] at hi
    rw [if_pos (by omega)] at hlt
    omega
  · have : (Finset.univ.filter fun i : Fin (m + n) =>
        i < x ∧ (bandSwap m n)⁻¹ x < (bandSwap m n)⁻¹ i) =
        Finset.univ.filter fun i : Fin (m + n) => i.val < n := by
      apply Finset.filter_congr
      intro i _
      have := i.isLt
      rw [Fin.lt_def, Fin.lt_def, bandSwap_inv_val, bandSwap_inv_val, if_neg h]
      split_ifs <;> omega
    rw [this, Fin.card_filter_val_lt]
    omega

/-- The library's word of the inverse band swap: for `j = 0, …, m - 1` in turn, the letters
`n + j - 1, …, j`. -/
theorem permWord_bandSwap_inv (m n : ℕ) : permWord (bandSwap m n)⁻¹ =
    (List.range m).flatMap fun j => (List.range n).map fun r => n + j - 1 - r := by
  let G : ℕ → List ℕ := fun k => if k < n then [] else (List.range n).map fun r => k - 1 - r
  have hG : permWord (bandSwap m n)⁻¹ = (List.range (m + n)).flatMap G := by
    rw [permWord, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    congr 1
    funext x
    simp only [G, card_inversions_bandSwap_inv]
    split_ifs <;> simp
  rw [hG, Nat.add_comm, List.range_add, List.flatMap_append, List.flatMap_map]
  have h0 : (List.range n).flatMap G = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro k hk
    simp only [G, if_pos (List.mem_range.1 hk)]
  rw [h0, List.nil_append]
  congr 1
  funext j
  simp only [G, if_neg (show ¬ n + j < n by omega)]

/-- The inner run of `X_{m,n}` at `j` is the run of letters `n + j - 1, …, j`. -/
theorem run_eq (m n : ℕ) (j : Fin m) :
    ((List.finRange n).reverse.map fun k : Fin n =>
      sigma (n := m + n) (⟨j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩ :
        Fin (m + n - 1))) =
      ((List.range n).map fun r => n + j.val - 1 - r).map (sigmaOfNat (n := m + n)) := by
  apply List.ext_getElem (by simp)
  intro r h₁ h₂
  have hj := j.isLt
  simp only [List.length_map, List.length_reverse, List.length_finRange] at h₁
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange, List.getElem_range,
    List.length_finRange, sigmaOfNat]
  rw [dif_pos (by omega)]
  congr 1
  ext
  simp only [Fin.val_cast]
  omega

/-- The transposition of the natural numbers `a, a + 1`, on positions read as natural
numbers. -/
def natSwap (a t : ℕ) : ℕ := if t = a then a + 1 else if t = a + 1 then a else t

/-- Under `toPerm N`, the product of a word whose letters are all below `N - 1` acts on a
position as the word's transpositions, the last letter first. -/
theorem toPerm_prod_val {N : ℕ} (L : List ℕ) (hL : ∀ a ∈ L, a < N - 1) (x : Fin N) :
    (toPerm N (L.map (sigmaOfNat (n := N))).prod x).val = L.foldr natSwap x.val := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hL a (by simp)
    rw [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, sigmaOfNat, dif_pos ha,
      toPerm_sigma, List.foldr_cons, ← ih (fun b hb => hL b (by simp [hb]))]
    simp only [Equiv.swap_apply_def, natSwap, Fin.ext_iff]
    split_ifs <;> simp_all

/-- A run of letters `n + j - 1, …, j` moves `j` to `j + n` and each of `j + 1, …, j + n` one
place to the left. -/
theorem foldr_run (n j t : ℕ) :
    ((List.range n).map fun r => n + j - 1 - r).foldr natSwap t =
      if t = j then j + n else if j < t ∧ t ≤ j + n then t - 1 else t := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.foldr_nil, add_zero]
    split_ifs <;> omega
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons]
    have : ((List.range n).map ((fun r => n + 1 + j - 1 - r) ∘ Nat.succ)) =
        (List.range n).map fun r => n + j - 1 - r := by
      apply List.map_congr_left
      intro r _
      simp only [Function.comp_apply]
      omega
    rw [this, ih]
    simp only [natSwap]
    split_ifs <;> omega

/-- The word of the inverse band swap acts on positions as the band swap. -/
theorem foldr_bandWord (m n t : ℕ) :
    ((List.range m).flatMap fun j => (List.range n).map fun r => n + j - 1 - r).foldr natSwap t =
      if t < m then t + n else if t < m + n then t - m else t := by
  induction m generalizing t with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.foldr_nil, zero_add]
    split_ifs <;> omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.foldr_append, List.flatMap_singleton,
      foldr_run, ih]
    split_ifs <;> omega

end Plumbing

open Plumbing

/-- `X_{m,n}` is the library's positive permutation braid of the inverse band swap, for all
`m, n`. -/
theorem crossingBraid_eq_permBraid (m n : ℕ) :
    crossingBraid m n = permBraid (bandSwap m n)⁻¹ := by
  rw [permBraid, permWord_bandSwap_inv, List.map_flatMap, List.flatMap_def, List.prod_flatten,
    crossingBraid, ← List.map_coe_finRange_eq_range (n := m), List.map_map]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  rw [run_eq]
  rfl

/-- T7 at the values `(2, 1)`, `(1, 2)` and `(3, 2)`, through the word `permWord` computed
afresh. -/
theorem permWord_small :
    permWord (bandSwap 2 1)⁻¹ = [0, 1] ∧ permWord (bandSwap 1 2)⁻¹ = [1, 0] ∧
      permWord (bandSwap 3 2)⁻¹ = [1, 0, 2, 1, 3, 2] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The library's `toPerm` of `X_{m,n}` is the band swap itself, not its inverse, for all
`m, n`. -/
theorem toPerm_crossingBraid (m n : ℕ) : toPerm (m + n) (crossingBraid m n) = bandSwap m n := by
  ext x
  have hx := x.isLt
  rw [crossingBraid_eq_permBraid, permBraid, permWord_bandSwap_inv, toPerm_prod_val, bandSwap_val,
    foldr_bandWord]
  · split_ifs <;> omega
  · intro a ha
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha
    omega

/-- At `(2, 1)`: the permutation is the band swap and not its inverse, which differ. -/
theorem toPerm_crossingBraid_two_one :
    toPerm 3 (crossingBraid 2 1) = bandSwap 2 1 ∧ bandSwap 2 1 ≠ (bandSwap 2 1)⁻¹ :=
  ⟨toPerm_crossingBraid 2 1, by decide⟩

/-- The exponent sum of `X_{m,n}` is `m n`, for all `m, n`. -/
theorem exponentSum_crossingBraid (m n : ℕ) :
    Multiplicative.toAdd (exponentSum (m + n) (crossingBraid m n)) = (m * n : ℕ) := by
  rw [crossingBraid, map_list_prod, List.map_map]
  simp only [Function.comp_def, map_list_prod, List.map_map, exponentSum_sigma, List.map_const',
    List.length_reverse, List.length_finRange, List.prod_replicate, toAdd_pow, toAdd_ofAdd]
  push_cast
  ring

/-- The word `permWord` of the inverse band swap has `m n` letters, for all `m, n`. -/
theorem length_permWord_bandSwap_inv (m n : ℕ) :
    (permWord (bandSwap m n)⁻¹).length = m * n := by
  rw [permWord_bandSwap_inv, List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
    smul_eq_mul]

/-- The number of inversions of the band swap is `m n` at `(2, 1)`, `(1, 2)` and `(3, 2)`. -/
theorem length_bandSwap_small :
    (bandSwap 2 1).length = 2 ∧ (bandSwap 1 2).length = 2 ∧ (bandSwap 3 2).length = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- An empty band gives `1`: `X_{0,n} = 1` and `X_{m,0} = 1`. -/
theorem crossingBraid_empty (m n : ℕ) : crossingBraid 0 n = 1 ∧ crossingBraid m 0 = 1 := by
  refine ⟨?_, ?_⟩ <;> simp [crossingBraid]

/-- `X_{1,1} = σ_1`. -/
theorem crossingBraid_one_one : crossingBraid 1 1 = (sigma 0 : BraidGroup 2) := by
  simp [crossingBraid, List.finRange_succ]

/-- `X_{2,1} = σ_1 σ_2` and `X_{1,2} = σ_2 σ_1` (print's indexing). -/
theorem crossingBraid_small :
    crossingBraid 2 1 = (sigma 0 * sigma 1 : BraidGroup 3) ∧
      crossingBraid 1 2 = (sigma 1 * sigma 0 : BraidGroup 3) :=
  ⟨crossingBraid_two_one, crossingBraid_one_two⟩

/-- `X_{2,1} ≠ σ_2 σ_1`: the two have different permutations. -/
theorem crossingBraid_two_one_ne : crossingBraid 2 1 ≠ (sigma 1 * sigma 0 : BraidGroup 3) := by
  intro h
  have := congrArg (toPerm 3) h
  rw [crossingBraid_two_one, map_mul, map_mul, toPerm_sigma, toPerm_sigma] at this
  exact absurd this (by decide)

/-- `X_{3,2} = σ_2 σ_1 σ_3 σ_2 σ_4 σ_3` in `B_5` (print's indexing), with permutation the
band swap. -/
theorem crossingBraid_three_two_perm : crossingBraid 3 2 =
      (sigma 1 * sigma 0 * sigma 2 * sigma 1 * sigma 3 * sigma 2 : BraidGroup 5) ∧
    toPerm 5 (sigma 1 * sigma 0 * sigma 2 * sigma 1 * sigma 3 * sigma 2) = bandSwap 3 2 := by
  refine ⟨crossingBraid_three_two, ?_⟩
  simp only [map_mul, toPerm_sigma]
  decide

/-- The sliding law at `(2, 1)`: `σ_2 X_{2,1} = X_{2,1} σ_1`. -/
theorem crossingBraid_slide_two_one :
    sigma (n := 3) 1 * crossingBraid 2 1 = crossingBraid 2 1 * sigma (n := 3) 0 := by
  rw [crossingBraid_two_one, ← mul_assoc, ← sigma_braid_three]

/-- The sliding law at `(1, 2)`: `σ_1 X_{1,2} = X_{1,2} σ_2`. -/
theorem crossingBraid_slide_one_two :
    sigma (n := 3) 0 * crossingBraid 1 2 = crossingBraid 1 2 * sigma (n := 3) 1 := by
  rw [crossingBraid_one_two, ← mul_assoc, sigma_braid_three]

end BraidGroup.CrossingBraidSanity
