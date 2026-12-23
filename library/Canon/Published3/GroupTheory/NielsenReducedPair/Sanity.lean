/-
Tests for Nielsen reduced sets and pairs.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.TripleProduct
import Canon.Lemmas.Links3.GroupTheory.NielsenOrder
import Canon.Published3.GroupTheory.NielsenReducedPair
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Tests for Nielsen reduced sets and pairs

In a Nielsen reduced set a product of `n` elements, none of them followed by its inverse, has at
least `n` letters.  So the elements are a basis of the subgroup that they generate, and every finitely
generated subgroup has such a basis.
-/

namespace Published3.NielsenReducedPairSanity

open FreeGroup
open scoped Pointwise

variable {α : Type*} [DecidableEq α] {U : Set (FreeGroup α)}

/-! ### Small examples -/

/-- A pair is reduced if the conditions hold for the two elements and their inverses. -/
theorem isNielsenReducedPair_iff (u v : FreeGroup α) : IsNielsenReducedPair u v ↔
    (∀ x ∈ [u, u⁻¹, v, v⁻¹], x ≠ 1) ∧
    (∀ x ∈ [u, u⁻¹, v, v⁻¹], ∀ y ∈ [u, u⁻¹, v, v⁻¹], x * y ≠ 1 →
      x.norm ≤ (x * y).norm ∧ y.norm ≤ (x * y).norm) ∧
    ∀ x ∈ [u, u⁻¹, v, v⁻¹], ∀ y ∈ [u, u⁻¹, v, v⁻¹], ∀ z ∈ [u, u⁻¹, v, v⁻¹], x * y ≠ 1 →
      y * z ≠ 1 → x.norm + z.norm < (x * y * z).norm + y.norm := by
  have h (x : FreeGroup α) : x ∈ [u, u⁻¹, v, v⁻¹] ↔ x ∈ ({u, v} ∪ {u, v}⁻¹ : Set (FreeGroup α)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_inv, inv_eq_iff_eq_inv]
    tauto
  simp only [h]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Two generators form a reduced pair. -/
theorem isNielsenReducedPair_of : IsNielsenReducedPair (.of (0 : Fin 2)) (.of 1) := by
  rw [isNielsenReducedPair_iff]
  decide

/-- Half of each factor may cancel: `a b` and `a c` form a reduced pair. -/
theorem isNielsenReducedPair_half :
    IsNielsenReducedPair (.of (0 : Fin 3) * .of 1) (.of 0 * .of 2) := by
  rw [isNielsenReducedPair_iff]
  decide

/-- The pair `u = a b b`, `v = c b b` is not reduced: no letter cancels in the products of `u` and `v`,
but `u v⁻¹ = a c⁻¹` is shorter than both. -/
theorem not_isNielsenReducedPair_inv :
    ¬ IsNielsenReducedPair (.of (0 : Fin 3) * .of 1 * .of 1) (.of 2 * .of 1 * .of 1) := by
  rw [isNielsenReducedPair_iff]
  decide

/-- A reduced set does not contain `1`. -/
theorem not_isNielsenReducedPair_one : ¬ IsNielsenReducedPair (1 : FreeGroup (Fin 2)) 1 := by
  rw [isNielsenReducedPair_iff]
  decide

/-- The pair `u = a b⁻¹`, `v = b c a⁻¹` is not reduced.  No product of two of the elements and their
inverses is shorter than a factor, but in `v u v = b c c a⁻¹` nothing of `u` is left. -/
theorem not_isNielsenReducedPair_triple :
    ¬ IsNielsenReducedPair (.of (0 : Fin 3) * (.of 1)⁻¹) (.of 1 * .of 2 * (.of 0)⁻¹) := by
  rw [isNielsenReducedPair_iff]
  decide

/-! ### The cancellation in products -/

/-- At most half of an element is cancelled by a neighbour. -/
theorem two_mul_overlap_le (hU : IsNielsenReduced U) {x y : FreeGroup α} (hx : x ∈ U ∪ U⁻¹)
    (hy : y ∈ U ∪ U⁻¹) (h : x * y ≠ 1) :
    2 * overlap x y ≤ x.norm ∧ 2 * overlap x y ≤ y.norm := by
  have h1 := hU.norm_le_norm_mul x hx y hy h
  have h2 := (toWord_mul_eq x y).2.2.1
  omega

/-- Two neighbours leave a letter of an element. -/
theorem overlap_add_lt (hU : IsNielsenReduced U) {x y z : FreeGroup α} (hx : x ∈ U ∪ U⁻¹)
    (hy : y ∈ U ∪ U⁻¹) (hz : z ∈ U ∪ U⁻¹) (hxy : x * y ≠ 1) (hyz : y * z ≠ 1) :
    overlap x y + overlap y z < y.norm :=
  (overlap_add_lt_iff (two_mul_overlap_le hU hx hy hxy).2 (two_mul_overlap_le hU hy hz hyz).1).2
    (hU.norm_add_norm_lt x hx y hy z hz hxy hyz)

/-- A product begins with the letters of the first factor that the second one leaves, and has a further
letter for each other factor. -/
theorem exists_prefix (hU : IsNielsenReduced U) : ∀ (L : List (FreeGroup α)) (x : FreeGroup α),
    (∀ y ∈ x :: L, y ∈ U ∪ U⁻¹) → (x :: L).IsChain (fun y z => y * z ≠ 1) →
    ∃ R, (x :: L).prod.toWord = x.toWord.take (x.norm - (L.head?.map (overlap x)).getD 0) ++ R ∧
      L.length ≤ R.length
  | [], x, _, _ => ⟨[], by simp [norm], le_rfl⟩
  | y :: L, x, hx, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨R, hR, hLR⟩ := exists_prefix hU L y (fun z hz => hx z (by simp [hz])) h.2
    have hy := hx y (by simp)
    have hk := two_mul_overlap_le hU (hx x (by simp)) hy h.1
    have hkl : overlap x y + (L.head?.map (overlap y)).getD 0 < y.norm := by
      cases L with
      | nil =>
        have := norm_eq_zero.not.2 (hU.ne_one y hy)
        simp only [List.head?_nil, Option.map_none, Option.getD_none]
        omega
      | cons z L =>
        exact overlap_add_lt hU (hx x (by simp)) hy (hx z (by simp)) h.1
          (List.isChain_cons_cons.1 h.2).1
    set l := (L.head?.map (overlap y)).getD 0
    obtain ⟨-, -, -, hxy, hprod⟩ := toWord_mul_eq x y
    simp only [List.head?_cons, Option.map_some, Option.getD_some]
    set k := overlap x y
    set m := (y.toWord.take (y.norm - l)).drop k with hm
    have hml : m.length = y.norm - l - k := by
      rw [hm, List.length_drop, List.length_take, ← norm]
      omega
    have h1 : y.toWord.take (y.norm - l) = y.toWord.take k ++ m := by
      conv_lhs => rw [← List.take_append_drop k (y.toWord.take (y.norm - l))]
      rw [List.take_take, min_eq_left (by omega)]
    have h2 : y.toWord.drop k = m ++ y.toWord.drop (y.norm - l) := by
      refine List.append_cancel_left (as := y.toWord.take k) ?_
      rw [List.take_append_drop, ← List.append_assoc, ← h1, List.take_append_drop]
    have hr1 := isReduced_toWord (x := x * y)
    have hr2 := isReduced_toWord (x := (y :: L).prod)
    rw [hprod, h2, ← List.append_assoc] at hr1
    rw [hR, h1, List.append_assoc] at hr2
    have hr := (hr1.infix (List.prefix_append _ _).isInfix).append_overlap
      (hr2.infix (List.suffix_append _ _).isInfix) (List.ne_nil_of_length_pos (by omega))
    refine ⟨m ++ R, ?_, by simp only [List.length_append, List.length_cons]; omega⟩
    have hx' : mk (x.toWord.take (x.norm - k)) * (mk (y.toWord.take k))⁻¹ = x := by
      rw [hxy, inv_mk, invRev_invRev, mul_mk, List.take_append_drop, mk_toWord]
    have hy' : mk (y.toWord.take k) * mk (m ++ R) = (y :: L).prod := by
      rw [mul_mk, ← List.append_assoc, ← h1, ← hR, mk_toWord]
    rw [List.prod_cons, ← hy']
    nth_rw 1 [← hx']
    rw [mul_assoc, inv_mul_cancel_left, mul_mk, toWord_mk, ← List.append_assoc, hr.reduce_eq]

/-- A product of `n` elements of a Nielsen reduced set and their inverses, none of them followed by its
inverse, has at least `n` letters. -/
theorem length_le_norm_prod (hU : IsNielsenReduced U) {L : List (FreeGroup α)}
    (hL : ∀ x ∈ L, x ∈ U ∪ U⁻¹) (h : L.IsChain fun x y => x * y ≠ 1) :
    L.length ≤ L.prod.norm := by
  cases L with
  | nil => simp
  | cons x L =>
    obtain ⟨R, hR, hLR⟩ := exists_prefix hU L x hL h
    have h0 := norm_eq_zero.not.2 (hU.ne_one x (hL x (by simp)))
    have hk : (L.head?.map (overlap x)).getD 0 < x.norm := by
      cases L with
      | nil => exact Nat.pos_of_ne_zero h0
      | cons y L =>
        have := two_mul_overlap_le hU (hL x (by simp)) (hL y (by simp))
          (List.isChain_cons_cons.1 h).1
        simp only [List.head?_cons, Option.map_some, Option.getD_some]
        omega
    rw [norm, hR, List.length_append, List.length_take, ← norm, List.length_cons]
    omega

/-- **Nielsen's theorem.**  The elements of a Nielsen reduced set are a basis of the subgroup that they
generate, if none of them is the inverse of another. -/
theorem injective_lift (hU : IsNielsenReduced U) (h : Disjoint U U⁻¹) :
    Function.Injective (FreeGroup.lift ((↑) : U → FreeGroup α)) := by
  classical
  rw [injective_iff_map_eq_one]
  intro w hw
  let f : U × Bool → FreeGroup α := fun x => cond x.2 x.1 (x.1 : FreeGroup α)⁻¹
  have h1 : FreeGroup.lift ((↑) : U → FreeGroup α) w = (w.toWord.map f).prod := by
    conv_lhs => rw [← mk_toWord (x := w), lift_mk]
  have h2 := length_le_norm_prod hU (L := w.toWord.map f) (by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rintro ⟨x, _ | _⟩ -
    · exact Or.inr (by simp [f])
    · exact Or.inl x.2) (by
    rw [List.isChain_map]
    refine isReduced_toWord.imp ?_
    rintro ⟨x, b⟩ ⟨y, c⟩ hxy h0
    have hne (z : U) : (z : FreeGroup α)⁻¹ ∉ U := fun hz =>
      Set.disjoint_left.1 h hz (Set.inv_mem_inv.2 z.2)
    cases b <;> cases c
    · have h0 : (x : FreeGroup α)⁻¹ * (y : FreeGroup α)⁻¹ = 1 := h0
      exact hne y (inv_mul_eq_one.1 h0 ▸ x.2)
    · exact absurd (hxy (Subtype.ext (inv_mul_eq_one.1 h0))) (by simp)
    · exact absurd (hxy (Subtype.ext (mul_inv_eq_one.1 h0))) (by simp)
    · have h0 : (x : FreeGroup α) * y = 1 := h0
      exact hne x (inv_eq_of_mul_eq_one_right h0 ▸ y.2))
  rw [← h1, hw, norm_one, List.length_map] at h2
  exact toWord_eq_nil_iff.1 (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h2))

/-! ### Reduction -/

omit [DecidableEq α] in
/-- Replacing one generator by an element of the subgroup gives generators, if the old one can be
recovered. -/
theorem closure_update {n : ℕ} {v : Fin n → FreeGroup α} {i : Fin n} {x : FreeGroup α}
    (hx : x ∈ Subgroup.closure (Set.range v))
    (hi : v i ∈ Subgroup.closure (Set.range (Function.update v i x))) :
    Subgroup.closure (Set.range (Function.update v i x)) = Subgroup.closure (Set.range v) := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨k, rfl⟩
    obtain rfl | hk := eq_or_ne k i
    · simpa using hx
    · rw [Function.update_of_ne hk]
      exact Subgroup.subset_closure ⟨k, rfl⟩
  · rintro _ ⟨k, rfl⟩
    obtain rfl | hk := eq_or_ne k i
    · exact hi
    · exact Subgroup.subset_closure ⟨k, Function.update_of_ne hk _ _⟩

/-- Every finitely generated subgroup of a free group is generated by a finite Nielsen reduced set in
which no element is the inverse of another. -/
theorem exists_isNielsenReduced (H : Subgroup (FreeGroup α)) (hH : H.FG) :
    ∃ U : Set (FreeGroup α), U.Finite ∧ IsNielsenReduced U ∧ Disjoint U U⁻¹ ∧
      Subgroup.closure U = H := by
  classical
  -- the least number of generators
  obtain ⟨n, ⟨v₀, hv₀⟩, hn⟩ : ∃ n, (∃ v : Fin n → FreeGroup α, Subgroup.closure (Set.range v) = H) ∧
      ∀ m < n, ¬ ∃ v : Fin m → FreeGroup α, Subgroup.closure (Set.range v) = H := by
    have hn : ∃ n, ∃ v : Fin n → FreeGroup α, Subgroup.closure (Set.range v) = H := by
      obtain ⟨S, hS⟩ := hH
      exact ⟨S.card, fun i => S.equivFin.symm i, by
        rw [← hS, Set.range_comp' Subtype.val S.equivFin.symm, S.equivFin.symm.surjective.range_eq]
        simp⟩
    exact ⟨Nat.find hn, Nat.find_spec hn, fun m => Nat.find_min hn⟩
  -- generators that no multiplication brings forward in Nielsen's order
  let e := embeddingToCardinal (α := α × Bool)
  have hwf : IsWellFounded (FreeGroup α) (NielsenLT e) := ⟨NielsenLT.wellFounded⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    ((fun v i => IsWellFounded.rank (NielsenLT e) (v i)) ''
      {v : Fin n → FreeGroup α | Subgroup.closure (Set.range v) = H}) ⟨_, v₀, hv₀, rfl⟩
  replace hv : Subgroup.closure (Set.range v) = H := hv
  have hmove (i : Fin n) (x : FreeGroup α)
      (h : Subgroup.closure (Set.range (Function.update v i x)) = H) : ¬ NielsenLT e x (v i) := by
    intro hlt
    refine hmin _ ⟨_, h, rfl⟩ (Pi.lt_def.2 ⟨fun k => ?_, i, ?_⟩)
    · obtain rfl | hk := eq_or_ne k i
      · simpa using (IsWellFounded.rank_lt_of_rel hlt).le
      · simp [hk]
    · simpa using IsWellFounded.rank_lt_of_rel hlt
  have hmul {i j : Fin n} (hij : i ≠ j) {x y : FreeGroup α} (hx : x = v i ∨ x = (v i)⁻¹)
      (hy : y = v j ∨ y = (v j)⁻¹) : ¬ NielsenLT e (x * y) x := by
    have hmem {w : Fin n → FreeGroup α} {k : Fin n} {z : FreeGroup α} (hz : z = w k ∨ z = (w k)⁻¹) :
        z ∈ Subgroup.closure (Set.range w) := by
      have := Subgroup.subset_closure (Set.mem_range_self (f := w) k)
      rcases hz with rfl | rfl
      exacts [this, inv_mem this]
    have h := hmove i (x * y) (hv ▸ closure_update (mul_mem (hmem hx) (hmem hy)) ?_)
    · rcases hx with rfl | rfl
      · exact h
      · rwa [nielsenLT_inv_right]
    · have h1 := mul_mem (hmem (w := Function.update v i (x * y)) (k := i) (z := x * y)
        (by simp))
        (inv_mem (hmem (w := Function.update v i (x * y)) (k := j) (z := y) (by simpa [hij.symm])))
      rcases hx with rfl | rfl
      · simpa using h1
      · simpa using inv_mem h1
  -- no generator can be left out
  have hred (i : Fin n) : v i ∉ Subgroup.closure (v '' {i}ᶜ) := by
    intro hi
    cases n with
    | zero => exact i.elim0
    | succ n =>
      refine hn n n.lt_succ_self ⟨v ∘ i.succAbove, ?_⟩
      rw [Set.range_comp, Fin.range_succAbove, ← hv]
      refine le_antisymm (Subgroup.closure_mono (Set.image_subset_range _ _))
        ((Subgroup.closure_le _).2 ?_)
      rintro _ ⟨k, rfl⟩
      obtain rfl | hk := eq_or_ne k i
      · exact hi
      · exact Subgroup.subset_closure ⟨k, hk, rfl⟩
  have hne (i : Fin n) : v i ≠ 1 := fun h => hred i (h ▸ one_mem _)
  have hU {x : FreeGroup α} (hx : x ∈ Set.range v ∪ (Set.range v)⁻¹) :
      ∃ i, x = v i ∨ x = (v i)⁻¹ := by
    rcases hx with ⟨i, rfl⟩ | ⟨i, hi⟩
    exacts [⟨i, Or.inl rfl⟩, ⟨i, Or.inr (by rw [hi, inv_inv])⟩]
  have hlt {x y : FreeGroup α} (hx : x ∈ Set.range v ∪ (Set.range v)⁻¹)
      (hy : y ∈ Set.range v ∪ (Set.range v)⁻¹) (h : x * y ≠ 1) : ¬ NielsenLT e (x * y) x := by
    obtain ⟨i, hi⟩ := hU hx
    obtain ⟨j, hj⟩ := hU hy
    obtain rfl | hij := eq_or_ne i j
    · obtain rfl : x = y := by
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all
      have := norm_lt_norm_mul_self (u := x) (by rintro rfl; simp at h)
      rintro (h | h) <;> omega
    · exact hmul hij hi hj
  have hlt' {x y : FreeGroup α} (hx : x ∈ Set.range v ∪ (Set.range v)⁻¹)
      (hy : y ∈ Set.range v ∪ (Set.range v)⁻¹) (h : x * y ≠ 1) : ¬ NielsenLT e (x * y) y := by
    have hinv {z : FreeGroup α} (hz : z ∈ Set.range v ∪ (Set.range v)⁻¹) :
        z⁻¹ ∈ Set.range v ∪ (Set.range v)⁻¹ := by
      rw [← Set.mem_inv, Set.union_inv, inv_inv, Set.union_comm]
      exact hz
    have := hlt (hinv hy) (hinv hx) (by rwa [← mul_inv_rev, inv_ne_one])
    rwa [← mul_inv_rev, nielsenLT_inv_left, nielsenLT_inv_right] at this
  have hle {x y : FreeGroup α} (h : ¬ NielsenLT e x y) : y.norm ≤ x.norm :=
    not_lt.1 fun hlt => h (Or.inl hlt)
  refine ⟨Set.range v, Set.finite_range v, ⟨fun x hx => ?_, fun x hx y hy h => ⟨hle (hlt hx hy h),
    hle (hlt' hx hy h)⟩, fun x hx y hy z hz hxy hyz => ?_⟩, Set.disjoint_left.2 ?_, hv⟩
  · obtain ⟨i, rfl | rfl⟩ := hU hx
    exacts [hne i, inv_ne_one.2 (hne i)]
  · have h1 := hle (hlt' hx hy hxy)
    have h2 := hle (hlt hy hz hyz)
    have h3 := hle (hlt hx hy hxy)
    have h4 := hle (hlt' hy hz hyz)
    have h5 := (toWord_mul_eq x y).2.2.1
    have h6 := (toWord_mul_eq y z).2.2.1
    have hy1 : y ≠ 1 := by
      obtain ⟨i, rfl | rfl⟩ := hU hy
      exacts [hne i, inv_ne_one.2 (hne i)]
    exact (overlap_add_lt_iff (by omega) (by omega)).1 (overlap_add_lt_of_not_nielsenLT e.injective hy1
      (hlt hx hy hxy) (hlt' hx hy hxy) (hlt hy hz hyz) (hlt' hy hz hyz))
  · rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    obtain rfl | hij := eq_or_ne i j
    · have h1 := norm_lt_norm_mul_self (hne i)
      nth_rw 2 [hj] at h1
      simp at h1
    · refine hred i ?_
      rw [← inv_inv (v i), ← hj]
      exact inv_mem (Subgroup.subset_closure ⟨j, hij.symm, rfl⟩)

end Published3.NielsenReducedPairSanity
