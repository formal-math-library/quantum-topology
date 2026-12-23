/-
The twists of the chain computed on the loops of the standard surface.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Twist
import Canon.Surface.Wajnryb.Proofs.Algebra.Basic
import Canon.Surface.Wajnryb.Proofs.Relations.Block

/-!
# The products along the chain

Automorphisms act on a tuple `x k`, `s k` as the twists of a chain act on the standard loops.
The products of the chain up and down are computed, and between two twists round all holes they
act as the half turn: `x k` goes to the inverse of the loop round the hole on the other sheet and
`s k` to the crossing back.

## Main definitions

* `Surface.Wajnryb.IsChainAction`: the rules.

## Main results

* `Surface.Wajnryb.IsChainAction.isBlockAction`: the first three holes form a block.
* `Surface.Wajnryb.IsChainAction.hyper_apply`: the word of the hyperelliptic involution on the
  tuple.
-/

open Canon.CharacterVariety.HandlebodyDensity

namespace Surface.Wajnryb

variable {π : Type*} [Group π]

/-- The rules of the twists about a chain on a tuple of loops: `a (2 k + 1)` goes round the
`k`-th hole, `a (2 k + 2)` over the gap after it, `a 0` round the first two holes. -/
structure IsChainAction (g : ℕ) (P : Tuple π) (a : ℕ → MulAut π) : Prop where
  /-- The loops across end with the identity. -/
  s_top : P.s g = 1
  /-- The twist round a hole on the loops round holes. -/
  odd_x : ∀ k < g, ∀ l < g, a (2 * k + 1) (P.x l) = P.x l
  /-- The twist round a hole on the loops across. -/
  odd_s : ∀ k < g, ∀ l < g, a (2 * k + 1) (P.s l) = if l = k then P.s l * P.x l else P.s l
  /-- The twist over a gap on the loops round holes. -/
  even_x : ∀ k < g, ∀ l < g, a (2 * k + 2) (P.x l) =
    if l = k then P.x l * ((P.s k)⁻¹ * P.s (k + 1))
    else if l = k + 1 then ((P.s k)⁻¹ * P.s (k + 1))⁻¹ * P.x l else P.x l
  /-- The twist over a gap on the loops across. -/
  even_s : ∀ k < g, ∀ l < g, a (2 * k + 2) (P.s l) = P.s l
  /-- The twist round two holes on the loops round holes. -/
  zero_x : ∀ l < g, a 0 (P.x l) =
    if l < 2 then (P.x 0 * P.x 1)⁻¹ * P.x l * (P.x 0 * P.x 1) else P.x l
  /-- The twist round two holes on the loops across. -/
  zero_s : ∀ l < g, a 0 (P.s l) = if l < 2 then P.s l * (P.x 0 * P.x 1) else P.s l

namespace IsChainAction

variable {g : ℕ} {P : Tuple π} {a : ℕ → MulAut π} (h : IsChainAction g P a)
include h

/-- The rules on the loops across hold up to the last gap. -/
theorem s_fix {f : MulAut π} (hf : ∀ l < g, f (P.s l) = P.s l) {l : ℕ} (hl : l ≤ g) :
    f (P.s l) = P.s l := by
  rcases hl.lt_or_eq with hl | rfl
  · exact hf l hl
  · rw [h.s_top, map_one]

/-- The first three holes form a block. -/
theorem isBlockAction (hg : 3 ≤ g) :
    IsBlockAction a (P.x 0) (P.x 1) (P.x 2) (P.s 0) (P.s 1) (P.s 2) (P.s 3) := by
  have s0 := h.s_fix (f := a 0)
  have h0 : a 0 (P.s 3) = P.s 3 := by
    rcases (show 3 ≤ g from hg).lt_or_eq with h3 | h3
    · simp [h.zero_s 3 h3]
    · rw [h3, h.s_top, map_one]
  have hodd : ∀ k < 3, a (2 * k + 1) (P.s 3) = P.s 3 := fun k hk => by
    rcases (show 3 ≤ g from hg).lt_or_eq with h3 | h3
    · simp [h.odd_s k (by omega) 3 h3, show 3 ≠ k by omega]
    · rw [h3, h.s_top, map_one]
  have heven : ∀ k < 3, a (2 * k + 2) (P.s 3) = P.s 3 := fun k hk =>
    h.s_fix (fun l hl => h.even_s k (by omega) l hl) hg
  constructor <;>
    simp [h.zero_x _ (show 0 < g by omega), h.zero_x _ (show 1 < g by omega),
      h.zero_x _ (show 2 < g by omega), h.zero_s _ (show 0 < g by omega),
      h.zero_s _ (show 1 < g by omega), h.zero_s _ (show 2 < g by omega), h0,
      h.odd_x 0 (by omega) _ (show 0 < g by omega), h.odd_x 0 (by omega) _ (show 1 < g by omega),
      h.odd_x 0 (by omega) _ (show 2 < g by omega), h.odd_s 0 (by omega) _ (show 0 < g by omega),
      h.odd_s 0 (by omega) _ (show 1 < g by omega), h.odd_s 0 (by omega) _ (show 2 < g by omega),
      h.odd_x 1 (by omega) _ (show 0 < g by omega), h.odd_x 1 (by omega) _ (show 1 < g by omega),
      h.odd_x 1 (by omega) _ (show 2 < g by omega), h.odd_s 1 (by omega) _ (show 0 < g by omega),
      h.odd_s 1 (by omega) _ (show 1 < g by omega), h.odd_s 1 (by omega) _ (show 2 < g by omega),
      h.odd_x 2 (by omega) _ (show 0 < g by omega), h.odd_x 2 (by omega) _ (show 1 < g by omega),
      h.odd_x 2 (by omega) _ (show 2 < g by omega), h.odd_s 2 (by omega) _ (show 0 < g by omega),
      h.odd_s 2 (by omega) _ (show 1 < g by omega), h.odd_s 2 (by omega) _ (show 2 < g by omega),
      h.even_x 0 (by omega) _ (show 0 < g by omega), h.even_x 0 (by omega) _ (show 1 < g by omega),
      h.even_x 0 (by omega) _ (show 2 < g by omega), h.even_s 0 (by omega) _ (show 0 < g by omega),
      h.even_s 0 (by omega) _ (show 1 < g by omega), h.even_s 0 (by omega) _ (show 2 < g by omega),
      h.even_x 1 (by omega) _ (show 0 < g by omega), h.even_x 1 (by omega) _ (show 1 < g by omega),
      h.even_x 1 (by omega) _ (show 2 < g by omega), h.even_s 1 (by omega) _ (show 0 < g by omega),
      h.even_s 1 (by omega) _ (show 1 < g by omega), h.even_s 1 (by omega) _ (show 2 < g by omega),
      h.even_x 2 (by omega) _ (show 0 < g by omega), h.even_x 2 (by omega) _ (show 1 < g by omega),
      h.even_x 2 (by omega) _ (show 2 < g by omega), h.even_s 2 (by omega) _ (show 0 < g by omega),
      h.even_s 2 (by omega) _ (show 1 < g by omega), h.even_s 2 (by omega) _ (show 2 < g by omega),
      hodd 0 (by omega), hodd 1 (by omega), hodd 2 (by omega), heven 0 (by omega),
      heven 1 (by omega), heven 2 (by omega)]

/-- The first `2 m` twists up the chain. -/
theorem up_apply {m : ℕ} (hm : m ≤ g) : ∀ l < g,
    ((List.range' 1 (2 * m)).map a).prod (P.s l) =
      (if l < m then P.s 0 * prefixProd P.x (l + 1) else P.s l) ∧
    ((List.range' 1 (2 * m)).map a).prod (P.x l) =
      if l < m then (P.s l)⁻¹ * P.s (l + 1)
      else if l = m then (P.s l)⁻¹ * P.s 0 * prefixProd P.x (l + 1) else P.x l := by
  induction m with
  | zero =>
    intro l hl
    refine ⟨by simp, ?_⟩
    by_cases h0 : l = 0
    · subst h0
      simp [prefixProd_succ]
    · simp [h0]
  | succ m ih =>
    have hm' : m < g := hm
    have e : List.range' 1 (2 * (m + 1)) = List.range' 1 (2 * m) ++ [2 * m + 1, 2 * m + 2] := by
      rw [show [2 * m + 1, 2 * m + 2] = List.range' (1 + 1 * (2 * m)) 2 by
        simp [List.range'_succ]; omega, List.range'_append, show 2 * m + 2 = 2 * (m + 1) by ring]
    set U := ((List.range' 1 (2 * m)).map a).prod
    have ih' := ih hm'.le
    have hU : U (P.s (m + 1)) = P.s (m + 1) := by
      rcases (show m + 1 ≤ g from hm).lt_or_eq with h1 | h1
      · rw [(ih' _ h1).1, if_neg (by omega)]
      · rw [h1, h.s_top, map_one]
    intro l hl
    rw [e, List.map_append, List.prod_append, show ((List.range' 1 (2 * m)).map a).prod = U from rfl]
    clear_value U
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      MulAut.mul_apply]
    refine ⟨?_, ?_⟩
    · rw [h.even_s m hm' l hl, h.odd_s m hm' l hl]
      rcases lt_trichotomy l m with hlm | rfl | hlm
      · rw [if_neg hlm.ne, (ih' l hl).1, if_pos hlm, if_pos (show l < m + 1 by omega)]
      · rw [if_pos rfl, map_mul, (ih' l hl).1, (ih' l hl).2, if_neg (lt_irrefl l),
          if_neg (lt_irrefl l), if_pos rfl, if_pos (show l < l + 1 by omega)]
        group
      · rw [if_neg hlm.ne', (ih' l hl).1, if_neg (show ¬l < m by omega),
          if_neg (show ¬l < m + 1 by omega)]
    · rw [h.even_x m hm' l hl]
      have hs1 : a (2 * m + 1) (P.s (m + 1)) = P.s (m + 1) := by
        rcases (show m + 1 ≤ g from hm).lt_or_eq with h1 | h1
        · rw [h.odd_s m hm' _ h1, if_neg (by omega)]
        · rw [h1, h.s_top, map_one]
      rcases lt_trichotomy l m with hlm | rfl | hlm
      · rw [if_neg hlm.ne, if_neg (show ¬l = m + 1 by omega), h.odd_x m hm' l hl, (ih' l hl).2,
          if_pos hlm, if_pos (show l < m + 1 by omega)]
      · rw [if_pos rfl, if_pos (show l < l + 1 by omega)]
        simp only [map_mul, map_inv, hs1, h.odd_s l hm' l hl, h.odd_x l hm' l hl, if_true, hU,
          (ih' l hl).1, (ih' l hl).2, if_neg (lt_irrefl l)]
        group
      · rcases (show m + 1 ≤ l from hlm).eq_or_lt with hl1 | hl1
        · subst hl1
          rw [if_neg (by omega), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl]
          simp only [map_mul, map_inv, hs1, h.odd_s m hm' m hm', h.odd_x m hm' _ hl,
            if_true, hU, (ih' m hm').1, (ih' m hm').2, (ih' _ hl).2, if_neg (lt_irrefl m),
            show ¬m + 1 < m by omega, show ¬m + 1 = m by omega, if_false]
          rw [prefixProd_succ P.x (m + 1)]
          group
        · rw [if_neg (by omega), if_neg (by omega), h.odd_x m hm' l hl, (ih' l hl).2,
            if_neg (show ¬l < m by omega), if_neg (show ¬l = m by omega),
            if_neg (show ¬l < m + 1 by omega), if_neg (show ¬l = m + 1 by omega)]

/-- The twists of the chain down to the `2 j + 1`-st. -/
theorem down_apply {i j : ℕ} (hij : j + i = g) : ∀ l < g,
    ((List.range' (2 * j + 1) (2 * i)).map a).reverse.prod (P.s l) =
      (if l < j then P.s l else suffixProd g P.y l) ∧
    ((List.range' (2 * j + 1) (2 * i)).map a).reverse.prod (P.x l) =
      if l < j then P.x l else if l = j then (P.s l)⁻¹ * suffixProd g P.y l
      else (suffixProd g P.y l)⁻¹ * P.s (l - 1) * (P.s l)⁻¹ * suffixProd g P.y l := by
  induction i generalizing j with
  | zero =>
    intro l hl
    simp [show l < j by omega]
  | succ i ih =>
    have e : List.range' (2 * j + 1) (2 * (i + 1)) =
        (2 * j + 1) :: (2 * j + 2) :: List.range' (2 * (j + 1) + 1) (2 * i) := by
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, List.range'_succ, List.range'_succ]
      congr 3
    have hj : j < g := by omega
    have ih' := ih (j := j + 1) (by omega)
    set D := ((List.range' (2 * (j + 1) + 1) (2 * i)).map a).reverse.prod
    have hDs : D (P.s (j + 1)) = suffixProd g P.y (j + 1) := by
      rcases (show j + 1 ≤ g from hj).lt_or_eq with h1 | h1
      · rw [(ih' _ h1).1, if_neg (lt_irrefl _)]
      · rw [h1, h.s_top, map_one]
        simp [suffixProd]
    have hQ : suffixProd g P.y j = P.s j * P.x j * (P.s j)⁻¹ * suffixProd g P.y (j + 1) := by
      simp only [suffixProd, prefixProd_succ, mul_inv_rev, Tuple.y]
      group
    intro l hl
    rw [e]
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, MulAut.mul_apply]
    rw [show ((List.range' (2 * (j + 1) + 1) (2 * i)).map a).reverse.prod = D from rfl]
    clear_value D
    rw [h.odd_s j hj l hl, h.odd_x j hj l hl]
    rcases lt_trichotomy l j with hlj | rfl | hlj
    · refine ⟨?_, ?_⟩
      · rw [if_neg hlj.ne, h.even_s j hj l hl, (ih' l hl).1, if_pos (show l < j + 1 by omega),
          if_pos hlj]
      · rw [h.even_x j hj l hl, if_neg hlj.ne, if_neg (by omega), (ih' l hl).2,
          if_pos (show l < j + 1 by omega), if_pos hlj]
    · refine ⟨?_, ?_⟩
      · rw [if_pos rfl, map_mul, h.even_s l hj l hl, h.even_x l hj l hl, if_pos rfl]
        simp only [map_mul, map_inv, hDs, (ih' l hl).1, (ih' l hl).2, lt_add_iff_pos_right,
          zero_lt_one, if_true, lt_irrefl, if_false, hQ, mul_assoc]
      · rw [h.even_x l hj l hl, if_pos rfl]
        simp only [map_mul, map_inv, hDs, (ih' l hl).1, (ih' l hl).2, lt_add_iff_pos_right,
          zero_lt_one, if_true, lt_irrefl, if_false, hQ]
        group
    · refine ⟨?_, ?_⟩
      · rw [if_neg hlj.ne', h.even_s j hj l hl, (ih' l hl).1, if_neg (show ¬l < j + 1 by omega),
          if_neg (show ¬l < j by omega)]
      · rcases (show j + 1 ≤ l from hlj).eq_or_lt with hl1 | hl1
        · subst hl1
          rw [h.even_x j hj _ hl, if_neg (by omega), if_pos rfl]
          simp only [map_mul, map_inv, hDs, (ih' _ hl).2, (ih' j hj).1, lt_irrefl, if_false,
            if_true, show j < j + 1 by omega, show ¬j + 1 < j by omega, show ¬j + 1 = j by omega,
            Nat.add_sub_cancel]
          group
        · rw [h.even_x j hj l hl, if_neg (by omega), if_neg (by omega), (ih' l hl).2,
            if_neg (show ¬l < j + 1 by omega), if_neg (show ¬l = j + 1 by omega),
            if_neg (show ¬l < j by omega), if_neg (show ¬l = j by omega)]

/-- The word of the hyperelliptic involution as the half turn. -/
theorem hyper_apply (hg : 0 < g) (hP : P.Relation g) {R : MulAut π}
    (hx : ∀ l < g, R (P.x l) = (prefixProd P.x g)⁻¹ * P.x l * prefixProd P.x g)
    (hs : ∀ l < g, R (P.s l) = P.s l * prefixProd P.x g) : ∀ l < g,
    (R * downWord g a * upWord g a * R) (P.x l) =
        prefixProd P.y l * (P.y l)⁻¹ * (prefixProd P.y l)⁻¹ ∧
      (R * downWord g a * upWord g a * R) (P.s l) =
        prefixProd P.x l * (P.s l)⁻¹ * (prefixProd P.y l)⁻¹ := by
  set N := prefixProd P.x g
  set U := upWord g a
  set D := downWord g a
  have hU : ∀ l < g, U (P.s l) = P.s 0 * prefixProd P.x (l + 1) ∧
      U (P.x l) = (P.s l)⁻¹ * P.s (l + 1) := fun l hl => by
    obtain ⟨h1, h2⟩ := h.up_apply le_rfl l hl
    exact ⟨h1.trans (if_pos hl), h2.trans (if_pos hl)⟩
  have hD : ∀ l ≤ g, D (P.s l) = suffixProd g P.y l := fun l hl => by
    rcases hl.lt_or_eq with hl | rfl
    · exact ((h.down_apply (i := g) (j := 0) (zero_add g) l hl).1.trans
        (if_neg (Nat.not_lt_zero l)))
    · rw [h.s_top, map_one]
      simp [suffixProd]
  have hDx : ∀ l < g, D (P.x l) = if l = 0 then (P.s l)⁻¹ * suffixProd g P.y l
      else (suffixProd g P.y l)⁻¹ * P.s (l - 1) * (P.s l)⁻¹ * suffixProd g P.y l := fun l hl =>
    (h.down_apply (i := g) (j := 0) (zero_add g) l hl).2.trans (if_neg (Nat.not_lt_zero l))
  have hUN : ∀ l ≤ g, U (prefixProd P.x l) = (P.s 0)⁻¹ * P.s l := fun l hl => by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [prefixProd_succ, map_mul, ih (by omega), (hU l hl).2]
      group
  have hDP : ∀ l < g, D (prefixProd P.x (l + 1)) =
      prefixProd P.x l * (P.s l)⁻¹ * suffixProd g P.y l := fun l hl => by
    induction l with
    | zero => simp [prefixProd_succ, hDx 0 hl]
    | succ l ih =>
      rw [prefixProd_succ P.x (l + 1), map_mul, ih (by omega), hDx (l + 1) hl,
        if_neg (Nat.succ_ne_zero l), Nat.add_sub_cancel]
      simp only [suffixProd, prefixProd_succ, mul_inv_rev, inv_inv, Tuple.y]
      group
  have hN : D (U N) = N⁻¹ := by
    rw [hUN g le_rfl, h.s_top, mul_one, map_inv, hD 0 (Nat.zero_le g), suffixProd_zero, hP]
  have hy : ∀ l ≤ g, R (prefixProd P.y l) = prefixProd P.y l := fun l hl => by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [prefixProd_succ, map_mul, ih (by omega)]
      simp only [Tuple.y, map_mul, map_inv, hx l hl, hs l hl, N]
      group
  have hNy : prefixProd P.y g = N := hP
  intro l hl
  have hy1 : R (P.y l) = P.y l := by
    simp only [Tuple.y, map_mul, map_inv, hx l hl, hs l hl, N]
    group
  constructor
  · have e : (D * U) (N⁻¹ * P.x l * N) =
        prefixProd P.y l * (P.y l)⁻¹ * (prefixProd P.y l)⁻¹ := by
      simp only [MulAut.mul_apply, map_mul, map_inv, hN, (hU l hl).2, hD l hl.le,
        hD (l + 1) hl, suffixProd, hNy, prefixProd_succ, mul_inv_rev, inv_inv]
      group
    calc (R * D * U * R) (P.x l) = R ((D * U) (N⁻¹ * P.x l * N)) := by
          simp only [MulAut.mul_apply, hx l hl, N]
      _ = _ := by
          rw [e, map_mul, map_mul, map_inv, map_inv, hy1, hy l hl.le]
  · have hPl : R (prefixProd P.x l) = N⁻¹ * prefixProd P.x l * N := by
      clear hy1
      induction l with
      | zero => simp
      | succ l ih =>
        rw [prefixProd_succ, map_mul, ih (by omega), hx l (by omega)]
        simp only [N]
        group
    have e : (D * U) (P.s l * N) = N * prefixProd P.x l * (P.s l)⁻¹ * (prefixProd P.y l)⁻¹ := by
      simp only [MulAut.mul_apply, map_mul, hN, (hU l hl).1, hDP l hl,
        hD 0 (Nat.zero_le g), suffixProd, prefixProd_zero, hNy, inv_one, one_mul]
      group
    calc (R * D * U * R) (P.s l) = R ((D * U) (P.s l * N)) := by
          simp only [MulAut.mul_apply, hs l hl, N]
      _ = _ := by
          have hRN : R N = N := by rw [← hNy, hy g le_rfl]
          rw [e]
          simp only [map_mul, map_inv, hRN, hPl, hs l hl, hy l hl.le]
          group

end IsChainAction

end Surface.Wajnryb
