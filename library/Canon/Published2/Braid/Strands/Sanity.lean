/-
Tests for the strands of a braid word.
-/
import Canon.Braid.ExponentSum
import Canon.Lemmas.Links3.Braid.KeepStrandsMul
import Canon.Lemmas.Links3.Braid.SatelliteConj
import Canon.Published2.Braid.Strands

/-!
# Tests for the strands of a braid word

The braid of the remaining strands depends only on the braid, and deleting strands is the same as
replacing them by no strand. If no strand is deleted, the word does not change. The exponent sum of
the braid is the sum of the crossings inside two complementary sets of strands and the crossings
between them, so the signed number of crossings depends only on the braid, too.

Examples: the two strands of the Hopf link cross twice; the braid of the Borromean rings has no
crossings between two strands, counted with signs, and falls apart when a strand is deleted.
-/

namespace Published2.Braid.StrandsSanity

open _root_.Braid Finset Published3.Braid Published3.Links.CabledWord

variable {n m : ℕ}

/-- The braid of the remaining word is the one that is left of the braid of the word. -/
theorem mk_subword (s : Finset (Fin n)) (h : s.card = m) (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk m (FreeGroup.mk (subword s h w)) =
      keepStrands s h (BraidGroup.mk n (FreeGroup.mk w)) := by
  induction w generalizing s with
  | nil => exact (map_one _).trans ((keepStrands_one h).symm.trans (congrArg _ (map_one _).symm))
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    have hT : (movedPlaces s i).card = m := (card_map _).trans h
    have hc : keptCrossing m (movedPlaces s i) i = keptCrossing m s i := by
      rw [keptCrossing_eq (k := m) (i := i) (a := ⟨i.val, by omega⟩) (b := ⟨i.val + 1, by omega⟩)
        rfl rfl (mem_movedPlaces_left (b := ⟨i.val + 1, by omega⟩) rfl rfl)
        (mem_movedPlaces_right (a := ⟨i.val, by omega⟩) rfl rfl)
        (card_movedPlaces (Or.inl le_rfl)), keptCrossing]
      simp only [and_comm]
    have hp : BraidGroup.toPerm n (BraidGroup.σ i) = BraidGroup.adjSwap n i :=
      BraidGroup.lift_σ _ _ _ i
    have h1 : keepStrands s h (BraidGroup.mk n (FreeGroup.mk ((i, b) :: w))) =
        cond b (keptCrossing m s i) (keptCrossing m s i)⁻¹ *
          keepStrands (movedPlaces s i) hT (BraidGroup.mk n (FreeGroup.mk w)) := by
      rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
      cases b
      · refine (keepStrands_mul h hT _ _ fun a => ?_).trans ?_
        · change _ ↔ BraidGroup.toPerm n (BraidGroup.σ i)⁻¹ a ∈ s
          rw [map_inv, hp, BraidGroup.adjSwap, Equiv.swap_inv]
          exact mem_movedPlaces
        · rw [← hc, cond_false, ← keepStrands_σ_inv h]
          rfl
      · refine (keepStrands_mul h hT _ _ fun a => ?_).trans ?_
        · change _ ↔ BraidGroup.toPerm n (BraidGroup.σ i) a ∈ s
          rw [hp]
          exact mem_movedPlaces
        · rw [cond_true, ← keepStrands_σ h]
          rfl
    rw [h1, ← ih, subword, keptCrossing]
    split_ifs with hs
    · rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
      refine congrArg (· * _) ?_
      have hlt := card_filter_lt h (i := ⟨i, by omega⟩) (i' := ⟨i + 1, by omega⟩) rfl hs
      have hg : Combing.gen m #{a ∈ s | a.val < i.val} =
          BraidGroup.σ ⟨(s.filter (· < ⟨i, by omega⟩)).card, hlt⟩ := Combing.gen_of_lt hlt
      rw [hg]
      cases b <;> rfl
    · cases b <;> simp [afterCrossing, movedPlaces]

/-- Deleting strands is replacing them by no strand. -/
theorem subword_eq_labelledCableWord (s : Finset (Fin n)) (w : List (Fin (n - 1) × Bool)) :
    subword s (by simp) w = KnotsQuivers.labelledCableWord (fun i => if i ∈ s then 1 else 0) w := by
  have key : ∀ (s : Finset (Fin n)) {m : ℕ} (h : s.card = m),
      (subword s h w).map (Prod.map Fin.val id) =
        (KnotsQuivers.labelledCableWord (fun i => if i ∈ s then 1 else 0) w).map
          (Prod.map Fin.val id) := by
    induction w with
    | nil => exact fun _ _ _ => rfl
    | cons x w ih =>
      intro s m h
      obtain ⟨i, b⟩ := x
      have h1 : ((fun j => if j ∈ s then 1 else 0) ∘ BraidGroup.adjSwap n i : Fin n → ℕ) =
          fun j => if j ∈ afterCrossing s i then 1 else 0 := by
        funext j
        simp [afterCrossing, BraidGroup.adjSwap]
      have h2 : QuantumInvariant.bundleOffset id (fun j => if j ∈ s then 1 else 0) i =
          (s.filter (· < ⟨i, by omega⟩)).card := by
        rw [← sum_Iio_eq_bundleOffset _ ⟨i, by omega⟩, card_filter, ← sum_filter, ← sum_filter]
        exact sum_congr (by ext; simp [and_comm]) fun _ _ => rfl
      have h3 : letterWord (fun j => if j ∈ s then 1 else 0) (i, b) =
          if ⟨i, by omega⟩ ∈ s ∧ ⟨i + 1, by omega⟩ ∈ s then
            [((s.filter (· < ⟨i, by omega⟩)).card, b)] else [] := by
        have h4 := QuantumInvariant.bundleOffset_comp_slotSwap id
          (fun j => if j ∈ s then 1 else 0) i (j := i) (by simp)
        rw [h2] at h4
        simp only [letterWord, h2, h4]
        cases b <;> by_cases h5 : ⟨i, by omega⟩ ∈ s <;> by_cases h6 : ⟨i + 1, by omega⟩ ∈ s <;>
          simp [h5, h6, slotSwap, Garside.blockCrossingWord, Garside.descWord, Garside.invWord]
      refine .trans ?_ (map_val_labelledCableWord_cons _ _ w).symm
      rw [h3, show (fun j => if j ∈ s then 1 else 0) ∘ slotSwap i = _ from h1]
      refine .trans ?_ (congrArg _ (ih (afterCrossing s i) ((card_map _).trans h)))
      rw [subword]
      split_ifs <;> rfl
  exact List.map_injective_iff.2 (Fin.val_injective.prodMap Function.injective_id) (key s (by simp))

/-- If no strand is deleted, the word does not change. -/
theorem subword_univ (w : List (Fin (n - 1) × Bool)) : subword univ (card_fin n) w = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    have h : ∀ (s : Finset (Fin n)) (hs : s.card = n), subword s hs w = w := fun s hs => by
      obtain rfl : s = univ := eq_univ_of_card s (by simpa using hs)
      exact ih
    rw [subword, dif_pos ⟨mem_univ _, mem_univ _⟩]
    have h1 : univ.filter (· < (⟨i, by omega⟩ : Fin n)) = Iio ⟨i, by omega⟩ := by
      ext
      simp
    exact congrArg₂ List.cons
      (Prod.ext (Fin.ext ((congrArg card h1).trans (Fin.card_Iio _))) rfl) (h _ _)

/-! ### Signed numbers of crossings -/

/-- The exponent sum of a braid word. -/
theorem toAdd_exponentSum (w : List (Fin (n - 1) × Bool)) :
    (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))).toAdd =
      (w.map fun l => cond l.2 1 (-1)).sum := by
  induction w with
  | nil => exact congrArg _ ((congrArg _ (map_one _)).trans (map_one _))
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, toAdd_mul, ih]
    cases b <;> rfl

/-- A crossing of strands from two disjoint sets is one inside a set or one between the sets. -/
theorem ite_add_ite {A A' B B' : Prop} [Decidable A] [Decidable A'] [Decidable B] [Decidable B']
    (h : A → ¬ B) (h' : A' → ¬ B') (e x y z : ℤ) :
    (if (A ∨ B) ∧ (A' ∨ B') then e else 0) + (x + y + z) =
      (if A ∧ A' then e else 0) + x + ((if B ∧ B' then e else 0) + y) +
        ((if A ∧ B' ∨ B ∧ A' then e else 0) + z) := by
  by_cases a : A <;> by_cases a' : A' <;> by_cases b : B <;> by_cases b' : B' <;>
    simp_all <;> ring

/-- The crossings of the strands in two disjoint sets are those inside each of them and those
between them. -/
theorem sum_subword_union {s t : Finset (Fin n)} (hst : Disjoint s t) {k l : ℕ} (hs : s.card = k)
    (ht : t.card = l) (h : (s ∪ t).card = m) (w : List (Fin (n - 1) × Bool)) :
    ((subword (s ∪ t) h w).map fun l => cond l.2 1 (-1)).sum =
      ((subword s hs w).map fun l => cond l.2 1 (-1)).sum +
        ((subword t ht w).map fun l => cond l.2 1 (-1)).sum + crossingSum s t w := by
  induction w generalizing s t with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    have h1 : afterCrossing (s ∪ t) i = afterCrossing s i ∪ afterCrossing t i := map_union _ _
    have h2 : Disjoint (afterCrossing s i) (afterCrossing t i) := (disjoint_map _).2 hst
    have h3 := ih h2 ((card_map _).trans hs) ((card_map _).trans ht)
      (h1 ▸ (card_map _).trans h)
    have h4 : ∀ x, x ∈ s → x ∉ t := fun x hx => disjoint_left.1 hst hx
    have h5 := h4 ⟨i, by omega⟩
    have h6 := h4 ⟨i + 1, by omega⟩
    have h7 : ∀ (u : Finset (Fin n)) {k : ℕ} (hu : u.card = k),
        ((subword u hu ((i, b) :: w)).map fun l => cond l.2 (1 : ℤ) (-1)).sum =
          (if ⟨i, by omega⟩ ∈ u ∧ ⟨i + 1, by omega⟩ ∈ u then cond b 1 (-1) else 0) +
            ((subword (afterCrossing u i) ((card_map _).trans hu) w).map
              fun l => cond l.2 (1 : ℤ) (-1)).sum := by
      intro u k hu
      rw [subword]
      split_ifs <;> simp
    rw [h7, h7, h7, crossingSum]
    simp only [h1, mem_union, h3]
    exact ite_add_ite h5 h6 _ _ _ _

/-- Words of one braid have the same signed number of crossings between two disjoint sets of
strands. -/
theorem crossingSum_congr {s t : Finset (Fin n)} (hst : Disjoint s t)
    {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    crossingSum s t w = crossingSum s t w' := by
  have h1 (u : Finset (Fin n)) : ((subword u rfl w).map fun l => cond l.2 (1 : ℤ) (-1)).sum =
      ((subword u rfl w').map fun l => cond l.2 1 (-1)).sum := by
    rw [← toAdd_exponentSum, ← toAdd_exponentSum, mk_subword, mk_subword, hw]
  have h2 := sum_subword_union hst rfl rfl rfl w
  have h3 := sum_subword_union hst rfl rfl rfl w'
  rw [h1, h1, h1] at h2
  linarith

/-! ### Examples -/

/-- The two strands of the Hopf link cross twice: their linking number is one. -/
theorem crossingSum_hopf :
    crossingSum {0} {1} [((0 : Fin (2 - 1)), true), (0, true)] = 2 := by
  decide

/-- The braid word of the Borromean rings. -/
def borromean : List (Fin (3 - 1) × Bool) :=
  [(0, true), (1, false), (0, true), (1, false), (0, true), (1, false)]

/-- Two of the Borromean rings are not linked. -/
theorem crossingSum_borromean : crossingSum {0} {1} borromean = 0 := by
  decide

/-- Any two of the Borromean rings fall apart. -/
theorem subword_borromean :
    subword (m := 2) {0, 1} rfl borromean = [(0, true), (0, false)] ∧
      subword (m := 2) {1, 2} rfl borromean = [(0, true), (0, false)] ∧
      subword (m := 2) {0, 2} rfl borromean = [(0, false), (0, true)] := by
  decide

end Published2.Braid.StrandsSanity
