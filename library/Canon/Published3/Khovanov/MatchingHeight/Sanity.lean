/-
Tests for the heights of crossingless matchings.
-/
import Canon.Lemmas.TemperleyLieb.Count
import Canon.Published3.Khovanov.MatchingHeight
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# Tests for the heights of crossingless matchings

The heights of a matching are those of its Dyck path, the Dyck path determines the matching and
every Dyck path occurs.  The area is the sum of the lengths of the arcs; it is `n` for the matching
of neighbours and `n²` for the nested one, and it grows when two neighbouring arcs are replaced by
two nested ones.
-/

namespace Published3

namespace MatchingHeightSanity

open KhovanovArc

variable {n : ℕ}

/-- The matching of six points that joins `0` with `3`, `1` with `2` and `4` with `5`. -/
def nestedThenSingle : Matching 3 :=
  ⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (![3, 2, 1, 0, 5, 4] j), by decide⟩

/-- Example. The Dyck path of `(())()` has the heights `1, 2, 1, 0, 1, 0`. -/
theorem height_nestedThenSingle :
    (fun i => matchingHeight nestedThenSingle i) = ![1, 2, 1, 0, 1, 0] := by
  decide

/-- Value. The area under the Dyck path of `(())()` is `5`. -/
theorem area_nestedThenSingle : matchingArea nestedThenSingle = 5 := by
  decide

/-- The partners of different points are different. -/
theorem partner_injective (a : Matching n) : Function.Injective a.partner := fun x y h => by
  rw [← a.partner_partner x, h, a.partner_partner]

/-- Two arcs of a matching do not cross. -/
theorem not_cross (a : Matching n) {i j : Fin (2 * n)} (hij : i < j) (hj : j < a.partner i)
    (h : a.partner i < a.partner j) : False := by
  refine a.2.2.2 (Sum.inr (a.partner j)) (Sum.inr (a.partner i)) ?_ ?_ ?_
  all_goals
    simp only [a.apply_inr, a.partner_partner, TemperleyLiebB.boundaryPos, Fin.lt_def] at *
    omega

/-- The first `k` letters of a word that are equal to `x`. -/
theorem count_take_ofFn {α : Type*} [DecidableEq α] {m : ℕ} (f : Fin m → α) (x : α) (k : ℕ) :
    ((List.ofFn f).take k).count x =
      (Finset.univ.filter fun j : Fin m => (j : ℕ) < k ∧ f j = x).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < m
    · have e : (Finset.univ.filter fun j : Fin m => (j : ℕ) < k + 1 ∧ f j = x) =
          (Finset.univ.filter fun j : Fin m => (j : ℕ) < k ∧ f j = x) ∪
            (if f ⟨k, hk⟩ = x then {⟨k, hk⟩} else ∅) := by
        ext j
        rcases eq_or_ne j ⟨k, hk⟩ with rfl | hj
        · split_ifs with h <;> simp [h]
        · have hj' : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          have : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, this, iff_self_or]
          split_ifs with h <;> simp [hj]
      rw [List.take_add_one, List.count_append, ih, e, Finset.card_union_of_disjoint]
      · congr 1
        split_ifs with h <;> simp [hk, h]
      · split_ifs with h <;> simp
    · have e : (Finset.univ.filter fun j : Fin m => (j : ℕ) < k + 1 ∧ f j = x) =
          Finset.univ.filter fun j : Fin m => (j : ℕ) < k ∧ f j = x := by
        refine Finset.filter_congr fun j _ => ?_
        have := j.2
        have : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
        rw [this]
      rw [e, ← ih, List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]

/-- The steps of the path of a matching: up at the left end of an arc, down at its right end. -/
def step (a : Matching n) (i : Fin (2 * n)) : DyckStep :=
  if i < a.partner i then DyckStep.U else DyckStep.D

theorem step_eq_U (a : Matching n) (i : Fin (2 * n)) :
    step a i = DyckStep.U ↔ i < a.partner i := by
  unfold step
  split_ifs with h <;> simp [h]

theorem step_eq_D (a : Matching n) (i : Fin (2 * n)) :
    step a i = DyckStep.D ↔ a.partner i < i := by
  unfold step
  have := a.partner_ne i
  split_ifs with h
  · simp [h.le]
  · simpa using lt_of_le_of_ne (not_lt.1 h) this

/-- Every step down among the first `k` steps comes with a step up before it, and the arcs over the
gap account for the other steps up. -/
theorem card_up (a : Matching n) (k : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * n) => (j : ℕ) < k ∧ step a j = DyckStep.U).card =
      (Finset.univ.filter fun j : Fin (2 * n) => (j : ℕ) < k ∧ k ≤ (a.partner j : ℕ)).card +
        (Finset.univ.filter fun j : Fin (2 * n) => (j : ℕ) < k ∧ step a j = DyckStep.D).card := by
  rw [← Finset.card_image_of_injective (Finset.univ.filter fun j : Fin (2 * n) =>
    (j : ℕ) < k ∧ step a j = DyckStep.D) (partner_injective a), ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [step_eq_U, step_eq_D, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.lt_def]
    constructor
    · rintro ⟨h, h'⟩
      by_cases hk : k ≤ (a.partner j : ℕ)
      · exact Or.inl ⟨h, hk⟩
      · exact Or.inr ⟨a.partner j, ⟨by omega, by rwa [a.partner_partner]⟩, a.partner_partner j⟩
    · rintro (⟨h, h'⟩ | ⟨i, ⟨h, h'⟩, rfl⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨by omega, by rwa [a.partner_partner]⟩
  · refine Finset.disjoint_left.2 fun j hj hj' => ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    obtain ⟨i, ⟨h, -⟩, rfl⟩ := hj'
    rw [a.partner_partner] at hj
    omega

/-- The Dyck path of a matching. -/
def dyckWord (a : Matching n) : DyckWord where
  toList := List.ofFn (step a)
  count_U_eq_count_D := by
    have h := fun x => count_take_ofFn (step a) x (2 * n)
    rw [List.take_of_length_le (by simp)] at h
    rw [h, h, card_up, Nat.add_eq_right, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ hj => absurd (a.partner j).2 (by omega)
  count_D_le_count_U k := by
    rw [count_take_ofFn, count_take_ofFn, card_up]
    exact Nat.le_add_left _ _

/-- Property. The height after a point is the height of the Dyck path there: the number of steps up
minus the number of steps down so far. -/
theorem height_eq (a : Matching n) (i : Fin (2 * n)) :
    matchingHeight a i + ((dyckWord a).toList.take (i + 1)).count DyckStep.D =
      ((dyckWord a).toList.take (i + 1)).count DyckStep.U := by
  rw [dyckWord, count_take_ofFn, count_take_ofFn, card_up, matchingHeight]
  simp only [Fin.le_def, Fin.lt_def, Nat.lt_succ_iff, Nat.succ_le_iff]

/-- Property. The arc that starts at `i` ends at the first point at which the height is lower than
the height after `i`. -/
theorem height_partner (a : Matching n) {i : Fin (2 * n)} (hi : i < a.partner i) :
    matchingHeight a (a.partner i) < matchingHeight a i ∧
      ∀ k, i ≤ k → k < a.partner i → matchingHeight a i ≤ matchingHeight a k := by
  refine ⟨Finset.card_lt_card ?_, fun k hik hk => Finset.card_le_card fun j hj => ?_⟩
  · refine Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨le_of_not_gt fun h => not_cross a h (lt_of_le_of_ne hj.1 fun e => ?_) hj.2,
        hi.trans hj.2⟩
      subst e
      rw [a.partner_partner] at hj
      exact lt_asymm hi hj.2
    · simpa using hi
    · simp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨hj.1.trans hik, ?_⟩
    rcases eq_or_lt_of_le hj.1 with rfl | h
    · exact hk
    · refine lt_of_lt_of_le hk (le_of_not_gt fun h' => not_cross a h hj.2 h')

/-- Property. The Dyck path determines the matching, and every Dyck path of `2 n` steps is that of a
matching of `2 n` points. -/
theorem dyckWord_bijective : Function.Bijective fun a : Matching n =>
    (⟨dyckWord a, by
      have := (dyckWord a).two_mul_semilength_eq_length
      simp only [dyckWord, List.length_ofFn] at this ⊢
      omega⟩ : {w : DyckWord // w.semilength = n}) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b h
    have hs : step a = step b := List.ofFn_injective (congrArg (fun w => w.1.toList) h)
    have hh : matchingHeight a = matchingHeight b := funext fun i => by
      have ha := height_eq a i
      have hb := height_eq b i
      simp only [dyckWord, hs] at ha hb
      omega
    have key : ∀ {a b : Matching n}, step a = step b → matchingHeight a = matchingHeight b →
        ∀ i, i < a.partner i → a.partner i ≤ b.partner i := by
      intro a b hs hh i hi
      have hi' : i < b.partner i := (step_eq_U b i).1 (hs ▸ (step_eq_U a i).2 hi)
      refine le_of_not_gt fun h => ?_
      have h₁ := (height_partner a hi).2 (b.partner i) hi'.le h
      have h₂ := (height_partner b hi').1
      rw [hh] at h₁
      exact absurd h₂ (not_lt.2 h₁)
    have key' : ∀ i, i < a.partner i → a.partner i = b.partner i := fun i hi =>
      le_antisymm (key hs hh i hi) (key hs.symm hh.symm i
        ((step_eq_U b i).1 (hs ▸ (step_eq_U a i).2 hi)))
    have hp : ∀ i, a.partner i = b.partner i := fun i => by
      rcases lt_or_gt_of_ne (a.partner_ne i) with h | h
      · have := key' (a.partner i) (by rwa [a.partner_partner])
        rw [a.partner_partner] at this
        rw [this, b.partner_partner, ← this]
      · exact key' i h
    refine Subtype.ext (funext fun x => ?_)
    rcases x with i | i
    · exact i.elim0
    · rw [a.apply_inr, b.apply_inr, hp]
  · rw [DyckWord.card_dyckWord_semilength_eq_catalan]
    have := TemperleyLiebB.card_diagram 0 (2 * n)
    rw [zero_add, if_pos (even_two_mul n), Nat.mul_div_cancel_left n two_pos] at this
    exact this

/-- The area as a sum over all points; at the right end of an arc the difference is cut off at
zero. -/
theorem area_eq_sum (a : Matching n) : matchingArea a = ∑ j, ((a.partner j : ℕ) - j) := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Finset.univ) (t := Finset.univ) fun i j : Fin (2 * n) => j ≤ i ∧ i < a.partner j
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Fin.card_Ico]
  congr 1
  ext i
  simp [Finset.bipartiteBelow]

/-- Property. The area is the sum of the lengths of the arcs. -/
theorem area_eq_sum_length (a : Matching n) :
    matchingArea a = ∑ j with j < a.partner j, ((a.partner j : ℕ) - j) :=
  (area_eq_sum a).trans (Finset.sum_filter_of_ne fun j _ hj => by rw [Fin.lt_def]; omega).symm

/-- The height of the path after `k` steps. -/
def pathHeight (a : Matching n) (k : ℕ) : ℕ :=
  ((dyckWord a).toList.take k).count DyckStep.U - ((dyckWord a).toList.take k).count DyckStep.D

/-- Property. The area is that of the region under the path, which consists of a trapezium of width
one under every step. -/
theorem two_mul_area (a : Matching n) :
    2 * matchingArea a = ∑ k ∈ Finset.range (2 * n), (pathHeight a k + pathHeight a (k + 1)) := by
  have h₁ : matchingArea a = ∑ k ∈ Finset.range (2 * n), pathHeight a (k + 1) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := height_eq a i
    unfold pathHeight
    omega
  have h₂ : pathHeight a (2 * n) = 0 := by
    have h := (dyckWord a).count_U_eq_count_D
    rw [pathHeight, List.take_of_length_le (by simp [dyckWord]), h, Nat.sub_self]
  have h₃ := Finset.sum_range_succ (pathHeight a) (2 * n)
  rw [Finset.sum_range_succ', h₂, ← h₁] at h₃
  have h₄ : pathHeight a 0 = 0 := by simp [pathHeight]
  rw [Finset.sum_add_distrib, ← h₁]
  omega

/-- A matching of `2 n` points has `n` arcs. -/
theorem card_left_ends (a : Matching n) :
    (Finset.univ.filter fun j => j < a.partner j).card = n := by
  have h₁ := (dyckWord a).two_mul_semilength_eq_length
  have h₂ := count_take_ofFn (step a) DyckStep.U (2 * n)
  rw [List.take_of_length_le (by simp)] at h₂
  simp only [DyckWord.semilength, dyckWord, List.length_ofFn, h₂, step_eq_U] at h₁
  simp only [Fin.is_lt, true_and] at h₁
  omega

/-- Value. If all arcs join neighbours, the area is `n`. -/
theorem area_of_neighbours {a : Matching n}
    (h : ∀ i, i < a.partner i → (a.partner i : ℕ) = i + 1) : matchingArea a = n := by
  refine (area_eq_sum_length a).trans (Eq.trans ?_ (card_left_ends a))
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := h j (Finset.mem_filter.1 hj).2
  omega

/-- Value. If all arcs are nested, the area is `n²`. -/
theorem area_of_nested {a : Matching n} (h : ∀ i, a.partner i = i.rev) :
    matchingArea a = n ^ 2 := by
  have e : matchingArea a = ∑ j ∈ Finset.range (2 * n), (2 * n - 1 - j - j) := by
    rw [area_eq_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h, Fin.val_rev]
    omega
  rw [e]
  clear e h a
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : ∀ j, 2 * (n + 1) - 1 - (j + 1) - (j + 1) = 2 * n - 1 - j - j := fun j => by omega
    rw [show Finset.range (2 * (n + 1)) = Finset.range (2 * n + 1 + 1) from rfl,
      Finset.sum_range_succ', Finset.sum_congr rfl fun j _ => e j, Finset.sum_range_succ, ih,
      show 2 * n - 1 - 2 * n - 2 * n = 0 by omega,
      show 2 * (n + 1) - 1 - 0 - 0 = 2 * n + 1 by omega]
    ring

/-- Property. The area grows along the arrows of the partial order of the matchings: if two arcs
`ij` and `kl` side by side are replaced by the nested arcs `il` and `jk`. -/
theorem area_of_arrow {a b : Matching n} {i j k l : Fin (2 * n)} (hij : i < j) (hjk : j < k)
    (hkl : k < l) (ha : a.partner i = j) (ha' : a.partner k = l) (hb : b.partner i = l)
    (hb' : b.partner j = k) (h : ∀ x, x ≠ i → x ≠ j → x ≠ k → x ≠ l → a.partner x = b.partner x) :
    matchingArea b = matchingArea a + 2 * (k - j) := by
  have ha₁ : a.partner j = i := by rw [← ha, a.partner_partner]
  have ha₂ : a.partner l = k := by rw [← ha', a.partner_partner]
  have hb₁ : b.partner l = i := by rw [← hb, b.partner_partner]
  have hb₂ : b.partner k = j := by rw [← hb', b.partner_partner]
  have h₁ : ∀ c : Matching n, matchingArea c = ((c.partner i : ℕ) - i) + ((c.partner j : ℕ) - j) +
      ((c.partner k : ℕ) - k) + ((c.partner l : ℕ) - l) +
        ∑ x ∈ ({i, j, k, l} : Finset (Fin (2 * n)))ᶜ, ((c.partner x : ℕ) - x) := fun c => by
    rw [area_eq_sum, ← Finset.sum_add_sum_compl {i, j, k, l}]
    rw [Finset.sum_insert (by simp [hij.ne, (hij.trans hjk).ne, (hij.trans (hjk.trans hkl)).ne]),
      Finset.sum_insert (by simp [hjk.ne, (hjk.trans hkl).ne]),
      Finset.sum_insert (by simp [hkl.ne]), Finset.sum_singleton]
    ring
  have h₂ : ∑ x ∈ ({i, j, k, l} : Finset (Fin (2 * n)))ᶜ, ((b.partner x : ℕ) - x) =
      ∑ x ∈ ({i, j, k, l} : Finset (Fin (2 * n)))ᶜ, ((a.partner x : ℕ) - x) :=
    Finset.sum_congr rfl fun x hx => by
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [h x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2]
  rw [h₁ a, h₁ b, h₂, ha, ha', ha₁, ha₂, hb, hb', hb₁, hb₂]
  simp only [Fin.lt_def] at hij hjk hkl
  omega

end MatchingHeightSanity

end Published3
