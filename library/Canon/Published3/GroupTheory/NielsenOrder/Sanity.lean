/-
Tests for Nielsen's order.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.TripleProduct
import Canon.Lemmas.Links3.GroupTheory.NielsenOrder
import Canon.Published3.GroupTheory.NielsenOrder

/-!
# Tests for Nielsen's order

It is a strict order in which exactly the inverse elements have the same place, and a well-order of the
pairs of inverse elements if the letters are well-ordered.  If no product of two of the elements `x`,
`y`, `z` comes before a factor, the word of `y` is not cancelled completely in the product `x y z`.
-/

namespace Published3.NielsenOrderSanity

open FreeGroup

/-! ### Small examples -/

/-- The order `a < a⁻¹ < b < b⁻¹ < …` of the letters. -/
def place (l : Fin 4 × Bool) : ℕ := 2 * l.1 + cond l.2 0 1

/-- Shorter elements come first. -/
theorem nielsenLT_shorter : NielsenLT place (.of 3) (.of 0 * .of 0) := by
  decide

/-- Of `b c⁻¹` and `a d⁻¹` the second comes first: of the halves `b`, `c` and `a`, `d` the smaller ones
are compared. -/
theorem nielsenLT_min : NielsenLT place (.of 0 * (.of 3)⁻¹) (.of 1 * (.of 2)⁻¹) ∧
    ¬ NielsenLT place (.of 1 * (.of 2)⁻¹) (.of 0 * (.of 3)⁻¹) := by
  decide

/-- If the smaller halves agree, the larger ones decide: `a b⁻¹` comes before `c a⁻¹`. -/
theorem nielsenLT_max : NielsenLT place (.of 0 * (.of 1)⁻¹) (.of 2 * (.of 0)⁻¹) := by
  decide

/-- The middle letter belongs to both halves: `a b a⁻¹` comes before `a c a⁻¹`. -/
theorem nielsenLT_middle :
    NielsenLT place (.of 0 * .of 1 * (.of 0)⁻¹) (.of 0 * .of 2 * (.of 0)⁻¹) := by
  decide

/-! ### Properties -/

variable {α β : Type*} [DecidableEq α] [LinearOrder β] {e : α × Bool → β}

/-- No element comes before itself. -/
theorem irrefl (w : FreeGroup α) : ¬ NielsenLT e w w := by
  simp [NielsenLT]

/-- Nielsen's order is transitive. -/
theorem trans {u v w : FreeGroup α} (h1 : NielsenLT e u v) (h2 : NielsenLT e v w) :
    NielsenLT e u w := by
  rcases h1 with h1 | ⟨n1, h1 | ⟨m1, h1⟩⟩ <;> rcases h2 with h2 | ⟨n2, h2 | ⟨m2, h2⟩⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h1.trans_eq n2)
  · exact Or.inl (h1.trans_eq n2)
  · exact Or.inl (n1.trans_lt h2)
  · exact Or.inr ⟨n1.trans n2, Or.inl (h1.trans h2)⟩
  · exact Or.inr ⟨n1.trans n2, Or.inl (h1.trans_eq m2)⟩
  · exact Or.inl (n1.trans_lt h2)
  · exact Or.inr ⟨n1.trans n2, Or.inl (m1.trans_lt h2)⟩
  · exact Or.inr ⟨n1.trans n2, Or.inr ⟨m1.trans m2, h1.trans h2⟩⟩

omit [LinearOrder β] in
/-- An element is determined by its length and the initial halves of its word and the inverse word. -/
theorem eq_of_initialHalf_eq (he : Function.Injective e) {v w : FreeGroup α} (hn : v.norm = w.norm)
    (h1 : initialHalf e v = initialHalf e w) (h2 : initialHalf e v⁻¹ = initialHalf e w⁻¹) :
    v = w := by
  rw [initialHalf, initialHalf, hn] at h1
  rw [initialHalf, initialHalf, norm_inv_eq, norm_inv_eq, hn, toWord_inv, toWord_inv] at h2
  replace h1 := List.map_injective_iff.2 he h1
  replace h2 := List.map_injective_iff.2 he h2
  have hv : v.toWord.length = w.norm := hn
  have hw : w.toWord.length = w.norm := rfl
  have hinj : Function.Injective fun l : α × Bool => (l.1, !l.2) := fun l m h => by
    simpa [Prod.ext_iff] using h
  rw [invRev, invRev, List.take_reverse, List.take_reverse, List.length_map, List.length_map, hv, hw,
    List.reverse_inj, ← List.map_drop, ← List.map_drop, (List.map_injective_iff.2 hinj).eq_iff] at h2
  have h3 := congrArg (List.take (w.norm - (w.norm + 1) / 2)) h1
  rw [List.take_take, List.take_take, min_eq_left (by omega)] at h3
  refine toWord_injective ?_
  rw [← List.take_append_drop (w.norm - (w.norm + 1) / 2) v.toWord, h2, h3, List.take_append_drop]

/-- Exactly the elements `v` and `v⁻¹` have the place of `v`. -/
theorem eq_or_eq_inv_iff (he : Function.Injective e) {v w : FreeGroup α} :
    w = v ∨ w = v⁻¹ ↔ ¬ NielsenLT e v w ∧ ¬ NielsenLT e w v := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨irrefl _, irrefl _⟩
    · rw [nielsenLT_inv_right, nielsenLT_inv_left]
      exact ⟨irrefl _, irrefl _⟩
  · rintro ⟨h1, h2⟩
    simp only [NielsenLT, not_or, not_and, not_lt] at h1 h2
    have hn := h2.1.antisymm h1.1
    have h3 := h1.2 hn
    have h4 := h2.2 hn.symm
    have hmin := h4.1.antisymm h3.1
    have hmax := (h4.2 hmin.symm).antisymm (h3.2 hmin)
    rcases le_total (initialHalf e v) (initialHalf e v⁻¹) with hv | hv <;>
      rcases le_total (initialHalf e w) (initialHalf e w⁻¹) with hw | hw <;>
      simp only [hv, hw, min_eq_left, min_eq_right, max_eq_left, max_eq_right] at hmin hmax
    · exact Or.inl (eq_of_initialHalf_eq he hn hmin hmax).symm
    · exact Or.inr (inv_eq_iff_eq_inv.1 (eq_of_initialHalf_eq he (by rwa [norm_inv_eq]) hmin
        (by rwa [inv_inv])).symm)
    · exact Or.inr (inv_eq_iff_eq_inv.1 (eq_of_initialHalf_eq he (by rwa [norm_inv_eq]) hmax
        (by rwa [inv_inv])).symm)
    · exact Or.inl (eq_of_initialHalf_eq he hn hmax hmin).symm

/-- There is no infinite descent if the letters are well-ordered. -/
theorem wellFounded [WellFoundedLT β] : WellFounded (NielsenLT (α := α) e) :=
  NielsenLT.wellFounded

/-- **Nielsen's argument.**  Let none of the products `x y` and `y z` come before one of its factors.
Then some letter of `y` is left in the product `x y z`. -/
theorem norm_lt (he : Function.Injective e) {x y z : FreeGroup α} (hy : y ≠ 1)
    (h1 : ¬ NielsenLT e (x * y) x) (h2 : ¬ NielsenLT e (x * y) y) (h3 : ¬ NielsenLT e (y * z) y)
    (h4 : ¬ NielsenLT e (y * z) z) : x.norm + z.norm < (x * y * z).norm + y.norm := by
  have le {v w : FreeGroup α} (h : ¬ NielsenLT e v w) : w.norm ≤ v.norm :=
    not_lt.1 fun hlt => h (Or.inl hlt)
  have h5 := le h1
  have h6 := le h4
  have h7 := (toWord_mul_eq x y).2.2.1
  have h8 := (toWord_mul_eq y z).2.2.1
  exact (overlap_add_lt_iff (by omega) (by omega)).1
    (overlap_add_lt_of_not_nielsenLT he hy h1 h2 h3 h4)

end Published3.NielsenOrderSanity
