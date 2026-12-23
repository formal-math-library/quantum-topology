import Canon.Lemmas.Khovanov.ArcAlgebra.CentreCircles
import Canon.Lemmas.Links3.Khovanov.SmallTangles
import Canon.Published3.Khovanov.ParentArc

/-!
# Tests for the parent of an arc

Each arc that lies under another one has exactly one parent, and two arcs are a parent and a child
exactly when their end points can be reconnected as in the definition of the graph of a matching.
-/

namespace Published3.Khovanov.ParentArcSanity

open KhovanovArc SmallTangles

variable {n : ℕ} (a : Matching n)

/-- Two arcs do not cross. -/
theorem not_cross (i j : Fin (2 * n)) :
    j.val ≤ i ∨ (a.partner i).val ≤ j ∨ (a.partner j).val ≤ a.partner i := by
  by_contra! h
  exact a.toCrossingless.noncrossing i j h.1 h.2.1 h.2.2

/-- The end points of a parent and its child cut the line into pieces such that every other arc has
both ends in the same piece, the first and the last piece being counted as one. -/
theorem region {i j : Fin (2 * n)} (h : IsParentArc a i j) (k : Fin (2 * n)) (hi : k ≠ i)
    (hj : k ≠ j) (hi' : k ≠ a.partner i) (hj' : k ≠ a.partner j) :
    ((k < i ∨ a.partner i < k) ∧ (a.partner k < i ∨ a.partner i < a.partner k)) ∨
    ((i < k ∧ k < j) ∧ i < a.partner k ∧ a.partner k < j) ∨
    ((j < k ∧ k < a.partner j) ∧ j < a.partner k ∧ a.partner k < a.partner j) ∨
    ((a.partner j < k ∧ k < a.partner i) ∧ a.partner j < a.partner k ∧
      a.partner k < a.partner i) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have e : ∀ {x y}, a.partner x = a.partner y → x = y := fun {x y} h => by
    rw [← a.partner_partner x, h, a.partner_partner]
  have n1 : a.partner k ≠ i := fun h => hi' (by rw [← h, a.partner_partner])
  have n2 : a.partner k ≠ j := fun h => hj' (by rw [← h, a.partner_partner])
  have n3 : a.partner k ≠ a.partner i := fun h => hi (e h)
  have n4 : a.partner k ≠ a.partner j := fun h => hj (e h)
  have c1 := not_cross a i k
  have c2 := not_cross a k i
  have c3 := not_cross a i (a.partner k)
  have c4 := not_cross a (a.partner k) i
  have d1 := not_cross a j k
  have d2 := not_cross a k j
  have d3 := not_cross a j (a.partner k)
  have d4 := not_cross a (a.partner k) j
  have f1 := h4 k
  have f2 := h4 (a.partner k)
  simp only [IsAround, a.partner_partner, Fin.lt_def, Fin.ext_iff, ne_eq] at *
  generalize a.partner k = k' at *
  generalize a.partner i = i' at *
  generalize a.partner j = j' at *
  clear h4 e
  rcases lt_or_gt_of_ne hi with h | h
  · left; clear d1 d2 d3 d4 f1 f2 c1 c3 c4; omega
  rcases lt_or_gt_of_ne hi' with h' | h'
  swap
  · left; clear d1 d2 d3 d4 f1 f2 c1 c2 c4; omega
  right
  have g1 : i.val < k' := by clear d1 d2 d3 d4 f1 f2 c1 c3 c2; omega
  have g2 : k'.val < i' := by clear d1 d2 d3 d4 f1 f2 c4 c3 c2; omega
  clear c1 c2 c3 c4
  rcases lt_or_gt_of_ne hj with h'' | h''
  · left; clear d1 d3 d4 f2; omega
  right
  rcases lt_or_gt_of_ne hj' with h''' | h'''
  · left; clear d2 d3 f1 f2; omega
  · right; clear d1 d2 d4 f1; omega

/-- The graph of the source: two nested arcs of `a` are a parent and a child exactly when there is
a crossingless matching that has the pairs `(i, j)` and `(a j, a i)` in place of `(i, a i)` and
`(j, a j)`, and otherwise the arcs of `a`. -/
theorem isParentArc_iff_exists_exchange (i j : Fin (2 * n)) :
    IsParentArc a i j ↔ i < j ∧ j < a.partner j ∧ a.partner j < a.partner i ∧
      ∃ b : Matching n, b.partner i = j ∧ b.partner (a.partner j) = a.partner i ∧
        ∀ k, k ≠ i → k ≠ j → k ≠ a.partner i → k ≠ a.partner j → b.partner k = a.partner k := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h.1
    refine ⟨h1, h2, h3, ?_⟩
    let τ := Equiv.swap i (a.partner j)
    let b : Fin (2 * n) → Fin (2 * n) := fun k => τ (a.partner (τ k))
    have e1 : b i = j := by
      simp only [b, τ]
      rw [Equiv.swap_apply_left, a.partner_partner, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne]
    have e2 : b (a.partner j) = a.partner i := by
      simp only [b, τ]
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (h1.trans (h2.trans h3)).ne' h3.ne']
    have e3 : ∀ k, b (b k) = k := fun k => by simp [b, τ, a.partner_partner]
    have e4 : ∀ k, k ≠ i → k ≠ j → k ≠ a.partner i → k ≠ a.partner j → b k = a.partner k :=
      fun k hi hj hi' hj' => by
        simp only [b, τ]
        rw [Equiv.swap_apply_of_ne_of_ne hi hj', Equiv.swap_apply_of_ne_of_ne]
        · exact fun h => hi' (by rw [← h, a.partner_partner])
        · exact fun h => hj (by rw [← a.partner_partner k, h, a.partner_partner])
    have key : ∀ k, (k = i ∧ b k = j) ∨ (k = j ∧ b k = i) ∨ (k = a.partner i ∧ b k = a.partner j) ∨
        (k = a.partner j ∧ b k = a.partner i) ∨ (k ≠ i ∧ k ≠ j ∧ k ≠ a.partner i ∧
          k ≠ a.partner j ∧ b k = a.partner k) := fun k => by
      by_cases hi : k = i
      · exact Or.inl ⟨hi, hi ▸ e1⟩
      by_cases hj : k = j
      · exact Or.inr (Or.inl ⟨hj, by rw [hj, ← e1, e3]⟩)
      by_cases hi' : k = a.partner i
      · exact Or.inr (Or.inr (Or.inl ⟨hi', by rw [hi', ← e2, e3]⟩))
      by_cases hj' : k = a.partner j
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hj', by rw [hj', e2]⟩)))
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, hj, hi', hj', e4 k hi hj hi' hj'⟩)))
    exact ⟨Matching.ofCrossingless
      { pair := b
        involutive := e3
        pair_ne := fun k h => a.partner_ne (τ k) (by
          rw [← τ.apply_eq_iff_eq, Equiv.swap_apply_self]; exact h)
        noncrossing := fun x y hxy hy hby => by
          have hc := not_cross a x y
          rcases key x with ⟨x0, x5⟩ | ⟨x0, x5⟩ | ⟨x0, x5⟩ | ⟨x0, x5⟩ | ⟨x1, x2, x3, x4, x5⟩ <;>
          rcases key y with ⟨y0, y5⟩ | ⟨y0, y5⟩ | ⟨y0, y5⟩ | ⟨y0, y5⟩ | ⟨y1, y2, y3, y4, y5⟩ <;>
          rw [x5] at hy hby <;> rw [y5] at hby
          all_goals try have rx := region a h x x1 x2 x3 x4
          all_goals try have ry := region a h y y1 y2 y3 y4
          all_goals simp only [Fin.lt_def, Fin.ext_iff] at *
          all_goals omega }, e1, e2, e4⟩
  · rintro ⟨h1, h2, h3, b, h4, h5, h6⟩
    refine ⟨⟨h1, h2, h3⟩, fun k ⟨⟨k1, k2, k3⟩, k4, k5, k6⟩ => ?_⟩
    have hc := not_cross b i k
    rw [h4, h6 k k1.ne' k4.ne (k2.trans k3).ne (k4.trans k5).ne] at hc
    simp only [Fin.lt_def] at *
    omega

/-- An arc that lies under another arc has exactly one parent, so the arcs form a forest. -/
theorem existsUnique_isParentArc {j : Fin (2 * n)} (h : ∃ i, IsAround a i j) :
    ∃! i, IsParentArc a i j := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => IsAround a i j) id
    (h.imp fun i hi => by simpa using hi)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hi hmax
  have hp : IsParentArc a i j := ⟨hi, fun k hk => (hmax k hk.2).not_gt hk.1.1⟩
  have key : ∀ {i i'}, IsParentArc a i j → IsParentArc a i' j → ¬i < i' := fun {i i'} h h' hlt => by
    refine h.2 i' ⟨?_, h'.1⟩
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
    obtain ⟨⟨h1', h2', h3'⟩, -⟩ := h'
    have hc := not_cross a i i'
    have hne : a.partner i' ≠ a.partner i := fun e =>
      hlt.ne (by rw [← a.partner_partner i, ← e, a.partner_partner])
    simp only [IsAround, Fin.lt_def, ne_eq, Fin.ext_iff] at *
    omega
  exact ⟨i, hp, fun i' h' => le_antisymm (not_lt.1 (key hp h')) (not_lt.1 (key h' hp))⟩

/-- The outer one of two nested arcs is the parent of the inner one. -/
theorem isParentArc_nest : IsParentArc nestMatching 0 1 := by
  unfold IsParentArc IsAround
  decide

/-- Arcs side by side are no parents. -/
theorem not_isParentArc_side (i j : Fin (2 * 2)) : ¬IsParentArc sideMatching i j := by
  revert i j
  unfold IsParentArc IsAround
  decide

/-- Of three nested arcs the outermost one is the parent of the middle one only. -/
theorem isParentArc_rainbow (j : Fin (2 * 3)) : IsParentArc rainbowMatching 0 j ↔ j = 1 := by
  revert j
  unfold IsParentArc IsAround
  decide

end Published3.Khovanov.ParentArcSanity
