import Canon.Skein.Hecke.RibbonCategory.Grading

namespace HeckeGradingSanity

open Homfly Homfly.LabelledFramedPoints YoungDiagram

/-- The diagram `(2, 1)`. -/
def twoOne : YoungDiagram := ofRowLens [2, 1] (by decide)

/-- The diagram `(1, 1, 1) = 1³`, one column of three cells. -/
def column3 : YoungDiagram := ofRowLens [1, 1, 1] (by decide)

/-- `(2, 1)` has three cells. -/
theorem card_twoOne : twoOne.cells.card = 3 := by decide

/-- `(2, 1)` has first row `2` and two rows. -/
theorem twoOne_rows : twoOne.rowLen 0 = 2 ∧ twoOne.colLen 0 = 2 := by
  refine ⟨rowLen_ofRowLens (w := [2, 1]) ⟨0, by decide⟩, ?_⟩
  rw [← length_rowLens]
  unfold twoOne
  rw [rowLens_ofRowLens_eq_self (by decide)]
  rfl

/-- `1³` has three rows. -/
theorem column3_rows : column3.colLen 0 = 3 := by
  rw [← length_rowLens]
  unfold column3
  rw [rowLens_ofRowLens_eq_self (by decide)]
  rfl

/-- `(2, 1) ∈ Γ_{3,2}`: at most two rows, each of length at most `2`. -/
theorem twoOne_mem : twoOne ∈ admissible 3 2 := by
  obtain ⟨h1, h2⟩ := twoOne_rows
  exact ⟨h1.le, by omega⟩

/-- `(2, 1) ∈ Γ⁰_{3,2}`: three cells, `3 ≡ 0 mod 3`. -/
theorem twoOne_mem_zero : twoOne ∈ admissibleZero 3 2 :=
  ⟨twoOne_mem, by rw [card_twoOne]; decide⟩

/-- `(2, 1) ∉ Γ⁰_{2,2}`: it has two rows, so it is not even in `Γ_{2,2}` (at most one row). -/
theorem twoOne_not_mem_zero_two : twoOne ∉ admissibleZero 2 2 := fun h => by
  have := h.1.2
  rw [twoOne_rows.2] at this
  omega

/-- Non-example (at most `N − 1` rows): the column `1³` is not in `Γ_{3,K}` for any `K`. -/
theorem column3_not_mem (K : ℕ) : column3 ∉ admissible 3 K := fun h => by
  have := h.2
  rw [column3_rows] at this
  omega

/-- The single box is in `Γ_{3,2}` but not in `Γ⁰_{3,2}`: one cell, `1 ≢ 0 mod 3`. -/
theorem box_not_mem_zero : box ∈ admissible 3 2 ∧ box ∉ admissibleZero 3 2 := by
  have hc : box.cells.card = 1 := rfl
  have hr : box.rowLen 0 = 1 := by
    rw [rowLen_eq_card]
    decide
  have hcol : box.colLen 0 = 1 := by
    rw [colLen_eq_card]
    decide
  refine ⟨⟨by omega, by omega⟩, fun h => ?_⟩
  have := h.2
  rw [hc] at this
  exact absurd this (by decide)

/-- The empty diagram lies in `Γ⁰_{N,K}` for `N > 0`. -/
theorem bot_mem_zero (N K : ℕ) (hN : 0 < N) : (⊥ : YoungDiagram) ∈ admissibleZero N K := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [rowLen_eq_card]
    simp [row]
  · rw [colLen_eq_card]
    simpa [col] using hN
  · simp

/-- The degree of a one-point object `⸣λ⸣` (sign `+1`) is `|λ|` modulo `N`. -/
theorem degree_single {N K : ℕ} (μ : YoungDiagram) (hμ : μ ∈ admissible N K) :
    (single μ hμ).degree = (μ.cells.card : ZMod N) := by
  let g : ℂ → ZMod N := fun _ => (((1 : ℤˣ) : ℤ) : ZMod N) * (μ.cells.card : ZMod N)
  change (∑ p : (single μ hμ).points, g p) = _
  rw [Finset.sum_coe_sort (single μ hμ).points g]
  change ∑ z ∈ ({0} : Finset ℂ), g z = _
  simp [g]

/-- The object `⸣(2, 1)⸣` of `H^{Γ_{3,2}}` has degree `0`: it is zero graded. Counting points
instead of cells would give `1`. -/
theorem degree_single_twoOne : (single twoOne twoOne_mem).degree = 0 := by
  rw [degree_single, card_twoOne]
  decide

/-- The object `⸣□⸣` of `H^{Γ_{3,2}}` has degree `1`, so it is not in the component of `0`. -/
theorem degree_single_box (h : box ∈ admissible 3 2) :
    (single box h).degree = 1 ∧ single box h ∉ component (0 : ZMod 3) := by
  have hc : box.cells.card = 1 := rfl
  refine ⟨by rw [degree_single, hc]; rfl, fun hm => ?_⟩
  change (single box h).degree = 0 at hm
  rw [degree_single, hc] at hm
  exact absurd hm (by decide)

/-- Two points `0` and `1/2` of the disc, both directed along `1`. -/
noncomputable def pairPoints : FramedPoints where
  points := {0, 1 / 2}
  norm_lt_one p hp := by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · simp
    · rw [Finset.mem_singleton.1 hp]
      norm_num
  direction _ := 1
  sign p := if (p : ℂ) = 0 then 1 else -1

/-- An object of `H^{Γ_{3,2}}` with two points labelled by the box: `0` with sign `+1` and `1/2`
with sign `−1`. -/
noncomputable def pairObject : LabelledFramedPoints 3 2 where
  toFramedPoints := pairPoints
  label _ := box
  label_mem _ := (box_not_mem_zero).1

/-- The pair of opposite signs has degree `0`: the count is signed. An unsigned count would give
`2`. -/
theorem degree_pairObject : pairObject.degree = 0 := by
  have hne : (0 : ℂ) ≠ 1 / 2 := by norm_num
  have hc : box.cells.card = 1 := rfl
  let g : ℂ → ZMod 3 := fun z => (((if z = 0 then 1 else -1 : ℤˣ) : ℤ) : ZMod 3) * (1 : ℕ)
  change (∑ p : pairPoints.points, g p) = 0
  rw [Finset.sum_coe_sort pairPoints.points g]
  change ∑ z ∈ ({0, 1 / 2} : Finset ℂ), g z = 0
  rw [Finset.sum_pair hne]
  simp only [g, if_neg hne.symm]
  decide

/-- The pair of opposite signs lies in the component of `0` and in no other component. -/
theorem pairObject_component (a : ZMod 3) : pairObject ∈ component a ↔ a = 0 := by
  change pairObject.degree = a ↔ a = 0
  rw [degree_pairObject, eq_comm]

end HeckeGradingSanity
