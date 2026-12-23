import Canon.TangleGeneral.Values.Proofs.Exchange.Members.ExchangeLayout

/-!
# The admissible parts of the two members

A member of the exchange is the sheet of the layout with constant parameter.  Its admissible parts
used by the exchange principle follow from the criterion: each cut lies only over rows where it
may be used.

## Main definitions

* `TangleGeneral.Values.memberSheet`: the sheet of a member.

## Main results

* `TangleGeneral.Values.isCutAt_tripleMap`: the condition on a cut, by vertices.
* `TangleGeneral.Values.isPiece_memberSheet_whole`, `_after`, `_column`, `_middle_one`,
  `_middle_neg_one`, `_before_one`, `_before_neg_one`: the parts of the members.
-/

open CategoryTheory Simplicial Set CobordismGeneral.Generation CobordismGeneral.Exchange
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-- The rows and the strips of the last time over which a cut may be used, by their vertices. -/
theorem isCutAt_tripleMap {a b e : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {g : ⦋b⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌} {s : ℝ}
    {n : ℕ}
    (h : (∀ w, 3 ≤ (g.toOrderHom w : ℕ)) ∨
      ((s = 1 ∧ n = 2 ∨ s = -1 ∧ n = 1) ∧ ∀ w, 1 ≤ (g.toOrderHom w : ℕ)) ∨
      (s = 1 ∧ n = 1 ∨ s = -1 ∧ n = 2) ∧
        ((∀ w, (g.toOrderHom w : ℕ) ≤ 1) ∨ (∀ w, 2 ≤ (g.toOrderHom w : ℕ)) ∨
          (∀ w, (g.toOrderHom w : ℕ) ∈ Icc 1 2) ∧
            ((s = 1 ∧ ∀ u, 1 ≤ (k.toOrderHom u : ℕ)) ∨
              s = -1 ∧ ∀ u, (k.toOrderHom u : ℕ) = 0))) :
    IsCutAt (j := 0) s n fun r ↦ (tripleMap f g k r).toOrderHom :=
  h

variable {Z : Local.Diagram 3}

/-- **The sheet of a member**: the layout with constant parameter `ε`. -/
abbrev memberSheet (τ : ModelTheory Z) (ε : ℝ) (hε : |ε| ≤ 1) : Sheet (tripleCells Z) 3 3 1 :=
  (exchangeLayout (fun _ : ℝ ↦ ε) contDiff_const fun _ ↦ hε).toSheet τ 0

variable {τ : ModelTheory Z} (hτ : τ.AllowsSheared) {ε : ℝ} (hε : |ε| ≤ 1)

include hτ

/-- The three rows between the ends of the first direction. -/
theorem isPiece_memberSheet_whole (h : ε = 1 ∨ ε = -1) :
    (memberSheet τ ε hε).IsPiece (between (m := 3) 0 3) (𝟙 ⦋3⦌) (𝟙 ⦋1⦌) := by
  refine isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ h) fun v hv ↦ absurd hv ?_
  exact (show ∀ v : Fin 2, ¬(1 ≤ ((between (m := 3) 0 3).toOrderHom v : ℕ) ∧
    ((between (m := 3) 0 3).toOrderHom v : ℕ) ≤ 2) by decide) v

/-- The last row over all vertices of the first direction. -/
theorem isPiece_memberSheet_after (h : ε = 1 ∨ ε = -1) :
    (memberSheet τ ε hε).IsPiece (𝟙 ⦋3⦌) (between (m := 3) 2 3) (𝟙 ⦋1⦌) := by
  refine isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ h) fun v hv _ ↦ isCutAt_tripleMap ?_
  rcases h with rfl | rfl <;> fin_cases v <;> simp at hv
  exacts [Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl (by decide))⟩),
    Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩), Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩),
    Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inl (by decide))⟩)]

/-- A column of the middle row over all vertices of the first direction. -/
theorem isPiece_memberSheet_column (h : ε = 1 ∨ ε = -1) {v : Fin 4} (hv : v = 1 ∨ v = 2) :
    (memberSheet τ ε hε).IsPiece (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋3⦌ v) (𝟙 ⦋1⦌) := by
  refine isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ h) fun u hu _ ↦ isCutAt_tripleMap ?_
  rcases h with rfl | rfl <;> rcases hv with rfl | rfl <;> fin_cases u <;> simp at hu
  all_goals first
    | exact Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)
    | exact Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩)
    | exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (by decide)⟩)
    | exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl (by decide))⟩)
    | exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl (by decide)⟩)
    | exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inl (by decide))⟩)

omit hε in
/-- The middle row of the member at `1`: the handle, and all vertices over the upper strip. -/
theorem isPiece_memberSheet_middle_one (hε : |(1 : ℝ)| ≤ 1) :
    (memberSheet τ 1 hε).IsPiece (SimplexCategory.δ (1 : Fin 4)) (between (m := 3) 1 2) (𝟙 ⦋1⦌) ∧
      (memberSheet τ 1 hε).IsPiece (𝟙 ⦋3⦌) (between (m := 3) 1 2)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
  refine ⟨isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ Or.inl rfl) fun v hv _ ↦
      isCutAt_tripleMap ?_,
    isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ Or.inl rfl) fun v hv _ ↦
      isCutAt_tripleMap ?_⟩ <;>
    rw [Set.mem_Icc] at hv <;> fin_cases v <;> first | (exact absurd hv (by decide)) | skip
  exacts [Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩),
    Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨by decide, Or.inl ⟨rfl, by decide⟩⟩)⟩),
    Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩)]

omit hε in
/-- The middle row of the member at `-1`: the handle, and all vertices over the lower strip. -/
theorem isPiece_memberSheet_middle_neg_one (hε : |(-1 : ℝ)| ≤ 1) :
    (memberSheet τ (-1) hε).IsPiece (SimplexCategory.δ (2 : Fin 4)) (between (m := 3) 1 2)
        (𝟙 ⦋1⦌) ∧
      (memberSheet τ (-1) hε).IsPiece (𝟙 ⦋3⦌) (between (m := 3) 1 2)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
  refine ⟨isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun v hv _ ↦
      isCutAt_tripleMap ?_,
    isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun v hv _ ↦
      isCutAt_tripleMap ?_⟩ <;>
    rw [Set.mem_Icc] at hv <;> fin_cases v <;> first | (exact absurd hv (by decide)) | skip
  exacts [Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩),
    Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩),
    Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨by decide, Or.inr ⟨rfl, by decide⟩⟩)⟩)]

omit hε in
/-- The first row of the member at `1` over the first cut. -/
theorem isPiece_memberSheet_before_one (hε : |(1 : ℝ)| ≤ 1) :
    (memberSheet τ 1 hε).IsPiece (SimplexCategory.δ (2 : Fin 4)) (between (m := 3) 0 1)
      (𝟙 ⦋1⦌) := by
  refine isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ Or.inl rfl) fun v hv _ ↦
    isCutAt_tripleMap ?_
  rw [Set.mem_Icc] at hv
  fin_cases v <;> first | (exact absurd hv (by decide)) | skip
  exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl (by decide)⟩)

omit hε in
/-- The first row of the member at `-1` over the second cut. -/
theorem isPiece_memberSheet_before_neg_one (hε : |(-1 : ℝ)| ≤ 1) :
    (memberSheet τ (-1) hε).IsPiece (SimplexCategory.δ (1 : Fin 4)) (between (m := 3) 0 1)
      (𝟙 ⦋1⦌) := by
  refine isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun v hv _ ↦
    isCutAt_tripleMap ?_
  rw [Set.mem_Icc] at hv
  fin_cases v <;> first | (exact absurd hv (by decide)) | skip
  exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl (by decide)⟩)

end TangleGeneral.Values
