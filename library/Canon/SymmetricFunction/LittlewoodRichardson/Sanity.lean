/-
Tests for Littlewood–Richardson coefficients.
-/
import Canon.Lemmas.TopologicalVertex.SkewExpansion
import Canon.SymmetricFunction.LittlewoodRichardson
import Canon.SymmetricFunction.Schur.Sanity

/-!
# Tests for Littlewood–Richardson coefficients

* they expand a product of Schur functions, and nothing else does;
* symmetry in the factors and the rule for the empty diagram;
* the square of a box is a row plus a column, and contains nothing of other shapes;
* the square of the hook with rows `2, 1` contains the staircase with rows `3, 2, 1` twice;
* they expand a skew Schur function, `s_(μ/η) = ∑ c^μ_(ηα) s_α`, and respect the size.
-/

namespace SymmetricFunction.LRSanity

open MvPolynomial YoungDiagram SymmetricFunction.Sanity

/-- Any expansion of a product of two Schur functions has these coefficients. -/
theorem lrCoeff_unique {α β : YoungDiagram} {c : YoungDiagram →₀ ℤ}
    (h : schur ℤ α * schur ℤ β = Finsupp.linearCombination ℤ (schur ℤ) c) (γ : YoungDiagram) :
    lrCoeff α β γ = c γ := by
  have hb : schur ℤ = ⇑(schurBasis ℤ) := funext fun μ => (schurBasis_apply ℤ μ).symm
  rw [lrCoeff, h, hb, Module.Basis.repr_linearCombination]

/-- The coefficients expand the product. -/
theorem exists_expansion (α β : YoungDiagram) :
    ∃ c : YoungDiagram →₀ ℤ, (∀ γ, c γ = lrCoeff α β γ) ∧
      Finsupp.linearCombination ℤ (schur ℤ) c = schur ℤ α * schur ℤ β := by
  refine ⟨(schurBasis ℤ).repr (schur ℤ α * schur ℤ β), fun γ => rfl, ?_⟩
  have hb : schur ℤ = ⇑(schurBasis ℤ) := funext fun μ => (schurBasis_apply ℤ μ).symm
  conv_lhs => arg 1; rw [hb]
  exact Module.Basis.linearCombination_repr _ _

/-- The coefficients are symmetric in the two factors. -/
theorem lrCoeff_comm (α β γ : YoungDiagram) : lrCoeff α β γ = lrCoeff β α γ := by
  rw [lrCoeff, lrCoeff, mul_comm]

/-- The empty diagram is a unit. -/
theorem lrCoeff_bot [DecidableEq YoungDiagram] (β γ : YoungDiagram) :
    lrCoeff ⊥ β γ = if β = γ then 1 else 0 := by
  rw [lrCoeff_unique (c := Finsupp.single β 1) (by simp [schur_bot]), Finsupp.single_apply]

/-- The square of a box is a row of two boxes plus a column of two. -/
theorem lrCoeff_box_box [DecidableEq YoungDiagram] (γ : YoungDiagram) :
    lrCoeff (ofRowLens [1] (by decide)) (ofRowLens [1] (by decide)) γ =
      (if ofRowLens [2] (by decide) = γ then 1 else 0) +
        if ofRowLens [1, 1] (by decide) = γ then 1 else 0 := by
  rw [lrCoeff_unique (c := Finsupp.single (ofRowLens [2] (by decide)) 1 +
    Finsupp.single (ofRowLens [1, 1] (by decide)) 1) ?_, Finsupp.add_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  rw [schur_row 0, map_add]
  simp [schur_row 1, schur_column_two]

/-- The square of a box contains no box. -/
theorem lrCoeff_box_box_box :
    lrCoeff (ofRowLens [1] (by decide)) (ofRowLens [1] (by decide)) (ofRowLens [1] (by decide)) =
      0 := by
  classical
  have h : ∀ (l : List ℕ) (hl : l.SortedGE), (ofRowLens l hl).cells.card = 2 →
      ofRowLens l hl ≠ ofRowLens [1] (by decide) := fun l hl hc e => by
    rw [e] at hc
    revert hc
    decide
  rw [lrCoeff_box_box, if_neg (h _ _ (by decide)), if_neg (h _ _ (by decide)), add_zero]

/-- The Schur function of a diagram given by its row lengths, as a determinant in them. -/
theorem schur_ofRowLens (l : List ℕ) (hl : l.SortedGE) :
    schur ℤ (ofRowLens l hl) = JacobiTrudi.jtDet (fun k : ℕ => complete ℤ (k : ℤ))
      fun i : Fin l.length => l.getD i 0 := by
  have hr : ∀ i, (ofRowLens l hl).rowLen i = l.getD i 0 := fun i => rowLen_eq fun j => by
    rw [mem_ofRowLens]
    by_cases hi : i < l.length <;> simp [hi]
  rw [schur_eq_jtDet (N := l.length) _ (le_of_not_gt fun h => ?_)]
  · simp only [hr]
  · obtain ⟨h', -⟩ := mem_ofRowLens.1 (mem_iff_lt_colLen.2 h)
    exact lt_irrefl _ h'

/-- The square of the Schur function of the hook with rows `2, 1` is a sum over seven diagrams, in
which the staircase with rows `3, 2, 1` occurs twice. -/
theorem schur_hook_mul_self :
    schur ℤ (ofRowLens [2, 1] (by decide)) * schur ℤ (ofRowLens [2, 1] (by decide)) =
      2 * schur ℤ (ofRowLens [3, 2, 1] (by decide)) + schur ℤ (ofRowLens [4, 2] (by decide)) +
        schur ℤ (ofRowLens [4, 1, 1] (by decide)) + schur ℤ (ofRowLens [3, 3] (by decide)) +
        schur ℤ (ofRowLens [3, 1, 1, 1] (by decide)) + schur ℤ (ofRowLens [2, 2, 2] (by decide)) +
        schur ℤ (ofRowLens [2, 2, 1, 1] (by decide)) := by
  obtain ⟨h321, h42, h411, h33, h3111, h222, h2211⟩ :
      schur ℤ (ofRowLens [3, 2, 1] (by decide)) =
          X 2 * X 1 * X 0 - X 2 ^ 2 + X 0 * X 4 - X 0 ^ 2 * X 3 ∧
        schur ℤ (ofRowLens [4, 2] (by decide)) = X 3 * X 1 - X 4 * X 0 ∧
        schur ℤ (ofRowLens [4, 1, 1] (by decide)) =
          X 3 * X 0 ^ 2 - X 3 * X 1 - X 0 * X 4 + X 5 ∧
        schur ℤ (ofRowLens [3, 3] (by decide)) = X 2 ^ 2 - X 3 * X 1 ∧
        schur ℤ (ofRowLens [3, 1, 1, 1] (by decide)) =
          X 2 * X 0 ^ 3 - 2 * X 2 * X 0 * X 1 + X 2 ^ 2 + X 0 * X 4 - X 0 ^ 2 * X 3 + X 1 * X 3 -
            X 5 ∧
        schur ℤ (ofRowLens [2, 2, 2] (by decide)) =
          X 1 ^ 3 - 2 * X 1 * X 2 * X 0 - X 1 * X 3 + X 2 ^ 2 + X 0 ^ 2 * X 3 ∧
        schur ℤ (ofRowLens [2, 2, 1, 1] (by decide)) =
          X 1 * X 3 + X 1 ^ 2 * X 0 ^ 2 - X 1 ^ 3 - X 0 * X 4 + X 0 ^ 2 * X 3 - X 0 ^ 3 * X 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [schur_ofRowLens]
      simp [JacobiTrudi.jtDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ, JacobiTrudi.extend,
        complete, Fin.succAbove]
      ring
  rw [schur_hook, h321, h42, h411, h33, h3111, h222, h2211]
  ring

/-- The first coefficient greater than one: the square of the hook with rows `2, 1` contains the
staircase with rows `3, 2, 1` twice. -/
theorem lrCoeff_hook_hook_staircase :
    lrCoeff (ofRowLens [2, 1] (by decide)) (ofRowLens [2, 1] (by decide))
      (ofRowLens [3, 2, 1] (by decide)) = 2 := by
  classical
  have hne : ∀ (l : List ℕ) (hl : l.SortedGE), (∀ x ∈ l, 0 < x) → l ≠ [3, 2, 1] →
      ofRowLens l hl ≠ ofRowLens [3, 2, 1] (by decide) := fun l hl hp hn h => hn <| by
    rw [← rowLens_ofRowLens_eq_self (hw := hl) hp, h, rowLens_ofRowLens_eq_self (by decide)]
  rw [lrCoeff_unique (c := Finsupp.single (ofRowLens [3, 2, 1] (by decide)) 2 +
    Finsupp.single (ofRowLens [4, 2] (by decide)) 1 +
    Finsupp.single (ofRowLens [4, 1, 1] (by decide)) 1 +
    Finsupp.single (ofRowLens [3, 3] (by decide)) 1 +
    Finsupp.single (ofRowLens [3, 1, 1, 1] (by decide)) 1 +
    Finsupp.single (ofRowLens [2, 2, 2] (by decide)) 1 +
    Finsupp.single (ofRowLens [2, 2, 1, 1] (by decide)) 1)
    (by simpa [two_mul] using schur_hook_mul_self)]
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (hne [4, 2] (by decide) (by decide) (by decide)),
    if_neg (hne [4, 1, 1] (by decide) (by decide) (by decide)),
    if_neg (hne [3, 3] (by decide) (by decide) (by decide)),
    if_neg (hne [3, 1, 1, 1] (by decide) (by decide) (by decide)),
    if_neg (hne [2, 2, 2] (by decide) (by decide) (by decide)),
    if_neg (hne [2, 2, 1, 1] (by decide) (by decide) (by decide)), add_zero]

/-- The rule that determines skew Schur functions from these coefficients: `s_(μ/η)` is the sum of
`c^μ_(ηα) s_α` over all `α`, over any commutative ring. -/
theorem skewSchur_eq_sum_lrCoeff {R : Type*} [CommRing R] (μ η : YoungDiagram) :
    skewSchur R μ η = ∑ᶠ α, lrCoeff η α μ • schur R α :=
  TopologicalVertex.skewSchur_eq_finsum_lrCoeff μ η

/-- A coefficient `c^γ_(αβ)` vanishes unless the sizes of `α` and `β` add up to that of `γ`. -/
theorem card_of_lrCoeff_ne_zero {α β γ : YoungDiagram} (h : lrCoeff α β γ ≠ 0) :
    α.card + β.card = γ.card :=
  TopologicalVertex.card_add_card_of_lrCoeff_ne_zero h

end SymmetricFunction.LRSanity
