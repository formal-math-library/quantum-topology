/-
Tests for the simple comodules of quantum `SL_n` as summands of tensor powers.
-/
import Canon.Published5.PieriSummand
import Canon.Published5.TableauSummand.Sanity

/-!
# Tests for the simple comodules as summands

The isomorphism is unique up to a scalar and agrees with the matrix units. A family that obeys the
Pieri rule exists, different diagrams with equally many boxes have different comodules, and the
comodule of the column with `n` boxes is trivial, by the quantum determinant. The family with rows
and columns exchanged does not obey the rule.
-/

namespace Published5.PieriSummandSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumGroup QuantumGroup.OqSL
open HeckeAlgebraB.Seminormal OqSL OneBox Links5.Hecke

universe u

variable {k : Type u} [Field k] {q : kˣ} {m : ℕ} {μ : YoungDiagram}

/-- The isomorphisms onto the summands of two tableaux differ by the matrix unit. -/
theorem trans_tableauSummandIso (n : ℕ) (hq : IsGeneric ((q : k) ^ 2))
    {X : YoungDiagram → FDComod k (OqSL k q n).1}
    (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} (vectorComodule q n) X) (hμ : μ.card = m)
    (hμn : μ.colLen 0 ≤ n) (S T : StandardYoungTableau μ) :
    pieriIso n hq hX hμ hμn S ≪≫ tableauSummandIso n hq hμ S T = pieriIso n hq hX hμ hμn T := by
  ext1
  simp only [pieriIso, tableauSummandIso, Iso.trans_hom, Category.assoc,
    summandProjection_inclusion_assoc, heckeAction_matrixUnit_comp_assoc n hq]

/-- **The isomorphism is unique** up to a nonzero scalar. -/
theorem exists_eq_smul_pieriIso (n : ℕ) (hq : IsGeneric ((q : k) ^ 2))
    {X : YoungDiagram → FDComod k (OqSL k q n).1}
    (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} (vectorComodule q n) X) (hμ : μ.card = m)
    (hμn : μ.colLen 0 ≤ n) (T : StandardYoungTableau μ) (e : X μ ≅ tableauSummand n hq hμ T) :
    ∃ c : k, c ≠ 0 ∧ e.hom = c • (pieriIso n hq hX hμ hμn T).hom := by
  obtain ⟨c, hc⟩ := TableauSummandSanity.exists_eq_smul_id hq hμ hμn T
    ((pieriIso n hq hX hμ hμn T).inv ≫ e.hom)
  rw [Iso.inv_comp_eq, Linear.comp_smul, Category.comp_id] at hc
  refine ⟨c, fun h => ?_, hc⟩
  have := hX.simple μ hμn
  refine id_nonzero (X μ) ?_
  rw [← e.hom_inv_id, hc, h, zero_smul, zero_comp]

/-- **A family that obeys the rule exists**: the summands of the row reading tableaux. -/
theorem exists_isPieriLabelling (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) :
    ∃ X : YoungDiagram → FDComod k (OqSL k q n).1,
      IsPieriLabelling {μ | μ.colLen 0 ≤ n} (vectorComodule q n) X :=
  ⟨_, isPieriLabelling_tableauSummand n hq⟩

/-- Different Young diagrams with equally many boxes have comodules that are not isomorphic. -/
theorem eq_of_iso (n : ℕ) (hq : IsGeneric ((q : k) ^ 2))
    {X : YoungDiagram → FDComod k (OqSL k q n).1}
    (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} (vectorComodule q n) X) {ν : YoungDiagram}
    (h : μ.card = ν.card) (hμn : μ.colLen 0 ≤ n) (hνn : ν.colLen 0 ≤ n) (e : X μ ≅ X ν) : μ = ν :=
  eq_of_tableauSummand_iso hq rfl rfl h hμn hνn _ _
    ((pieriIso n hq hX rfl hμn μ.rowReadingTableau).symm ≪≫ e ≪≫
      pieriIso n hq hX rfl hνn ν.rowReadingTableau)

/-- **The quantum determinant**: the comodule of the column with `n` boxes is the unit object. -/
theorem nonempty_column_iso_unit (n : ℕ) (hq : IsGeneric ((q : k) ^ 2))
    {X : YoungDiagram → FDComod k (OqSL k q n).1}
    (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} (vectorComodule q n) X) :
    Nonempty (X (column n) ≅ 𝟙_ (FDComod k (OqSL k q n).1)) := by
  have ht := (isGeneric_iff_admissible (q ^ 2)).1 hq
  let T := (column n).rowReadingTableau
  have hT : Tableau.cellSeq (card_column n) T = YoungDiagram.Std.column n := by
    refine YoungDiagram.Std.eq_column_of_shape_eq
      ((Tableau.shape_cellSeq _ T).trans (SetLike.ext fun c => ?_))
    rw [mem_column, YoungDiagram.Std.mem_shape_column, and_comm]
  have hcol : (column n).colLen 0 ≤ n := (colLen_le_card _).trans (card_column n).le
  exact ⟨pieriIso n hq hX (card_column n) hcol T ≪≫ summandIso ht hq (card_column n) T ≪≫
    retractIso (Iso.refl _)
      ⟨wordSummandι q n ht _, wordSummandπ q n ht _, wordSummandι_π q n ht _⟩
      ⟨detIn q n, detOut q n, detIn_detOut ht⟩ (by
        simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
        rw [wordSummandπ_ι, hT, detOut_detIn ht]
        rfl)⟩

/-- **Rows and columns cannot be exchanged**: the summands of the transposed diagrams do not obey
the rule. -/
theorem not_isPieriLabelling_transpose {n : ℕ} (hn : n ≠ 0) (hq : IsGeneric ((q : k) ^ 2)) :
    ¬ IsPieriLabelling {μ | μ.colLen 0 ≤ n} (vectorComodule q n)
      fun μ => tableauSummand n hq rfl μ.transpose.rowReadingTableau := by
  intro h
  have hrow : (column (n + 1)).transpose.colLen 0 ≤ n := by
    refine le_trans ?_ (Nat.one_le_iff_ne_zero.2 hn)
    rw [YoungDiagram.colLen_transpose]
    exact not_lt.1 fun h1 =>
      absurd (mem_column.1 (YoungDiagram.mem_iff_lt_rowLen.2 h1)).2 one_ne_zero
  have := h.simple _ hrow
  refine Simple.not_isZero (tableauSummand n hq rfl
    (column (n + 1)).transpose.transpose.rowReadingTableau)
    (TableauSummandSanity.isZero_of_lt hq rfl ?_ _)
  rw [YoungDiagram.transpose_transpose]
  exact YoungDiagram.mem_iff_lt_colLen.1 (mem_column.2 ⟨Nat.lt_succ_self n, rfl⟩)

end Published5.PieriSummandSanity
