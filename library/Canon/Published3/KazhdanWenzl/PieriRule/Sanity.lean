/-
Tests for the Pieri rule.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.BoxRule.SimpleBiproduct
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.KazhdanWenzl.PieriTransfer
import Canon.Lemmas.KazhdanWenzl.WordGrothendieck
import Canon.Lemmas.Links3.KazhdanWenzl.PieriRule
import Canon.Published3.KazhdanWenzl.PieriRule

/-!
# Tests for the Pieri rule

The comodules of the quantum group of `SL_n` obey the Pieri rule for the vector comodule.  For
`n = 1` the objects are the tensor powers of `X`, and for `n ≥ 2` the square of `X` is a sum of two
simple objects, so that the rule fails for the unit object.
-/

namespace Published3.PieriRuleSanity

open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.OqSL YoungDiagram

universe v u

/-- The comodules of `O_q(SL_n)` obey the Pieri rule for the vector comodule when `q` is not a root
of unity. -/
theorem vectorComodule {k : Type u} [Field k] [IsAlgClosed k] (q : kˣ) (hq : ¬ IsOfFinOrder q)
    (n : ℕ) : ∃ T, IsPieriFamily n (vectorComodule q n) T := by
  have ht := HeckeAlgebraB.ContentRep.admissible_sq_of_not_isOfFinOrder q hq
  have := isTensor (k := k) q n
  have := isSemisimple_fdComod q n ht
  exact ⟨_, PieriRule.isPieriFamily (wordPieri q n ht) (KazhdanWenzl.PieriSystem.simple_T _)⟩

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C] {n : ℕ} {X : C}
  {T : YoungDiagram → C}

/-- The unit object is simple. -/
theorem simple_unit (h : IsPieriFamily n X T) : Simple (𝟙_ C) := by
  obtain ⟨e⟩ := h.unit
  have := h.simple ⊥ (by rw [colLen_bot]; exact n.zero_le)
  exact Simple.of_iso e.symm

/-- For `n = 0` the object `X` is zero. -/
theorem zero (h : IsPieriFamily 0 X T) : IsZero X := by
  obtain ⟨e⟩ := h.unit
  obtain ⟨_, -, ⟨f⟩⟩ := h.tensor ⊥ (by rw [colLen_bot])
  have : IsEmpty {ν // AddsBox 0 ⊥ ν} := ⟨fun ν => by
    have h₀ := (oneBox_bot_iff _).1 (Or.inl ν.2.2)
    have h₁ : (0, 0) ∈ ν.1 := by rw [h₀]; decide
    exact colLen_le_iff.1 ν.2.1 h₁⟩
  exact isZero_of_iso_biproduct_of_isEmpty _ ((ρ_ X).symm ≪≫ whiskerLeftIso X e.symm ≪≫ f)

/-- The diagrams with one row and one box more. -/
theorem addsBox_row (m : ℕ) (ν : YoungDiagram) : AddsBox 1 (hrow m) ν ↔ ν = hrow (m + 1) := by
  constructor
  · rintro ⟨h₁, -, h₂⟩
    rw [card_hrow] at h₂
    rw [eq_hrow_of_colLen_le_one h₁] at h₂ ⊢
    rw [card_hrow] at h₂
    rw [h₂]
  · rintro rfl
    exact ⟨colLen_hrow_le _, hrow_le_hrow.2 m.le_succ, by rw [card_hrow, card_hrow]⟩

/-- For `n = 1` the object of a row is a tensor power of `X`. -/
theorem row (h : IsPieriFamily 1 X T) : ∀ m, Nonempty (BraidRep.tensorPow X m ≅ T (hrow m))
  | 0 => h.unit.map fun e => e.symm ≪≫ eqToIso (by rw [hrow_zero])
  | m + 1 => by
    obtain ⟨e⟩ := row h m
    obtain ⟨_, -, ⟨f⟩⟩ := h.tensor (hrow m) (colLen_hrow_le m)
    let : Unique {ν // AddsBox 1 (hrow m) ν} :=
      ⟨⟨⟨hrow (m + 1), (addsBox_row m _).2 rfl⟩⟩, fun ν => Subtype.ext ((addsBox_row m _).1 ν.2)⟩
    exact ⟨whiskerLeftIso X e ≪≫ f ≪≫ biproductUniqueIso _⟩

/-- The diagrams with one box. -/
theorem addsBox_bot (hn : 1 ≤ n) (ν : YoungDiagram) :
    AddsBox n ⊥ ν ↔ ν = ofRowLens [1] (by decide) := by
  constructor
  · exact fun h => (oneBox_bot_iff ν).1 (Or.inl h.2)
  · rintro rfl
    exact ⟨(colLen_zero_ofRowLens_singleton_le 1 _).trans hn, bot_le, by decide⟩

/-- The diagrams with two boxes. -/
theorem addsBox_box (hn : 2 ≤ n) (ν : YoungDiagram) : AddsBox n (ofRowLens [1] (by decide)) ν ↔
    ν = ofRowLens [2] (by decide) ∨ ν = ofRowLens [1, 1] (by decide) := by
  constructor
  · intro h
    refine ((oneBox_box_iff ν).1 (Or.inl h.2)).resolve_left ?_
    rintro rfl
    exact absurd h.2.2 (by decide)
  · rintro (rfl | rfl)
    · exact ⟨(colLen_zero_ofRowLens_singleton_le 2 _).trans (one_le_two.trans hn),
        cells_subset_iff.1 (by decide), by decide⟩
    · exact ⟨(colLen_zero_ofRowLens_pair_le 1 1 _).trans hn, cells_subset_iff.1 (by decide),
        by decide⟩

/-- The object of the one-box diagram is `X`. -/
theorem box (hn : 1 ≤ n) (h : IsPieriFamily n X T) :
    Nonempty (X ≅ T (ofRowLens [1] (by decide))) := by
  obtain ⟨e⟩ := h.unit
  obtain ⟨_, -, ⟨f⟩⟩ := h.tensor ⊥ (by rw [colLen_bot]; exact n.zero_le)
  let : Unique {ν // AddsBox n ⊥ ν} :=
    ⟨⟨⟨_, (addsBox_bot hn _).2 rfl⟩⟩, fun ν => Subtype.ext ((addsBox_bot hn _).1 ν.2)⟩
  exact ⟨(ρ_ X).symm ≪≫ whiskerLeftIso X e.symm ≪≫ f ≪≫ biproductUniqueIso _⟩

/-- The objects of the row and of the column with two boxes. -/
abbrev pair (T : YoungDiagram → C) : Fin 2 → C :=
  ![T (ofRowLens [2] (by decide)), T (ofRowLens [1, 1] (by decide))]

/-- For `n ≥ 2` the square of `X` is the sum of the objects of the row and of the column with two
boxes. -/
theorem square (hn : 2 ≤ n) (h : IsPieriFamily n X T) :
    ∃ _ : HasBiproduct (pair T), Nonempty (X ⊗ X ≅ ⨁ pair T) := by
  obtain ⟨e⟩ := box (one_le_two.trans hn) h
  obtain ⟨_, -, ⟨f⟩⟩ := h.tensor (ofRowLens [1] (by decide))
    ((colLen_zero_ofRowLens_singleton_le 1 _).trans (one_le_two.trans hn))
  let g : Fin 2 → {ν // AddsBox n (ofRowLens [1] (by decide)) ν} :=
    ![⟨_, (addsBox_box hn _).2 (Or.inl rfl)⟩, ⟨_, (addsBox_box hn _).2 (Or.inr rfl)⟩]
  have hg : Function.Bijective g := by
    refine ⟨fun i j hij => ?_, fun ν => ?_⟩
    · have hne : ofRowLens [2] (by decide) ≠ ofRowLens [1, 1] (by decide) :=
        ne_of_cells_ne (by decide)
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (congrArg Subtype.val hij) hne
      · exact absurd (congrArg Subtype.val hij).symm hne
      · rfl
    · rcases (addsBox_box hn _).1 ν.2 with h | h
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩
  refine exists_iso_biproduct_of_equiv _ _ (Equiv.ofBijective g hg) (fun j => ?_)
    (biproduct.bicone _) (biproduct.isBilimit _) (whiskerLeftIso X e ≪≫ f)
  fin_cases j <;> rfl

/-- For `n ≥ 2` the unit object has no family that obeys the Pieri rule. -/
theorem not_unit (hn : 2 ≤ n) : ¬ IsPieriFamily n (𝟙_ C) T := fun h => by
  obtain ⟨e⟩ := h.unit
  obtain ⟨_, ⟨f⟩⟩ := square hn h
  have h₀ : Simple (T ⊥) := h.simple ⊥ (by rw [colLen_bot]; exact n.zero_le)
  have h₁ : ∀ j, Simple (pair T j) := fun j => by
    fin_cases j
    · exact h.simple _ ((colLen_zero_ofRowLens_singleton_le 2 _).trans (one_le_two.trans hn))
    · exact h.simple _ ((colLen_zero_ofRowLens_pair_le 1 1 _).trans hn)
  obtain ⟨j, hj, -⟩ := Simple.exists_unique_of_iso_biproduct _ (e ≪≫ (λ_ _).symm ≪≫ f)
  exact zero_ne_one ((hj 0).trans (hj 1).symm)

/-- Only the diagrams with at most `n` rows matter. -/
theorem congr {T' : YoungDiagram → C} (hT : ∀ μ, μ.colLen 0 ≤ n → T μ = T' μ)
    (h : IsPieriFamily n X T) : IsPieriFamily n X T' := by
  have hbot : (⊥ : YoungDiagram).colLen 0 ≤ n := by rw [colLen_bot]; exact n.zero_le
  refine ⟨hT ⊥ hbot ▸ h.unit, fun μ hμ => hT μ hμ ▸ h.simple μ hμ, fun μ ν hμ hν => ?_,
    fun μ hμ => ?_⟩
  · rw [← hT μ hμ, ← hT ν hν]
    exact h.eq_of_iso μ ν hμ hν
  · have hF : (fun ν : {ν // AddsBox n μ ν} => T' ν) = fun ν : {ν // AddsBox n μ ν} => T ν :=
      funext fun ν => (hT ν.1 ν.2.1).symm
    rw [← hT μ hμ, hF]
    exact h.tensor μ hμ

end Published3.PieriRuleSanity
