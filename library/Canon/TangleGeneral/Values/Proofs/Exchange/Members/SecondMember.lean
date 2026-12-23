import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Letters
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.MemberSlides

/-!
# The second member of the exchange

The member at `-1` is the second member of the exchange beside the member at `1`: its idle parts
slide straight, and over the highest row, or over the lowest one between the ends, it moves along
the parameter to the first.  So its letters are those of the first member.

## Main results

* `TangleGeneral.Values.isSecondMember_memberSheet`: **the second member.**
-/

open CategoryTheory Simplicial Set CobordismGeneral.Generation CobordismGeneral.Exchange
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} {h₁ : |(1 : ℝ)| ≤ 1} {h₂ : |(-1 : ℝ)| ≤ 1}

/-- A part of a member in one outer row: any cuts in the highest row, in the lowest one only the
cut usable there. -/
theorem isPiece_memberSheet_outer (hτ : τ.AllowsSheared) {ε : ℝ} {hε : |ε| ≤ 1}
    (h : ε = 1 ∨ ε = -1) {a e : ℕ} {f : ⦋a⦌ ⟶ ⦋3⦌} {k : ⦋e⦌ ⟶ ⦋1⦌} {w : Fin 4}
    (hf : w = 3 ∨ w = 0 ∧ ∀ v, (f.toOrderHom v : ℕ) ∈ Icc 1 2 →
      ε = 1 ∧ (f.toOrderHom v : ℕ) = 1 ∨ ε = -1 ∧ (f.toOrderHom v : ℕ) = 2) :
    (memberSheet τ ε hε).IsPiece f (vertexInto 3 w) k := by
  refine isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ h) fun v hv _ ↦ isCutAt_tripleMap ?_
  rcases hf with rfl | ⟨rfl, hf⟩
  · exact Or.inl fun _ ↦ le_rfl
  · exact Or.inr (Or.inr ⟨hf v hv, Or.inl fun _ ↦ Nat.zero_le _⟩)

/-- **The second member of the exchange.** -/
theorem isSecondMember_memberSheet (hτ : τ.AllowsSheared)
    (hS : IsFirstMember (fun b ↦ (exchangeTarget b).object τ) (memberSheet τ 1 h₁)) :
    IsSecondMember (fun b ↦ (exchangeTarget b).object τ) (memberSheet τ 1 h₁)
      (memberSheet τ (-1) h₂) where
  mark_eq i := by fin_cases i <;> rfl
  whole := isPiece_memberSheet_whole hτ h₂ (Or.inr rfl)
  handle := (isPiece_memberSheet_middle_neg_one hτ h₂).1
  column v := isPiece_memberSheet_column hτ h₂ (Or.inr rfl) (by revert v; decide)
  idle := (isPiece_memberSheet_middle_neg_one hτ h₂).2
  after := isPiece_memberSheet_after hτ h₂ (Or.inr rfl)
  before := isPiece_memberSheet_before_neg_one hτ h₂
  outer_idle i hi := by
    refine joins_slide_full h₂ hτ (Or.inr rfl) (fun v hv ↦ absurd hv ?_) (Or.inl rfl) ?_
    · exact (show ∀ u : Fin 2, ¬((between (m := 3) 0 3).toOrderHom u = 1 ∨
        (between (m := 3) 0 3).toOrderHom u = 2) by decide) v
    · fin_cases i
      exacts [Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)), absurd rfl hi,
        Or.inr (Or.inl ⟨by decide, by decide⟩)]
  middle_idle := joins_slide_idle h₂ hτ (Or.inr ⟨rfl, fun _ ↦ rfl⟩) (by decide) (by decide)
  after_idle := by
    refine joins_slide_full h₂ hτ (Or.inr rfl) (fun v hv ↦ ?_)
      (Or.inr (Or.inl ⟨by decide, by decide⟩)) (Or.inl rfl)
    rcases hv with hv | hv
    exacts [Or.inl ⟨Or.inr ⟨rfl, hv⟩, by decide, by decide⟩,
      Or.inr ⟨Or.inr ⟨rfl, hv⟩, Or.inr ⟨by decide, by decide⟩⟩]
  first_letter := Sheet.Joins.trans (joins_memberSheet_ends hτ (Or.inl fun _ ↦ rfl)) hS.first_letter
    (isPiece_memberSheet_outer hτ (Or.inl rfl) (Or.inl rfl)) fun _ ↦ rfl
  middle_letter := joins_memberSheet_ends hτ (Or.inl fun _ ↦ rfl)
  last_letter := Sheet.Joins.trans (joins_memberSheet_ends hτ (Or.inl fun _ ↦ rfl)) hS.last_letter
    (isPiece_memberSheet_outer hτ (Or.inl rfl) (Or.inl rfl)) fun _ ↦ rfl
  start_letter := by
    refine Sheet.Joins.trans (f' := between (m := 3) 0 3) (joins_slide_start h₂ hτ (fun _ ↦ rfl)
      (Or.inr ⟨rfl, Fin.forall_fin_two.2 ⟨by decide, by decide⟩⟩))
      (joins_memberSheet_ends hτ (Or.inr ⟨fun _ ↦ rfl,
        Fin.forall_fin_two.2 ⟨by decide, by decide⟩⟩)) ?_ ?_
    · refine isPiece_memberSheet_outer hτ (Or.inr rfl) (Or.inr ⟨rfl, fun v hv ↦ absurd hv ?_⟩)
      exact (show ∀ u : Fin 2, ¬(1 ≤ ((between (m := 3) 0 3).toOrderHom u : ℕ) ∧
        ((between (m := 3) 0 3).toOrderHom u : ℕ) ≤ 2) by decide) v
    · intro i
      fin_cases i <;> rfl
  start_empty := joins_slide_start h₂ hτ (fun _ ↦ rfl)
    (Or.inr ⟨rfl, Fin.forall_fin_two.2 ⟨by decide, by decide⟩⟩)
  before_idle := by
    refine joins_slide_full h₂ hτ (Or.inr rfl) (fun v hv ↦ ?_)
      (Or.inr (Or.inr ⟨⟨by decide, by decide⟩, Or.inr ⟨rfl, by decide⟩⟩)) (Or.inl rfl)
    revert hv
    fin_cases v
    exacts [fun _ ↦ Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨by decide, by decide⟩⟩,
      fun hv ↦ absurd hv (by decide)]
  beside_idle := by
    refine joins_slide_full h₂ hτ (Or.inr rfl) (fun v hv ↦ ?_) (Or.inl rfl)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))))
    revert hv
    fin_cases v
    exacts [fun hv ↦ absurd hv (by decide),
      fun _ ↦ Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by decide, by decide⟩]

end TangleGeneral.Values

end
