import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Letters
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.MemberSlides

/-!
# The first member of the exchange

The member at `1` is the first member of the exchange over the two constants: its idle parts slide
straight, and the outer letters of its highest and lowest rows are the letter from above to below.

## Main results

* `TangleGeneral.Values.isFirstMember_memberSheet`: **the first member.**
-/

open CategoryTheory Simplicial Set CobordismGeneral.Generation CobordismGeneral.Exchange

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} {τ : ModelTheory Z}

/-- **The first member of the exchange.** -/
theorem isFirstMember_memberSheet (hτ : τ.AllowsSheared) (h₁ : |(1 : ℝ)| ≤ 1) :
    IsFirstMember (fun b ↦ (exchangeTarget b).object τ) (memberSheet τ 1 h₁) where
  mark_eq i := by fin_cases i <;> rfl
  whole := isPiece_memberSheet_whole hτ h₁ (Or.inl rfl)
  handle := (isPiece_memberSheet_middle_one hτ h₁).1
  column v := isPiece_memberSheet_column hτ h₁ (Or.inl rfl) (by revert v; decide)
  idle := (isPiece_memberSheet_middle_one hτ h₁).2
  after := isPiece_memberSheet_after hτ h₁ (Or.inl rfl)
  before := isPiece_memberSheet_before_one hτ h₁
  outer_idle i hi := by
    refine joins_slide_full h₁ hτ (Or.inl rfl) (fun v hv ↦ absurd hv ?_) (Or.inl rfl) ?_
    · exact (show ∀ u : Fin 2, ¬((between (m := 3) 0 3).toOrderHom u = 1 ∨
        (between (m := 3) 0 3).toOrderHom u = 2) by decide) v
    · fin_cases i
      exacts [Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)), absurd rfl hi,
        Or.inr (Or.inl ⟨by decide, by decide⟩)]
  middle_idle := joins_slide_idle h₁ hτ (Or.inl ⟨rfl, fun _ ↦ rfl⟩) (by decide) (by decide)
  after_idle := by
    refine joins_slide_full h₁ hτ (Or.inl rfl) (fun v hv ↦ ?_)
      (Or.inr (Or.inl ⟨by decide, by decide⟩)) (Or.inl rfl)
    rcases hv with hv | hv
    exacts [Or.inr ⟨Or.inl ⟨rfl, hv⟩, Or.inr ⟨by decide, by decide⟩⟩,
      Or.inl ⟨Or.inl ⟨rfl, hv⟩, by decide, by decide⟩]
  first_letter := joins_lowerLetter hτ h₁ (Or.inr rfl)
  last_letter := by
    intro mk h hmk h' hmk'
    have h₂ : |(-1 : ℝ)| ≤ 1 := by simp
    have hm : (memberSheet τ (-1) h₂).IsPiece (between (m := 3) 2 3) (vertexInto 3 3)
        (vertexInto 1 0) :=
      isPiece_exchangeLayout hτ _ _ _ _ _ (fun _ _ _ ↦ Or.inr rfl) fun _ _ _ ↦
        isCutAt_tripleMap (Or.inl fun _ ↦ le_rfl)
    exact (joins_memberSheet_ends hτ (Or.inl fun _ ↦ rfl) hm hmk h hmk).symm.trans
      (joins_upperLetter hτ h₂ h₁ 3 hm hmk h' hmk')
  start_letter := joins_lowerLetter hτ h₁ (Or.inl rfl)
  start_empty := joins_slide_start h₁ hτ (fun _ ↦ rfl)
    (Or.inl ⟨rfl, Fin.forall_fin_two.2 ⟨by decide, by decide⟩⟩)
  before_idle := by
    refine joins_slide_full h₁ hτ (Or.inl rfl) (fun v hv ↦ ?_)
      (Or.inr (Or.inr ⟨⟨by decide, by decide⟩, Or.inl ⟨rfl, by decide⟩⟩)) (Or.inl rfl)
    revert hv
    fin_cases v
    exacts [fun hv ↦ absurd hv (by decide),
      fun _ ↦ Or.inr ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨by decide, by decide⟩⟩]
  beside_idle := by
    refine joins_slide_full h₁ hτ (Or.inl rfl) (fun v hv ↦ ?_) (Or.inl rfl)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))))
    revert hv
    fin_cases v
    exacts [fun _ ↦ Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by decide, by decide⟩,
      fun hv ↦ absurd hv (by decide)]

end TangleGeneral.Values
