import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Letters
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.ParameterPath

/-!
# The path between the two members of the exchange

With the parameter of the exchange going smoothly from `1` to `-1`, the three rows as one over the
two ends of the first direction and the last column over all its vertices are admissible parts of
one layout.  So they give a path between the two members.

## Main results

* `TangleGeneral.Values.hasMemberPath_memberSheet`: **the path between the two members.**
-/

open CategoryTheory Simplicial Set HigherCat.Bridge CobordismGeneral.Generation
  CobordismGeneral.Exchange
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} {τ : ModelTheory Z}

/-- A point of the path agrees with the member at its parameter. -/
theorem agrees_exchangeLayout_memberSheet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : E → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ₁ : ∀ p, |σ p| ≤ 1) {ε : ℝ} (hε : |ε| ≤ 1) (p : E)
    (hp : σ p = ε) {a b e : ℕ} (f : ⦋a⦌ ⟶ ⦋3⦌) (g : ⦋b⦌ ⟶ ⦋3⦌) (k : ⦋e⦌ ⟶ ⦋1⦌) :
    ((exchangeLayout σ hσ hσ₁).toSheet τ p).Agrees (memberSheet τ ε hε) f g k f g k := by
  subst hp
  exact MemberLayout.agrees (L := exchangeLayout σ hσ hσ₁)
    (exchangeLayout (fun _ : ℝ ↦ σ p) contDiff_const fun _ ↦ hε) p (0 : ℝ)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

/-- **The path between the two members of the exchange**, over the constants of the exchange. -/
theorem hasMemberPath_memberSheet (hτ : τ.AllowsSheared) (hW : IsTripleSegal (tripleCells Z))
    (hε : |(1 : ℝ)| ≤ 1) (hε' : |(-1 : ℝ)| ≤ 1) :
    HasMemberPath hW (fun b ↦ (exchangeTarget b).object τ) (memberSheet τ 1 hε)
      (memberSheet τ (-1) hε') := by
  have h03 : ∀ v : Fin 2, ¬(1 ≤ ((between (m := 3) 0 3).toOrderHom v : ℕ) ∧
      ((between (m := 3) 0 3).toOrderHom v : ℕ) ≤ 2) := by decide
  refine MemberLayout.hasMemberPath (0 : ℝ) 1
    (exchangeLayout exchangePathParameter contDiff_exchangePathParameter
      abs_exchangePathParameter_le) hW
    (fun i ↦ by fin_cases i <;> rfl) ?_ ?_
    (agrees_exchangeLayout_memberSheet _ _ hε 0 exchangePathParameter_ends.1 _ _ _)
    (agrees_exchangeLayout_memberSheet _ _ hε 0 exchangePathParameter_ends.1 _ _ _)
    (agrees_exchangeLayout_memberSheet _ _ hε' 1 exchangePathParameter_ends.2 _ _ _)
    (agrees_exchangeLayout_memberSheet _ _ hε' 1 exchangePathParameter_ends.2 _ _ _)
  · exact isPiece_exchangeLayout hτ _ _ _ _ _ (fun w hw ↦ absurd hw (h03 w))
      fun v hv ↦ absurd hv (h03 v)
  · refine isPiece_exchangeLayout hτ _ _ _ _ _ (fun w hw ↦ absurd hw.2 ?_)
      fun v _ p ↦ isCutAt_tripleMap (Or.inl fun _ ↦ le_rfl)
    simp

end TangleGeneral.Values
