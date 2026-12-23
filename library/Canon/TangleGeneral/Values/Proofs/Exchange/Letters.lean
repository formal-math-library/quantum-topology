import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeWords
import Canon.TangleGeneral.Values.Proofs.Exchange.MemberData

/-!
# The letters of an exchange

The lowest row of the first member between the ends is the letter from the object above to the one
below, and its highest row between the middle vertices the letter back.  Word points with these
two letters in their components know the ends of both members by their parts.

## Main definitions

* `TangleGeneral.Values.IsFirstMember.letterLeft`, `letterRight`: the letters.
* `TangleGeneral.Values.HasLetters`: word points with the letters in their components.

## Main results

* `TangleGeneral.Values.Sheet.π₀_mk_point_eq_empty`: parts joined to a vertex are empty words.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange

noncomputable section

namespace TangleGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  {o : Bool → Objects W}

namespace IsFirstMember

variable {S : Sheet W 3 3 1} (hS : IsFirstMember o S)

include hS

/-- The objects at the vertices of the first member. -/
theorem mark_vertex (i : Fin 4) :
    S.mark ((𝟙 ⦋3⦌ : ⦋3⦌ ⟶ ⦋3⦌).toOrderHom i) = ![o true, o false, o true, o false] i :=
  hS.mark_eq i

/-- The lowest row between the ends is admissible. -/
theorem isPiece_letterLeft :
    S.IsPiece (between (m := 3) 0 3) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
  S.isPiece_of_comp hS.whole (𝟙 _) _ _ (Category.id_comp _) (Category.comp_id _)
    (Category.comp_id _)

/-- The highest row between the middle vertices is admissible. -/
theorem isPiece_letterRight :
    S.IsPiece (between (m := 3) 1 2) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
  S.isPiece_of_comp hS.after (between (m := 3) 1 2) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) _
    (Category.comp_id _) (by decide) (Category.comp_id _)

/-- **The letter from the object above to the object below.** -/
def letterLeft : levelPoint ((chainFibre W).obj (edgeShape (o true) (o false))) 0 :=
  S.point hS.isPiece_letterLeft fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl

/-- **The letter from the object below to the object above.** -/
def letterRight : levelPoint ((chainFibre W).obj (edgeShape (o false) (o true))) 0 :=
  S.point hS.isPiece_letterRight fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl

end IsFirstMember

/-- Word points over the two objects with the two letters in their components. -/
def HasLetters (hW : IsTripleSegal W) {S : Sheet W 3 3 1} (hS : IsFirstMember o S)
    (D : WordPoints W o) : Prop :=
  ∀ (hf : IsAlternating false true 1) (hh : IsAlternating true false 1),
    SSet.π₀.mk ((D.wordSystem hW).word 1 hf).mark = SSet.π₀.mk hS.letterRight ∧
      SSet.π₀.mk ((D.wordSystem hW).word 1 hh).mark = SSet.π₀.mk hS.letterLeft

/-- **Parts joined to one repeating a vertex of the first direction are empty words.** -/
theorem Sheet.π₀_mk_point_eq_empty {A G E : ℕ} {S : Sheet W A G E} (hW : IsTripleSegal W)
    (D : WordPoints W o) (s : Bool) {f : ⦋1⦌ ⟶ ⦋A⦌} {f₀ : ⦋0⦌ ⟶ ⦋A⦌} {g : ⦋0⦌ ⟶ ⦋G⦌}
    {k : ⦋0⦌ ⟶ ⦋E⦌} (J : S.Joins S f g k (SimplexCategory.σ (0 : Fin 1) ≫ f₀) g k)
    (h : S.IsPiece f g k) (h₀ : S.IsPiece f₀ g k) (hs : S.mark (f₀.toOrderHom 0) = o s)
    (hmk : ∀ i, S.mark (f.toOrderHom i) = ![o s, o s] i) :
    SSet.π₀.mk (S.point h hmk) = SSet.π₀.mk ((D.wordSystem hW).empty s).mark := by
  have hmk₀ : ∀ i : Fin 1, S.mark (f₀.toOrderHom i) = (pointShape (o s)).mark i :=
    fun i ↦ by fin_cases i; exact hs
  have e : ChainShape.Hom.index (degenerateShape (o s)) ≫ f₀ =
      SimplexCategory.σ (0 : Fin 1) ≫ f₀ :=
    congrArg (· ≫ f₀) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
  have h₁ : S.IsPiece (ChainShape.Hom.index (degenerateShape (o s)) ≫ f₀) g k :=
    S.isPiece_of_comp h₀ _ (𝟙 _) (𝟙 _) rfl (Category.id_comp _) (Category.id_comp _)
  have hmk₁ : ∀ i, S.mark ((ChainShape.Hom.index (degenerateShape (o s)) ≫ f₀).toOrderHom i) =
      ![o s, o s] i := fun i ↦ by fin_cases i <;> exact hs
  refine (J h hmk (S.isPiece_of_comp h₁ (𝟙 _) (𝟙 _) (𝟙 _)
    ((Category.id_comp _).trans e) (Category.id_comp _) (Category.id_comp _))
    (fun i ↦ by rw [← e]; exact hmk₁ i)).trans ?_
  rw [← S.point_congr h₁ hmk₁ _ e rfl rfl]
  refine Eq.trans ?_ (D.π₀_mk_degenerate_eq_empty hW s (S.point h₀ hmk₀))
  exact congrArg SSet.π₀.mk (S.imageAt_point h₀ hmk₀ (degenerateShape (o s)) h₁ hmk₁).symm

end TangleGeneral.Values
