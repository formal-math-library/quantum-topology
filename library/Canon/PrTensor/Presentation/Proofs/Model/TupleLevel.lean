/-
The level diagram of a tupling.
-/
import Canon.PrTensor.Presentation.Proofs.Model.TupleCoherence
import Canon.PrTensor.Presentation.Proofs.Model.TupleComposition
import Canon.PrTensor.Presentation.Proofs.Model.TupleUnit
import Canon.PrTensor.Presentation.Proofs.Model.UnitFree

/-!
# Level diagrams from tuplings

The spans, pairings and constraints of a tupling assemble to a level diagram. With trivial spans
at empty colours it is a level diagram of the Morita 3-category.

* `BraidedDualizability.TensModel.Tupling.level`: the diagram.
* `BraidedDualizability.TensModel.Tupling.isMoritaLevel_level`: the Morita condition.
-/

noncomputable section

open Canon CategoryTheory Limits

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}

namespace Tupling

variable (M : Tupling B)

/-- The level diagram of a tupling. -/
def level : LevelData k m P where
  collage S := (M.span S).collage
  prod d := M.product d
  one hE := M.point hE
  α d₁ d₂ d₃ d₄ _ _ h := M.α d₁ d₂ d₃ d₄ h
  σ d₁ d₂ _ _ h := M.σ d₁ d₂ h
  υ hE d _ _ h := M.υ hE d h
  α_naturality d₁ d₂ d₃ d₄ _ _ h _ _ f _ _ g _ _ e := M.α_naturality d₁ d₂ d₃ d₄ h f g e
  σ_naturality d₁ d₂ _ _ h _ _ f _ _ g := M.σ_naturality d₁ d₂ h f g
  υ_naturality hE d _ _ h _ _ f := M.υ_naturality hE d h f
  α_comp d₁ d₂ d₃ d₄ _ _ _ h h' := M.α_comp d₁ d₂ d₃ d₄ h h'
  α_unit d₁ d₂ d₃ d₄ i := M.α_unit d₁ d₂ d₃ d₄ i
  σ_comp d₁ d₂ _ _ _ h h' := M.σ_comp d₁ d₂ h h'
  σ_unit d₁ d₂ i := M.σ_unit d₁ d₂ i
  υ_comp hE d _ _ _ h h' := M.υ_comp hE d h h'
  υ_unit hE d i := M.υ_unit hE d i
  α_pentagon a b c d e f g p q r _ _ h := M.α_pentagon a b c d e f g p q r h
  σ_hexagon a b c d e f g p q _ _ h := M.σ_hexagon a b c d e f g p q h
  σ_σ d₁ d₂ _ _ h := M.σ_σ d₁ d₂ h
  α_υ hE a b c _ _ h := M.α_υ hE a b c h

/-- In the trivial span the pure cells generate freely. -/
theorem isFreeOn_of_trivial {S : Fin m → Bool} (hS : IsColourEmpty S) (X : CollageSpan B S)
    (hX : X = CollageSpan.trivial B hS) (i j : P) (h : i ≤ j) (x : TupleCell B S i j h) :
    IsFreeOn k ((X.pure i j h).obj x) := by
  subst hX
  exact UnitVect.isFreeOn_unit

/-- A tupling with trivial spans at the empty colours gives a diagram of the Morita 3-category. -/
theorem isMoritaLevel_level
    (hU : ∀ S (hS : IsColourEmpty S), M.span S = CollageSpan.trivial B hS) :
    M.level.IsMoritaLevel where
  isMoritaDiagram S := (M.span S).isMoritaDiagram
  isDeligneProduct d i j h := (M.pairing d).isDeligneProduct i j h
  isUnitCollage {S} hS i j h := isFreeOn_of_trivial hS _ (hU S hS) i j h _

end Tupling

end BraidedDualizability.TensModel

end
