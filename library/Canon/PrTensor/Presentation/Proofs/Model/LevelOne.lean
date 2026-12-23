import Canon.PrTensor.Presentation.Proofs.Model.UnitCoherence

/-!
# Collages as level diagrams on one point

A collage is the value at the point of a level diagram on one point whose empty colour has the
trivial collage and whose products are copowers: the canonical unit data. Restriction along maps of
points respects this strictly, and over no point there is one canonical diagram.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open Canon

universe u

namespace LevelData

open UnitVect

variable {k : Type u} [Field k] {P : Type} [Preorder P] (B : Collage k P)

/-- The level diagram on one point of a collage, with the canonical unit data. -/
def ofCollage : LevelData k 1 P where
  collage S := colourCollage B (S 0)
  prod s := colourProd B (.ofSum (s 0))
  one hS := colourOne B (hS 0)
  α h₁ h₂ h₃ h₄ _ _ h :=
    colourα B (.ofSum (h₁ 0)) (.ofSum (h₂ 0)) (.ofSum (h₃ 0)) (.ofSum (h₄ 0)) h
  σ h₁ h₂ _ _ h := colourσ B (.ofSum (h₁ 0)) (.ofSum (h₂ 0)) h
  υ hE h₁ _ _ h := colourυ B (hE 0) (.ofSum (h₁ 0)) h
  α_naturality _ _ _ _ _ _ h _ _ f _ _ g _ _ e := colourα_naturality _ _ _ _ h f g e
  σ_naturality _ _ _ _ h _ _ f _ _ g := colourσ_naturality _ _ h f g
  υ_naturality _ _ _ _ h _ _ f := colourυ_naturality _ _ h f
  α_comp _ _ _ _ _ _ _ h h' := colourα_comp _ _ _ _ h h'
  α_unit _ _ _ _ i := colourα_unit _ _ _ _ i
  σ_comp _ _ _ _ _ h h' := colourσ_comp _ _ h h'
  σ_unit _ _ i := colourσ_unit _ _ i
  υ_comp _ _ _ _ _ h h' := colourυ_comp _ _ h h'
  υ_unit _ _ i := colourυ_unit _ _ i
  α_pentagon _ _ _ _ _ _ _ _ _ _ _ _ h := colourα_pentagon _ _ _ _ _ _ _ _ _ _ h
  σ_hexagon _ _ _ _ _ _ _ _ _ _ _ h := colourσ_hexagon _ _ _ _ _ _ _ _ _ h
  σ_σ _ _ _ _ h := colourσ_σ _ _ h
  α_υ _ _ _ _ _ _ h := colourα_υ _ _ _ _ h

end LevelData

end BraidedDualizability.TensModel

end
