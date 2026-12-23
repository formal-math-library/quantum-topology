import Canon.PrTensor.Presentation.Proofs.Model4.Colour.TuplingConstraints
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridData

/-!
# The grid of a tupling of planes

The planes, pairings and constraints of a tupling of planes assemble to a grid whose rows and
columns are the level diagrams of the tuplings of rows and of columns. With trivial spans at the
empty colours it is a grid of the Morita 4-category.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneTupling.grid`: the grid.

## Main results

* `BraidedDualizability.BrTensModel.PlaneTupling.grid_level`, `grid_colLevel`,
  `PlaneTupling.isMorita_grid`.
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {B : Fin m → Plane k P Q}

namespace PlaneTupling

variable (M : PlaneTupling B)

/-- The grid of a tupling. -/
def grid : GridData k m P Q where
  plane S := (M.span S).plane
  prod d := (M.pairing d).prod
  one {S} hS := (M.span S).point hS
  α d₁ d₂ d₃ d₄ p q g _ _ h := (M.rowTupling p q g).α d₁ d₂ d₃ d₄ h
  σ d₁ d₂ p q g _ _ h := (M.rowTupling p q g).σ d₁ d₂ h
  υ hE d p q g _ _ h := (M.rowTupling p q g).υ hE d h
  α_naturality d₁ d₂ d₃ d₄ p q g _ _ h _ _ f _ _ e _ _ e' :=
    (M.rowTupling p q g).α_naturality d₁ d₂ d₃ d₄ h f e e'
  σ_naturality d₁ d₂ p q g _ _ h _ _ f _ _ e := (M.rowTupling p q g).σ_naturality d₁ d₂ h f e
  υ_naturality hE d p q g _ _ h _ _ f := (M.rowTupling p q g).υ_naturality hE d h f
  α_comp d₁ d₂ d₃ d₄ p q g _ _ _ h h' := (M.rowTupling p q g).α_comp d₁ d₂ d₃ d₄ h h'
  α_unit d₁ d₂ d₃ d₄ p q g i := (M.rowTupling p q g).α_unit d₁ d₂ d₃ d₄ i
  α_vcomp d₁ d₂ d₃ d₄ p q r g g' i j h X Y Z X' Y' Z' := by
    simp only [α_row_eq_col]
    exact (M.colTupling i j h).α_comp d₁ d₂ d₃ d₄ g g' X Y Z X' Y' Z'
  α_vunit d₁ d₂ d₃ d₄ p i j h := by
    simp only [α_row_eq_col]
    exact (M.colTupling i j h).α_unit d₁ d₂ d₃ d₄ p
  σ_comp d₁ d₂ p q g _ _ _ h h' := (M.rowTupling p q g).σ_comp d₁ d₂ h h'
  σ_unit d₁ d₂ p q g i := (M.rowTupling p q g).σ_unit d₁ d₂ i
  σ_vcomp d₁ d₂ p q r g g' i j h X Y X' Y' := by
    simp only [σ_row_eq_col]
    exact (M.colTupling i j h).σ_comp d₁ d₂ g g' X Y X' Y'
  σ_vunit d₁ d₂ p i j h := by
    simp only [σ_row_eq_col]
    exact (M.colTupling i j h).σ_unit d₁ d₂ p
  υ_comp hE d p q g _ _ _ h h' := (M.rowTupling p q g).υ_comp hE d h h'
  υ_unit hE d p q g i := (M.rowTupling p q g).υ_unit hE d i
  υ_vcomp hE d p q r g g' i j h X X' := by
    simp only [υ_row_eq_col]
    exact (M.colTupling i j h).υ_comp hE d g g' X X'
  υ_vunit hE d p i j h := by
    simp only [υ_row_eq_col]
    exact (M.colTupling i j h).υ_unit hE d p
  α_pentagon a b c d e f f' a' b' c' p q g _ _ h :=
    (M.rowTupling p q g).α_pentagon a b c d e f f' a' b' c' h
  σ_hexagon a b c d e f a' b' c' p q g _ _ h :=
    (M.rowTupling p q g).σ_hexagon a b c d e f a' b' c' h
  σ_σ d₁ d₂ p q g _ _ h := (M.rowTupling p q g).σ_σ d₁ d₂ h
  α_υ hE a b c p q g _ _ h := (M.rowTupling p q g).α_υ hE a b c h

/-- The rows of the grid are the level diagrams of the tuplings of rows. -/
theorem grid_level (p q : Q) (g : p ≤ q) : M.grid.level p q g = (M.rowTupling p q g).level :=
  rfl

/-- The columns of the grid are the level diagrams of the tuplings of columns. -/
theorem grid_colLevel (i j : P) (h : i ≤ j) :
    M.grid.colLevel i j h = (M.colTupling i j h).level := by
  refine LevelData.ext_of_heq (fun S ↦ rfl) (fun d ↦ HEq.rfl) (fun hS ↦ HEq.rfl)
    (fun {_ _ _ _ _ _} d₁ d₂ d₃ d₄ {p q} g ↦ ?_) (fun {_ _ _} d₁ d₂ {p q} g ↦ ?_)
    (fun {_ _} hE d {p q} g ↦ ?_)
  · exact heq_of_eq (funext fun X ↦ funext fun Y ↦ funext fun Z ↦
      M.α_row_eq_col h g d₁ d₂ d₃ d₄ X Y Z)
  · exact heq_of_eq (funext fun X ↦ funext fun Y ↦ M.σ_row_eq_col h g d₁ d₂ X Y)
  · exact heq_of_eq (funext fun X ↦ M.υ_row_eq_col h g hE d X)

/-- A tupling with freely generating pure cells at the empty colours gives a Morita grid. -/
theorem isMorita_grid
    (hU : ∀ S, IsColourEmpty S → ∀ p q g i j h (x : BoxTuple B S i j h p q g),
      IsFreeOn k (((M.span S).pure i j h p q g).obj x)) : M.grid.IsMorita where
  plane S := (M.span S).isMorita
  isDeligneProduct d p q g i j h := (M.pairing d).isDeligneProduct i j h p q g
  isFreeOn hS p q g i j h := hU _ hS p q g i j h _

end PlaneTupling

end BraidedDualizability.BrTensModel

end
