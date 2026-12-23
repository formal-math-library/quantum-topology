import Canon.PrTensor.Presentation.Proofs.Model.UnitIcon
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridHom

/-!
# Icons of morphisms of grids over the empty colour

When the unit cells generate freely, an icon over an empty colour is forced by the comparisons of
unit cells; it exists, being made by rows and agreeing with the one made by columns on every box,
and it commutes with the comparisons of products having an empty factor.

## Main results

* `BraidedDualizability.BrTensModel.GridHom.exists_unit_icon`: existence.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {L L' : GridData k m P Q}

/-- The unit cells of a grid generate their categories freely. -/
def GridData.IsUnitGrid (L : GridData k m P Q) : Prop :=
  ∀ p q g, (L.level p q g).IsUnitCollage

/-- Then they do on every column. -/
theorem GridData.IsUnitGrid.colLevel (hL : L.IsUnitGrid) (i j : P) (h : i ≤ j) :
    (L.colLevel i j h).IsUnitCollage :=
  fun hS p q g ↦ hL p q g hS i j h

namespace GridHom

variable {F G : GridHom L L'}

/-- Icons over an empty colour which commute with the comparisons of unit cells are equal. -/
theorem app_ext_of_isUnitGrid (hL : L.IsUnitGrid) {S : Fin m → Bool} (hS : IsColourEmpty S)
    {α β : F.hom S ⟶ G.hom S}
    (hα : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j), (F.oneIso hS g h).hom ≫
      PlaneHom.Icon.cellApp α g h ((L.one hS).cell i j h p q g) = (G.oneIso hS g h).hom)
    (hβ : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j), (F.oneIso hS g h).hom ≫
      PlaneHom.Icon.cellApp β g h ((L.one hS).cell i j h p q g) = (G.oneIso hS g h).hom) :
    α = β :=
  PlaneHom.hom_ext fun p q g ↦
    LevelHom.app_ext_of_isUnitCollage (F := F.row p q g) (G := G.row p q g) (hL p q g) hS
      fun i j h ↦ (cancel_epi (F.oneIso hS g h).hom).1 ((hα g h).trans (hβ g h).symm)

/-- Some icon over an empty colour commutes with the comparisons of unit cells. -/
theorem exists_unit_icon (hL : L.IsUnitGrid) {S : Fin m → Bool} (hS : IsColourEmpty S)
    (F G : GridHom L L') :
    ∃ η : F.hom S ⟶ G.hom S, ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j),
      (F.oneIso hS g h).hom ≫ PlaneHom.Icon.cellApp η g h ((L.one hS).cell i j h p q g) =
        (G.oneIso hS g h).hom := by
  choose r hr using fun p q g ↦
    LevelHom.exists_unit_icon (hL p q g) hS (F.row p q g) (G.row p q g)
  choose c hc using fun i j h ↦
    LevelHom.exists_unit_icon (hL.colLevel i j h) hS (F.col i j h) (G.col i j h)
  have key : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : (L.plane S).Cell i j h p q g),
      ((r p q g).app i j h).app X = ((c i j h).app p q g).app X := fun {p q} g {i j} h X ↦ by
    refine LevelData.IsUnitCollage.app_eq (hL p q g) hS h
      (((F.hom S).row p q g).cocontinuous i j h) (((G.hom S).row p q g).cocontinuous i j h)
      ((r p q g).app i j h).app ((c i j h).app p q g).app
      (fun v ↦ ((r p q g).app i j h).naturality v) (fun v ↦ ((c i j h).app p q g).naturality v)
      ?_ X
    exact (cancel_epi (F.oneIso hS g h).hom).1 ((hr p q g i j h).trans (hc i j h p q g).symm)
  refine ⟨{ app := r, vμ_comm := fun {p q r'} g g' {i j} h X Y ↦ ?_,
            vε_comm := fun p {i j} h ↦ ?_ }, fun {p q} g {i j} h ↦ hr p q g i j h⟩
  · rw [key g h X, key g' h Y, key (g.trans g') h]
    exact CollageHom.Icon.μ_comm (c i j h) g g' X Y |>.trans (Category.assoc _ _ _).symm
  · rw [key le_rfl h]
    exact CollageHom.Icon.ε_comm (c i j h) p

variable (η : ∀ T : Fin m → Bool, F.hom T ⟶ G.hom T)

/-- Components over an empty colour that commute with the comparisons of units commute with the
comparisons of products from the left. -/
theorem ν_comm_of_isColourEmpty_left (hL : L.IsUnitGrid) {E S : Fin m → Bool}
    (hE : IsColourEmpty E) (s : IsColourSum E S S) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (hη : (F.oneIso hE g h).hom ≫ PlaneHom.Icon.cellApp (η E) g h
      ((L.one hE).cell i j h p q g) = (G.oneIso hE g h).hom)
    (X : (L.plane E).Cell i j h p q g) (Y : (L.plane S).Cell i j h p q g) :
    (F.ν s g h X Y).hom ≫ PlaneHom.Icon.cellApp (η S) g h (L.times s g h X Y) =
      (L'.prod s).map g h (PlaneHom.Icon.cellApp (η E) g h X)
        (PlaneHom.Icon.cellApp (η S) g h Y) ≫ (G.ν s g h X Y).hom :=
  LevelHom.ν_comm_of_isColourEmpty_left (F := F.row p q g) (G := G.row p q g)
    (fun T ↦ (η T).app p q g) (hL p q g) hE s h hη X Y

/-- Components over an empty colour that commute with the comparisons of units commute with the
comparisons of products from the right. -/
theorem ν_comm_of_isColourEmpty_right (hL : L.IsUnitGrid) {E S : Fin m → Bool}
    (hE : IsColourEmpty E) (s : IsColourSum S E S) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (hη : (F.oneIso hE g h).hom ≫ PlaneHom.Icon.cellApp (η E) g h
      ((L.one hE).cell i j h p q g) = (G.oneIso hE g h).hom)
    (Y : (L.plane S).Cell i j h p q g) (X : (L.plane E).Cell i j h p q g) :
    (F.ν s g h Y X).hom ≫ PlaneHom.Icon.cellApp (η S) g h (L.times s g h Y X) =
      (L'.prod s).map g h (PlaneHom.Icon.cellApp (η S) g h Y)
        (PlaneHom.Icon.cellApp (η E) g h X) ≫ (G.ν s g h Y X).hom :=
  LevelHom.ν_comm_of_isColourEmpty_right (F := F.row p q g) (G := G.row p q g)
    (fun T ↦ (η T).app p q g) (hL p q g) hE s h hη Y X

end GridHom

end BraidedDualizability.BrTensModel

end
