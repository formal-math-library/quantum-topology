import Canon.PrTensor.Presentation.Proofs.Model.LevelTwoRestrict
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CanonicalUnits
import Canon.PrTensor.Presentation.Proofs.Model4.Product.GridTwo

/-!
# Levels, restrictions and units of the grid of a product of planes

The rows and the columns of the grid of a product of planes are the diagrams on two points of the
products of rows and of columns. Hence it is Morita for a Deligne–Kelly product of Morita planes,
has canonical units and restricts to the grid of the restricted product.

## Main results

* `BraidedDualizability.BrTensModel.GridData.level_ofProduct`, `GridData.colLevel_ofProduct`;
* `BraidedDualizability.BrTensModel.GridData.isMorita_ofProduct`,
  `GridData.hasCanonicalUnits_ofProduct`, `GridData.pullback_id_ofProduct`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.BrTensModel

open Canon TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B C : Plane k P Q}
  (Φ : PlaneProduct A B C)

section Levels

variable {t u v tu uv w : Option TwoPart} {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)

/-- The rows of the product of a splitting are the products of that splitting for the rows. -/
theorem twoPlaneProd_row (p₁ : TwoSplit t u w) :
    HEq ((twoPlaneProd Φ p₁).row p q g) (twoProd (Φ.row p q g) p₁) := by
  cases p₁ <;> (try casesm* Option TwoPart, TwoPart) <;> rfl

/-- The columns of the product of a splitting are the products of that splitting for the
columns. -/
theorem twoPlaneProd_col (p₁ : TwoSplit t u w) :
    HEq ((twoPlaneProd Φ p₁).col i j h) (twoProd (Φ.col i j h) p₁) := by
  cases p₁ <;> (try casesm* Option TwoPart, TwoPart) <;> rfl

/-- The rows of the point of the empty colour. -/
theorem twoPlaneOne_row (ht : t = none) :
    HEq ((twoPlaneOne A B C ht).row p q g)
      (twoOne (A.row p q g) (B.row p q g) (C.row p q g) ht) := by
  subst ht; rfl

/-- The columns of the point of the empty colour. -/
theorem twoPlaneOne_col (ht : t = none) :
    HEq ((twoPlaneOne A B C ht).col i j h)
      (twoOne (A.col i j h) (B.col i j h) (C.col i j h) ht) := by
  subst ht; rfl

/-- Associativity on a box is that of the row. -/
theorem twoPlaneα_row (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w) (p₃ : TwoSplit u v uv)
    (p₄ : TwoSplit t uv w) :
    HEq (twoPlaneα Φ p₁ p₂ p₃ p₄ g h) (twoα (Φ.row p q g) p₁ p₂ p₃ p₄ h) := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;> (try casesm* Option TwoPart, TwoPart) <;>
    rfl

/-- Associativity on a box is that of the column. -/
theorem twoPlaneα_col (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w) (p₃ : TwoSplit u v uv)
    (p₄ : TwoSplit t uv w) :
    HEq (twoPlaneα Φ p₁ p₂ p₃ p₄ g h) (twoα (Φ.col i j h) p₁ p₂ p₃ p₄ g) := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄ <;> (try casesm* Option TwoPart, TwoPart) <;>
    rfl

/-- Symmetry on a box is that of the row. -/
theorem twoPlaneσ_row (p₁ : TwoSplit t u w) (p₂ : TwoSplit u t w) :
    HEq (twoPlaneσ Φ p₁ p₂ g h) (twoσ (Φ.row p q g) p₁ p₂ h) := by
  cases p₁ <;> cases p₂ <;> (try casesm* Option TwoPart, TwoPart) <;> rfl

/-- Symmetry on a box is that of the column. -/
theorem twoPlaneσ_col (p₁ : TwoSplit t u w) (p₂ : TwoSplit u t w) :
    HEq (twoPlaneσ Φ p₁ p₂ g h) (twoσ (Φ.col i j h) p₁ p₂ g) := by
  cases p₁ <;> cases p₂ <;> (try casesm* Option TwoPart, TwoPart) <;> rfl

/-- The unit isomorphism on a box is that of the row. -/
theorem twoPlaneυ_row (ht : t = none) (p₁ : TwoSplit t u u) :
    HEq (twoPlaneυ Φ ht p₁ g h) (twoυ (Φ.row p q g) ht p₁ h) := by
  subst ht
  cases p₁
  casesm* Option TwoPart, TwoPart <;> rfl

/-- The unit isomorphism on a box is that of the column. -/
theorem twoPlaneυ_col (ht : t = none) (p₁ : TwoSplit t u u) :
    HEq (twoPlaneυ Φ ht p₁ g h) (twoυ (Φ.col i j h) ht p₁ g) := by
  subst ht
  cases p₁
  casesm* Option TwoPart, TwoPart <;> rfl

end Levels

namespace GridData

/-- The rows of the grid of a product of planes are the diagrams of the products of rows. -/
theorem level_ofProduct (p q : Q) (g : p ≤ q) :
    (ofProduct Φ).level p q g = LevelData.ofProduct (Φ.row p q g) :=
  LevelData.ext_of_heq (fun _ ↦ twoPlane_row A B C _ p q g)
    (fun _ ↦ twoPlaneProd_row Φ g _) (fun _ ↦ twoPlaneOne_row g _)
    (fun _ _ _ _ _ _ h ↦ twoPlaneα_row Φ g h _ _ _ _)
    (fun _ _ _ _ h ↦ twoPlaneσ_row Φ g h _ _) fun _ _ _ _ h ↦ twoPlaneυ_row Φ g h _ _

/-- The columns of the grid of a product of planes are the diagrams of the products of columns. -/
theorem colLevel_ofProduct (i j : P) (h : i ≤ j) :
    (ofProduct Φ).colLevel i j h = LevelData.ofProduct (Φ.col i j h) :=
  LevelData.ext_of_heq (fun _ ↦ twoPlane_col A B C _ i j h)
    (fun _ ↦ twoPlaneProd_col Φ h _) (fun _ ↦ twoPlaneOne_col h _)
    (fun _ _ _ _ _ _ g ↦ twoPlaneα_col Φ g h _ _ _ _)
    (fun _ _ _ _ g ↦ twoPlaneσ_col Φ g h _ _) fun _ _ _ _ g ↦ twoPlaneυ_col Φ g h _ _

variable {Φ} in
/-- The grid of a Deligne–Kelly product of Morita planes is one of the Morita 4-category. -/
theorem isMorita_ofProduct (hA : A.IsMorita) (hB : B.IsMorita) (hC : C.IsMorita)
    (hΦ : ∀ p q g i j h, IsDeligneKellyProduct k ((Φ.row p q g).functor i j h)) :
    (ofProduct Φ).IsMorita := by
  refine isMorita_of_levels (fun p q g ↦ ?_) fun i j h ↦ ?_
  · rw [level_ofProduct]
    exact LevelData.isMoritaLevel_ofProduct (hA.row p q g) (hB.row p q g) (hC.row p q g)
      fun i j h ↦ hΦ p q g i j h
  · rw [colLevel_ofProduct]
    exact LevelData.isMoritaLevel_ofProduct (hA.col i j h) (hB.col i j h) (hC.col i j h)
      fun p q g ↦ hΦ p q g i j h

/-- Restrictions of the grid of a product of planes are the grids of the restricted products. -/
theorem pullback_id_ofProduct {P' Q' : Type} [Preorder P'] [Preorder Q'] (f : P' →o P)
    (e : Q' →o Q) :
    (ofProduct Φ).pullback (ColourMap.id 2) f e = ofProduct (Φ.restrict f e) :=
  ext_of_levels (fun _ ↦ twoPlane_restrict A B C f e _)
    (fun p q g ↦ by
      rw [level_pullback, level_ofProduct, level_ofProduct, LevelData.pullback_id_ofProduct]
      rfl)
    fun i j h ↦ by
      rw [colLevel_pullback, colLevel_ofProduct, colLevel_ofProduct,
        LevelData.pullback_id_ofProduct]
      rfl

/-- The grid of a product of planes has canonical units. -/
theorem hasCanonicalUnits_ofProduct : (ofProduct Φ).HasCanonicalUnits where
  plane_empty {S} hS := by
    change twoPlane A B C (twoColour S) = _
    rw [twoColour_eq_none hS]
    rfl
  level p q g := by
    rw [level_ofProduct]
    exact LevelData.hasCanonicalUnits_ofProduct _
  colLevel i j h := by
    rw [colLevel_ofProduct]
    exact LevelData.hasCanonicalUnits_ofProduct _

end GridData

end BraidedDualizability.BrTensModel

end
