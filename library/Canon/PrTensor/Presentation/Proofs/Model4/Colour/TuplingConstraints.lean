import Canon.PrTensor.Presentation.Proofs.Model.TupleLevel
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlanePairing
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.SpanPoint
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.TupleUnique

/-!
# The unit and the constraints of a tupling of planes

At an empty colour the pure cells of the empty tuples form a point of the plane of the span, and
on every box the associator, symmetry and unit isomorphism of the tupling of the row are those of
the tupling of the column.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneSpan.point`: the point at an empty colour.

## Main results

* `BraidedDualizability.BrTensModel.PlaneTupling.α_row_eq_col`, `σ_row_eq_col`, `υ_row_eq_col`.
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {B : Fin m → Plane k P Q} {E S T U V TU UV W : Fin m → Bool}

/-- The pure cells of the empty tuples form a point of the plane of a span. -/
def PlaneSpan.point (X : PlaneSpan B E) (hE : IsColourEmpty E) : PlanePoint X.plane where
  row p q g := (X.rowSpan p q g).point hE
  vcompIso g g' _ _ h := ((X.colSpan _ _ h).point hE).compIso g g'
  vunitIso p _ _ h := ((X.colSpan _ _ h).point hE).unitIso p
  vcompIso_assoc g g' g'' _ _ h := ((X.colSpan _ _ h).point hE).compIso_assoc g g' g''
  vcompIso_lu g _ _ h := ((X.colSpan _ _ h).point hE).compIso_lu g
  vcompIso_ru g _ _ h := ((X.colSpan _ _ h).point hE).compIso_ru g
  vcompIso_comp g g' _ _ _ h h' := X.point_interchange hE g g' h h'
  vcompIso_unit g g' i := X.point_unitIso hE g g' i
  vunitIso_comp p _ _ _ h h' := X.point_compIso hE p h h'
  vunitIso_unit p i := X.point_pointUnit hE p i

namespace PlaneTupling

variable (M : PlaneTupling B) {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q)

/-- The associator of the row is that of the column. -/
theorem α_row_eq_col (d₁ : IsColourSum T U TU) (d₂ : IsColourSum TU V W)
    (d₃ : IsColourSum U V UV) (d₄ : IsColourSum T UV W) (X : (M.span T).plane.Cell i j h p q g)
    (Y : (M.span U).plane.Cell i j h p q g) (Z : (M.span V).plane.Cell i j h p q g) :
    (M.rowTupling p q g).α d₁ d₂ d₃ d₄ h X Y Z = (M.colTupling i j h).α d₁ d₂ d₃ d₄ g X Y Z :=
  Iso.ext ((M.rowTupling p q g).α_unique d₁ d₂ d₃ d₄ h
    (fun X Y Z ↦ ((M.colTupling i j h).α d₁ d₂ d₃ d₄ g X Y Z).hom)
    (fun {_ _} f {_ _} e {_ _} e' ↦ (M.colTupling i j h).α_naturality d₁ d₂ d₃ d₄ g f e e')
    (fun x ↦ (M.colTupling i j h).α_pure d₁ d₂ d₃ d₄ g x) X Y Z)

/-- The symmetry of the row is that of the column. -/
theorem σ_row_eq_col (d₁ : IsColourSum T U W) (d₂ : IsColourSum U T W)
    (X : (M.span T).plane.Cell i j h p q g) (Y : (M.span U).plane.Cell i j h p q g) :
    (M.rowTupling p q g).σ d₁ d₂ h X Y = (M.colTupling i j h).σ d₁ d₂ g X Y :=
  Iso.ext ((M.rowTupling p q g).σ_unique d₁ d₂ h
    (fun X Y ↦ ((M.colTupling i j h).σ d₁ d₂ g X Y).hom)
    (fun {_ _} f {_ _} e ↦ (M.colTupling i j h).σ_naturality d₁ d₂ g f e)
    (fun x ↦ (M.colTupling i j h).σ_pure d₁ d₂ g x) X Y)

/-- The unit isomorphism of the row is that of the column. -/
theorem υ_row_eq_col (hE : IsColourEmpty E) (d : IsColourSum E S S)
    (X : (M.span S).plane.Cell i j h p q g) :
    (M.rowTupling p q g).υ hE d h X = (M.colTupling i j h).υ hE d g X :=
  Iso.ext ((M.rowTupling p q g).υ_unique hE d h
    (fun X ↦ ((M.colTupling i j h).υ hE d g X).hom)
    (fun f ↦ (M.colTupling i j h).υ_naturality hE d g f)
    (fun x ↦ (M.colTupling i j h).υ_pure hE d g x) X)

end PlaneTupling

end BraidedDualizability.BrTensModel

end
