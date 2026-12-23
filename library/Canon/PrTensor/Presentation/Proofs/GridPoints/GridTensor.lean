import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Graded
import Canon.PrTensor.Presentation.Proofs.GridPoints.PlaneTensor
import Canon.PrTensor.Presentation.Proofs.GridPoints.RowLevel
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridData

/-!
# Products of points of the planes of a grid

The points of the planes of a grid form a symmetric monoidal category graded by the subsets.

## Main definitions

* `BraidedDualizability.BrTensModel.GridData.pointTensor`: the points of the planes of a grid with
  their products.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel
open ComparisonTheorems.TCPresentation.Points (ColourTensor)

variable {k : Type u} [Field k] {n : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

namespace GridData

variable (L : GridData k n P Q) {T U V TU UV W E S : Fin n → Bool}

/-- The product of points of planes is associative. -/
def pointAssoc (a : IsColourSum T U TU) (b : IsColourSum TU V W) (c : IsColourSum U V UV)
    (d : IsColourSum T UV W) (x : PlanePoint (L.plane T)) (y : PlanePoint (L.plane U))
    (z : PlanePoint (L.plane V)) :
    (L.prod b).point ((L.prod a).point x y) z ≅ (L.prod d).point x ((L.prod c).point y z) :=
  PlanePoint.isoMk
    (fun p q g => (L.level p q g).pointAssoc a b c d (x.row p q g) (y.row p q g) (z.row p q g))
    (fun g g' i j h => ((L.colLevel i j h).pointAssoc a b c d (x.col i j h) (y.col i j h)
      (z.col i j h)).hom.comp_comm g g')
    fun p i j h => ((L.colLevel i j h).pointAssoc a b c d (x.col i j h) (y.col i j h)
      (z.col i j h)).hom.unit_comm p

/-- The product of points of planes is symmetric. -/
def pointSymm (a : IsColourSum T U W) (b : IsColourSum U T W) (x : PlanePoint (L.plane T))
    (y : PlanePoint (L.plane U)) : (L.prod a).point x y ≅ (L.prod b).point y x :=
  PlanePoint.isoMk (fun p q g => (L.level p q g).pointSymm a b (x.row p q g) (y.row p q g))
    (fun g g' i j h =>
      ((L.colLevel i j h).pointSymm a b (x.col i j h) (y.col i j h)).hom.comp_comm g g')
    fun p i j h => ((L.colLevel i j h).pointSymm a b (x.col i j h) (y.col i j h)).hom.unit_comm p

/-- The product of a unit point with a point of a plane is this point. -/
def pointUnitor (hE : IsColourEmpty E) (a : IsColourSum E S S) (x : PlanePoint (L.plane S)) :
    (L.prod a).point (L.one hE) x ≅ x :=
  PlanePoint.isoMk (fun p q g => (L.level p q g).pointUnitor hE a (x.row p q g))
    (fun g g' i j h => ((L.colLevel i j h).pointUnitor hE a (x.col i j h)).hom.comp_comm g g')
    fun p i j h => ((L.colLevel i j h).pointUnitor hE a (x.col i j h)).hom.unit_comm p

/-- The points of the planes of a grid, with their products. -/
def pointTensor : ColourTensor fun S => PlanePoint (L.plane S) where
  obj s x y := (L.prod s).point x y
  map s _ _ _ _ f g := (L.prod s).pointMap f g
  map_id s _ _ := PlanePoint.hom_ext fun p q g _ _ h => ((L.prod s).row p q g).map_id h _ _
  map_comp s _ _ _ _ _ _ _ _ _ _ := PlanePoint.hom_ext fun p q e _ _ h =>
    (((L.prod s).row p q e).map_comp h _ _ _ _).symm
  one hE := L.one hE
  α a b c d x y z := L.pointAssoc a b c d x y z
  σ a b x y := L.pointSymm a b x y
  υ hE a x := L.pointUnitor hE a x
  α_naturality a b c d _ _ f _ _ g _ _ e := PlanePoint.hom_ext fun _ _ l _ _ h =>
    L.α_naturality a b c d l h (f.box h l) (g.box h l) (e.box h l)
  σ_naturality a b _ _ f _ _ g := PlanePoint.hom_ext fun _ _ l _ _ h =>
    L.σ_naturality a b l h (f.box h l) (g.box h l)
  υ_naturality hE a _ _ f := PlanePoint.hom_ext fun _ _ l _ _ h =>
    L.υ_naturality hE a l h (f.box h l)
  pentagon a b c d e f g p q r x y z o := PlanePoint.hom_ext fun _ _ l _ _ h =>
    L.α_pentagon a b c d e f g p q r l h (x.cell _ _ h _ _ l) (y.cell _ _ h _ _ l)
      (z.cell _ _ h _ _ l) (o.cell _ _ h _ _ l)
  hexagon a b c d e f g p q x y z := PlanePoint.hom_ext fun _ _ l _ _ h =>
    L.σ_hexagon a b c d e f g p q l h (x.cell _ _ h _ _ l) (y.cell _ _ h _ _ l)
      (z.cell _ _ h _ _ l)
  σ_σ a b x y := PlanePoint.hom_ext fun _ _ l _ _ h =>
    L.σ_σ a b l h (x.cell _ _ h _ _ l) (y.cell _ _ h _ _ l)
  α_υ hE a b c x y := PlanePoint.hom_ext fun _ _ l _ _ h =>
    L.α_υ hE a b c l h (x.cell _ _ h _ _ l) (y.cell _ _ h _ _ l)

end GridData

end BraidedDualizability.BrTensModel
