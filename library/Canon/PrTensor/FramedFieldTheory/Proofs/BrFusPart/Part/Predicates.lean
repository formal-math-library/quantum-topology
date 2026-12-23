/-
The cells of the part of a presented space over a sub-4-category of pointed cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedReading
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Points
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Basic

/-!
# Valid 1-cells and good 2-cells of a pointed presented space

Let the objects of a presented space `A` carry points over a sub-4-category `R`. A cell of the
repointed space at `⟨1⟩` is read as a pinned cell of `A⟨1⟩` between the ends of the points of its
vertices. A 1-cell is valid when some pointing of it between these points is valid; a 2-cell is
good when it is good for some pointings of its sides. At `⟨m⟩` both ask this of every image at
`⟨1⟩`.

* `BraidedDualizability.RigidField.pointed`, `vertexPointAt`: the repointed space and its points.
* `BraidedDualizability.RigidField.IsValidCell`, `IsGoodCell`: the cells at `⟨1⟩`.
* `BraidedDualizability.RigidField.IsValidCellAt`, `IsGoodCellAt`: the cells at `⟨m⟩`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {e : (A.obj (0 : ℕ)).Obj}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (R : SubBrTens k)

/-- The presented space with the points over `R` as objects. -/
abbrev pointed : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4 :=
  repointed (n := 2 + 1) A (pointSpaceTarget P hP R)

/-- The index of 1-cells. -/
abbrev arrShape : Fin 4 → SimplexCategory :=
  cellIndex 2 ⦋1⦌ ⦋0⦌

/-- The index of 2-cells. -/
abbrev squareShape : Fin 4 → SimplexCategory :=
  cellIndex 2 ⦋1⦌ ⦋1⦌

/-- The point at a vertex of a cell at `⟨1⟩`. -/
abbrev vertexPointAt {a b : ℕ}
    (z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌ :=
  ((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) (repointedObject z v)

/-- The end of the point at a vertex of a cell at `⟨1⟩`. -/
abbrev vertexEnd {a b : ℕ}
    (z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    levelHomotopyBicat P.complete.1.1 :=
  ⟨pointEnd (vertexPointAt P hP R z v)⟩

/-- The pinned 1-cell of a 1-cell has a valid pointing between the points of its ends. -/
def IsValidCell (z : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌) : Prop :=
  ∃ f : vertexEnd P hP R z 0 ⟶ vertexEnd P hP R z 1, f.edge = repointedPin z ∧
    ∃ π : unitArr P hP (vertexPointAt P hP R z 1) ⟶ unitArr P hP (vertexPointAt P hP R z 0) ≫ f,
      IsValid P (markedComparison P.complete) R π

/-- The pinned 2-cell of a 2-cell is good for some pointings of its sides. -/
def IsGoodCell (z : (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌) : Prop :=
  ∃ (f f' : vertexEnd P hP R z 0 ⟶ vertexEnd P hP R z 1) (μ : f ⟶ f')
    (π : unitArr P hP (vertexPointAt P hP R z 1) ⟶ unitArr P hP (vertexPointAt P hP R z 0) ≫ f)
    (σ : unitArr P hP (vertexPointAt P hP R z 1) ⟶ unitArr P hP (vertexPointAt P hP R z 0) ≫ f'),
      HoPoint.arrow μ = HoArrow.ofEdge (repointedPin z) ∧
        IsGood P (markedComparison P.complete) R π σ
          (unitArr P hP (vertexPointAt P hP R z 0) ◁ μ)

/-- All images at `⟨1⟩` of the 1-cell are valid. -/
def IsValidCellAt {m : SegalGamma}
    (z : (((pointed P hP R).obj m).obj (op arrShape)) _⦋0⦌) : Prop :=
  ∀ φ : m ⟶ (1 : ℕ),
    IsValidCell P hP R ((((pointed P hP R).map φ).app (op arrShape)).app (op ⦋0⦌) z)

/-- All images at `⟨1⟩` of the 2-cell are good. -/
def IsGoodCellAt {m : SegalGamma}
    (z : (((pointed P hP R).obj m).obj (op squareShape)) _⦋0⦌) : Prop :=
  ∀ φ : m ⟶ (1 : ℕ),
    IsGoodCell P hP R ((((pointed P hP R).map φ).app (op squareShape)).app (op ⦋0⦌) z)

variable {P hP R}

/-- The mark of a point is its end. -/
theorem objectMark_pointSpaceTarget {m : SegalGamma} (x : ((pointSpace P hP R).obj m) _⦋0⦌) :
    objectMark (pointSpaceTarget P hP R) m x =
      pointEnd (((pointSpaceι P hP R).app m).app (op ⦋0⦌) x) := by
  show ((A.obj m).map (simplexIndexIso 2 ⦋0⦌).hom.op).app (op ⦋0⦌)
    (((A.obj m).map (simplexIndexIso 2 ⦋0⦌).inv.op).app (op ⦋0⦌) _) = _
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, Iso.hom_inv_id]
  simp
  rfl

end BraidedDualizability.RigidField

end
