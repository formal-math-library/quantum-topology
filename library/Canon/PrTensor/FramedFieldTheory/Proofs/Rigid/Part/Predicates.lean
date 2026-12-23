/-
The valid 1-cells and good 2-cells of the marked part of a pointed presented space.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellMarks
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PowerValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedSpace

/-!
# Valid and good cells of the marked part

The marked part of a pointed presented space has at each face in the second direction of a cell a
marking of the chain of its vertices, so a pointing of 1-cells between any two of them. A marked
1-cell is valid when this pointing of its pinned cell is, and a marked 2-cell is good when its
pinned cell is good for the pointings of its two sides.

* `BraidedDualizability.RigidField.underCell`: the pointed cell under a marked one.
* `BraidedDualizability.RigidField.markClassAt`: the pointing of a face, as an arrow.
* `BraidedDualizability.RigidField.validMarked`, `goodMarked`: the classes at `⟨1⟩`.
* `BraidedDualizability.RigidField.isValidCell_of_mem`, `isGoodCell_of_mem`: forgetting markings.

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

variable (hA : IsSymmetricMonoidal A)

/-- The markings form a covering. -/
theorem isCovering_pointedMarks (x : SegalGamma × SimplexCategoryᵒᵖ) :
    IsCovering
      ((markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)).app x) :=
  isCovering_markingsProj (isTransported_readingMarks fun m => (hA.1 m).1) x

/-- The pointed cell under a marked cell at `⟨1⟩`. -/
def underCell {K : Fin 4 → SimplexCategory}
    (w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    (((pointed P hP R).obj (1 : ℕ)).obj (op K)) _⦋0⦌ :=
  (((markedSpaceι P hP R hA).app (1 : ℕ)).app (op K)).app (op ⦋0⦌) w

/-- `cellMark` for a marked part of a space of four directions, read in dimension `4` as the
spaces of `markedSpace` are. -/
abbrev cellMarkFour {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    {M : SegalGamma × SimplexCategoryᵒᵖ ⥤ SSet.{u + 1}} {p : M ⟶ rowObjects (n := 2) B}
    (hp : ∀ x, IsCovering (p.app x)) {m : SegalGamma} {K : Fin 4 → SimplexCategory}
    (w : (Functor.obj (C := (Fin 4 → SimplexCategory)ᵒᵖ)
      (Functor.obj (D := NUpleSimplicialSpace.{u + 1} 4) (markedPart (n := 2) B p) m)
      (op K)) _⦋0⦌)
    (v : Fin ((K 1).len + 1)) : (M.obj (m, op (K 0))) _⦋0⦌ :=
  cellMark (n := 2) (B := B) (p := p) (j := m) (K := K) hp w v

/-- The pointing between two vertices of a face, as an arrow. -/
def markClassAt {m : SegalGamma} {K : Fin 4 → SimplexCategory}
    (w : (((markedSpace P hP R hA).obj m).obj (op K)) _⦋0⦌) (v : Fin ((K 1).len + 1))
    (i j : Fin ((K 0).len + 1)) (hij : i ≤ j) : HoArrow ((pinned ((A.obj m).cells 1)) _⦋1⦌) :=
  markArrow (x := ((m, op (K 0)), op ⦋0⦌)) (fun m => (hA.1 m).1)
    (cellMarkFour (isCovering_pointedMarks P hP R hA) w v) FFT.pointVertexZero i j hij

/-- The marked 1-cells at `⟨1⟩` whose pointing is valid. -/
def validMarked : Set ((((markedSpace P hP R hA).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌) :=
  {w | ∃ f : vertexEnd P hP R (underCell P hP R hA (K := arrShape) w) 0 ⟶
        vertexEnd P hP R (underCell P hP R hA (K := arrShape) w) 1,
    f.edge = repointedPin (underCell P hP R hA (K := arrShape) w) ∧
      ∃ π : unitArr P hP (vertexPointAt P hP R (underCell P hP R hA (K := arrShape) w) 1) ⟶
          unitArr P hP (vertexPointAt P hP R (underCell P hP R hA (K := arrShape) w) 0) ≫ f,
        HoPoint.arrow π =
            markClassAt P hP R hA (K := arrShape) w (0 : Fin 1) (0 : Fin 2) 1 (Fin.zero_le _) ∧
          IsValid P (markedComparison P.complete) R π}

/-- The marked 2-cells at `⟨1⟩` that are good for the pointings of their sides. -/
def goodMarked : Set ((((markedSpace P hP R hA).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌) :=
  {w | ∃ (f f' : vertexEnd P hP R (underCell P hP R hA (K := squareShape) w) 0 ⟶
        vertexEnd P hP R (underCell P hP R hA (K := squareShape) w) 1) (μ : f ⟶ f')
      (π : unitArr P hP (vertexPointAt P hP R (underCell P hP R hA (K := squareShape) w) 1) ⟶
        unitArr P hP (vertexPointAt P hP R (underCell P hP R hA (K := squareShape) w) 0) ≫ f)
      (σ : unitArr P hP (vertexPointAt P hP R (underCell P hP R hA (K := squareShape) w) 1) ⟶
        unitArr P hP (vertexPointAt P hP R (underCell P hP R hA (K := squareShape) w) 0) ≫ f'),
      HoPoint.arrow μ = HoArrow.ofEdge
            (repointedPin (underCell P hP R hA (K := squareShape) w)) ∧
        HoPoint.arrow π =
            markClassAt P hP R hA (K := squareShape) w (0 : Fin 2) (0 : Fin 2) 1 (Fin.zero_le _) ∧
        HoPoint.arrow σ =
            markClassAt P hP R hA (K := squareShape) w (1 : Fin 2) (0 : Fin 2) 1 (Fin.zero_le _) ∧
        IsGood P (markedComparison P.complete) R π σ
          (unitArr P hP (vertexPointAt P hP R (underCell P hP R hA (K := squareShape) w) 0) ◁ μ)}

variable {P hP R hA}

/-- A valid marked 1-cell lies over a valid one. -/
theorem isValidCell_of_mem
    {w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌}
    (h : w ∈ validMarked P hP R hA) :
    IsValidCell P hP R (underCell P hP R hA (K := arrShape) w) := by
  obtain ⟨f, hf, π, -, hπ⟩ := h
  exact ⟨f, hf, π, hπ⟩

/-- A good marked 2-cell lies over a good one. -/
theorem isGoodCell_of_mem
    {w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌}
    (h : w ∈ goodMarked P hP R hA) :
    IsGoodCell P hP R (underCell P hP R hA (K := squareShape) w) := by
  obtain ⟨f, f', μ, π, σ, hμ, -, -, hg⟩ := h
  exact ⟨f, f', μ, π, σ, hμ, hg⟩

end BraidedDualizability.RigidField

end
