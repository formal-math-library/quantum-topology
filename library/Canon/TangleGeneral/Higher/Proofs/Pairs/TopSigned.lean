import Canon.TangleGeneral.Higher.Proofs.Pairs.RowComponents
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopCells

/-!
# The parameters at the top axis with a sign

At the top axis the slope classes leave the sign of the first covector free.  So the parameters
are those of the rows with a sign, and their marks are the top marks of that sign.  Their
components are those of the rows at each sign.  So over the components of the rows it is enough to
look at the turn of a graph and at the reflected one, at each sign.

## Main definitions

* `TangleGeneral.Higher.withSign S`: the parameters with a sign.
* `TangleGeneral.Higher.signedMarks`: **the top marks of either sign.**
* `TangleGeneral.Higher.signedOldCells`: **the old data over the parameters with a sign.**

## Main results

* `TangleGeneral.Higher.mk_signIncl_eq`: their components.
* `TangleGeneral.Higher.forall_component_of_graphFrames`: two members stand for every component.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeOld cubeRegion)
open TangleGeneral.Values (shape)
open CartesianMonoidalCategory (fst)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {S : SSet.{0}}

/-- The parameters with a sign. -/
abbrev withSign (S : SSet.{0}) : SSet.{0} :=
  S ⊗ (Functor.const SimplexCategoryᵒᵖ).obj Bool

/-- The parameters with the sign `b`. -/
def signIncl (S : SSet.{0}) (b : Bool) : S ⟶ withSign S where
  app _ := ↾fun z ↦ (z, b)

/-- Maps given at each sign, as one map. -/
def bySign {Y : SSet.{0}} (f : Bool → (S ⟶ Y)) : withSign S ⟶ Y where
  app L := ↾fun z ↦ (f z.2).app L z.1
  naturality L L' φ := by
    ext ⟨x, b⟩
    exact ConcreteCategory.congr_hom ((f b).naturality φ) x

/-- **The top marks of either sign.** -/
def signedMarks (G : InnerProduct (k + (n + 2)))
    (ι : S ⟶ (rowFrameSet k (n + 1) (Fin.last (n + 1)) : SSet.{0})) :
    withSign S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)) :=
  bySign fun b ↦ topMarks G b ι

/-- They read the models over the rows. -/
theorem readsModels_signedMarks (G : InnerProduct (k + (n + 2)))
    (ι : S ⟶ (rowFrameSet k (n + 1) (Fin.last (n + 1)) : SSet.{0})) :
    ReadsModels (fst S _ ≫ ι) (signedMarks G ι) := fun z s ↦
  readsModels_topMarks G z.2 ι z.1 s

variable (G : InnerProduct (k + (n + 2)))
  (ι : S ⟶ (rowFrameSet k (n + 1) (Fin.last (n + 1)) : SSet.{0}))
  (hle : cubeOld (k + n) ≤ cubeRegion (k + n))

/-- **The old data over the parameters with a sign.** -/
def signedOldCells :
    (shape (cubeOld (k + n))).toDiagram ⋙ tensorRight (withSign S) ⟶
      (markedPart k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)).toDiagram :=
  movingOldCells (fst S _ ≫ ι) (signedMarks G ι) hle (readsModels_signedMarks G ι)

variable {ι}

/-- A component of the parameters with a sign is one of the parameters at that sign. -/
theorem mk_signIncl_eq (a : (withSign S) _⦋0⦌) {a' : S _⦋0⦌}
    (h : SSet.π₀.mk a' = SSet.π₀.mk a.1) :
    SSet.π₀.mk ((signIncl S a.2).app _ a') = SSet.π₀.mk a := by
  have e := congrArg (SSet.mapπ₀ (signIncl S a.2)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e

/-- **Over the rows the members at the turn of a graph and at the reflected one stand for every
component.** -/
theorem forall_component_of_graphFrames {j m : ℕ} {p : Fin (m + 2)}
    {P : (rowFrameSet (j + 1) (m + 1) p : SSet.{0}) _⦋0⦌ → Prop}
    (hg : P (rowVertex (graphRowFrames j p))) (hf : P (rowVertex (flippedRowFrames j p)))
    (a : (rowFrameSet (j + 1) (m + 1) p : SSet.{0}) _⦋0⦌) :
    ∃ a', SSet.π₀.mk a' = SSet.π₀.mk a ∧ P a' :=
  (exists_π₀_mk_eq_graphFrames (SSet.π₀.mk a)).elim (fun h ↦ ⟨_, h.symm, hg⟩)
    fun h ↦ ⟨_, h.symm, hf⟩

end TangleGeneral.Higher

end
