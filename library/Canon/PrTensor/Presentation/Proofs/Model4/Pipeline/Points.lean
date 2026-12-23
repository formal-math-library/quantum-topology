import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteLift
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.OtherDirections
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Chains

/-!
# Points of the spaces of grids

A vertex of the spaces of strings of grids whose restrictions to strings of length zero are
constant chains is a point of the classified spaces, naturally in all indices, and so of the
replaced grids.  Strings of length zero of grids need not be discrete, so other vertices are not.

## Main definitions

* `GridDiagram.constantPointMap`: constant vertices as points of the replaced grids.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Universe MultiSimplicialSpace Canon.GammaSpace

/-- The vertices of a diagram of multi-simplicial spaces. -/
abbrev vertexDiagram {n : ℕ} (X : Canon.GammaSpace.{w} n) :
    Canon.SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ Type w :=
  X ⋙ (evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋0⦌)

/-- Vertices constant along some directions are vertices. -/
def constantInclusion {n : ℕ} (X : Canon.GammaSpace.{w} n) (s : Set (Fin n)) :
    constantPart (vertexDiagram X) s ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ X :=
  { app := fun p ↦ ofVertices (T := (constantPart (vertexDiagram X) s).obj p) (X := X.obj p)
      Subtype.val
    naturality := fun p q u ↦ by
      refine hom_ext_of_discreteSSet fun x ↦ ?_
      refine Eq.trans (ofVertices_app_zero (X := X.obj q) Subtype.val
        (((constantPart (vertexDiagram X) s).map u) x)) ?_
      exact (congrArg ((X.map u).app (op ⦋0⦌)) (ofVertices_app_zero Subtype.val x)).symm }

theorem constantInclusion_app {n : ℕ} (X : Canon.GammaSpace.{w} n) (s : Set (Fin n))
    (p : Canon.SegalGamma × (MultiSimplex n)ᵒᵖ)
    (x : (constantPart (vertexDiagram X) s).obj p) :
    ((constantInclusion X s).app p).app (op ⦋0⦌) x = x.1 :=
  ofVertices_app_zero _ x

namespace GridDiagram

variable (G : GridDiagram.{w})

/-- The objects of the chain of strings of grids at a vertex. -/
def vertexObj {γ : Canon.SegalGamma} {k : MultiSimplex 4}
    (x : (vertexDiagram G.stringSpace).obj (γ, op k)) (i : Fin ((k 3).len + 1)) :
    G.obj (γ, op (k 0), op (k 1), op (k 2)) :=
  ((show ComposableArrows
    (Core (ComposableArrows (G.obj (γ, op (k 0), op (k 1), op (k 2))) (k 3).len)) 0 from x).obj
      0).of.obj i

/-- The index with the length of chains replaced by the first object. -/
def firstObjectMap (k : MultiSimplex 4) : k ⟶ k :=
  Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (𝟙 _)
    (Fin.cases (SimplexCategory.const (k 3) (k 3) 0) fun i ↦ i.elim0)))

theorem toZeroAbove_fromZeroAbove (k : MultiSimplex 4) :
    toZeroAbove 2 k ≫ fromZeroAbove 2 k = firstObjectMap k := funext fun j ↦ by
  show toZeroAbove 2 k j ≫ fromZeroAbove 2 k j = firstObjectMap k j
  by_cases hj : (2 : Fin 4) < j
  · obtain rfl : j = 3 := by omega
    have : Subsingleton (k 3 ⟶ zeroAbove 2 k 3) := by
      rw [show zeroAbove 2 k 3 = ⦋0⦌ from if_pos hj]
      infer_instance
    apply SimplexCategory.Hom.ext
    ext p : 2
    have : Subsingleton (Fin ((zeroAbove 2 k 3).len + 1)) := by
      rw [show zeroAbove 2 k 3 = ⦋0⦌ from if_pos hj]
      exact inferInstanceAs (Subsingleton (Fin 1))
    show (fromZeroAbove 2 k 3).toOrderHom ((toZeroAbove 2 k 3).toOrderHom p) = 0
    refine le_antisymm ?_ (Fin.zero_le _)
    rw [Subsingleton.elim ((toZeroAbove 2 k 3).toOrderHom p) 0]
    simp [fromZeroAbove, hj]
  · rw [toZeroAbove, dif_neg hj, fromZeroAbove, dif_neg hj]
    fin_cases j
    · exact eqToHom_trans _ _
    · exact eqToHom_trans _ _
    · exact eqToHom_trans _ _
    · exact absurd (by decide) hj

/-- The vertices of the spaces of strings of grids that are constant along the lengths of
strings, as discrete spaces. -/
abbrev constantPoints : Canon.GammaSpace.{w} 4 :=
  constantPart (vertexDiagram G.stringSpace) {2} ⋙ Functor.const SimplexCategoryᵒᵖ

/-- Constant vertices as points of the classified strings of grids. -/
noncomputable def classifiedPointMap : G.constantPoints ⟶ G.gridSpace :=
  discreteLift (i := 2)
    (constantInclusion G.stringSpace {2} ≫ InjectiveReplacement.unit G.stringSpace)
    (hasConstantObjects_constantPart _ _ (Set.mem_singleton 2))

/-- Constant vertices as points of the replaced grids. -/
noncomputable def constantPointMap : G.constantPoints ⟶ G.replacedGrids :=
  G.classifiedPointMap ≫ InjectiveReplacement.unit G.gridSpace

end GridDiagram

end BraidedDualizability.BrTensModel
