import Canon.TangleGeneral.Values.Proofs.CubeShape
import Canon.TangleGeneral.Values.Proofs.Exchange.Configurations
import Canon.TangleGeneral.Values.Proofs.Exchange.Inputs
import Canon.TangleGeneral.Values.Proofs.Exchange.Split
import Canon.TangleGeneral.Values.Proofs.Exchange.Units

/-!
# The exchange step in a solid

In a solid with adjoints two members split at one triple of letters make the corner on the target
of the second handle a universal cap of the edge plane.  It is asked that the rows before the
handles are, in the bottom plane, universal caps over the cuts of their ends, and that the first
handle carries a counit in the edge plane.

## Main results

* `TangleGeneral.Values.IsSolid.mk_mem_capClasses_of_splitTriples`: **the exchange step.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange
open CobordismGeneral.Values (IsCounitSquare)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3}

/-- A universal cap in the bottom plane with the given box, over the given triangle. -/
def HasBottomCap (hZ : IsSolid Z) {a b c : Objects (tripleCells Z)}
    (B : levelPoint ((chainFibre (tripleCells Z)).obj (edgeShape a c)) 1)
    (L : levelPoint ((chainFibre (tripleCells Z)).obj
      (pairShape hZ.isTripleSegal a b c).shape) 0) : Prop :=
  ∃ y : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (bottomPlane Z)) _⦋0⦌,
    SSet.π₀.mk y ∈ capClasses hZ.isPlane_bottomPlane ∧
    imageAt (bottomCells Z).inv (mapPoint (chainForget (edgeShape a c)) B) = capBox y ∧
    mapPoint (bottomCells Z).inv
      (mapPoint (chainForget (pairShape hZ.isTripleSegal a b c).shape) L) = capTop y

namespace IsSolid

variable (hZ : IsSolid Z) {mark : Bool → Objects (tripleCells Z)}
  (D : WordPoints (tripleCells Z) mark) {x y : Bool}
  (hf : IsAlternating x y 1) (hh : IsAlternating y x 1)

/-- The letters of a word system of a solid. -/
abbrev words := D.wordSystem hZ.isTripleSegal

include hZ in
/-- **The exchange step in a solid.** The members are split at one triple of letters, the rows
before their handles are universal caps in the bottom plane and the first handle carries a
counit; then a corner joined to one with the box and triangle of the second handle is a
universal cap. -/
theorem mk_mem_capClasses_of_splitTriples (hA₁ : AdmitsAdjoints 1 Z) (hA₂ : AdmitsAdjoints 2 Z)
    {R : RawRows ((hZ.words D).pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3))}
    {R' : RawRows ((hZ.words D).pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3))}
    {S : SplitAfter R (markTriple hZ.isTripleSegal mark y x y x).outerLeft 1
      (letterTriple hZ.isTripleSegal (hZ.words D) hf hh).triple}
    {S' : SplitAfter R' (markTriple hZ.isTripleSegal mark y x y x).outerRight 0
      (letterTriple hZ.isTripleSegal (hZ.words D) hf hh).triple}
    (T : SplitBefore S (markTriple hZ.isTripleSegal mark y x y x).outerRight
      ((hZ.words D).pair hh (IsAlternating.zero x) rfl))
    (T' : SplitBefore S' (markTriple hZ.isTripleSegal mark y x y x).outerLeft
      ((hZ.words D).pair (IsAlternating.zero y) hh rfl))
    (Γ : SSet.Edge R.whole R'.whole)
    (Γ₃ : SSet.Edge (columnAt 1 S.after) (columnAt 1 S'.after))
    (hΓ : imageAt ((chainFibre (tripleCells Z)).map
        ((markTriple hZ.isTripleSegal mark y x y x).outerLeft ≫
          (markPair hZ.isTripleSegal mark y y x).compMap)) Γ₃.edge = columnAt 1 Γ.edge)
    -- the rows before the handles
    {a₀ : levelPoint ((chainFibre (tripleCells Z)).obj (edgeShape (mark y) (mark x))) 0}
    (hbefore : SSet.π₀.mk (edgeSource _ (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal mark y x x).fstMap) T.square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₀))
    (hu : HasBottomCap hZ
      (edgeSource _ (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal mark y x x).sndMap) T.square))
      (mapPoint ((chainFibre (tripleCells Z)).map
          (markTriple hZ.isTripleSegal mark y x y x).right)
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (S.column 0))))
    {a₀' : levelPoint ((chainFibre (tripleCells Z)).obj (edgeShape (mark y) (mark x))) 0}
    (hbefore' : SSet.π₀.mk (edgeSource _ (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal mark y y x).sndMap) T'.square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₀'))
    (hu' : HasBottomCap hZ
      (edgeSource _ (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal mark y y x).fstMap) T'.square))
      (mapPoint ((chainFibre (tripleCells Z)).map
          (markTriple hZ.isTripleSegal mark y x y x).left)
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (S'.column 0))))
    -- the factors beside the handles
    {o : levelPoint ((chainFibre (tripleCells Z)).obj (edgeShape (mark y) (mark x))) 1}
    (ho : SSet.π₀.mk (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal mark y y x).sndMap) R.handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o))
    {o' : levelPoint ((chainFibre (tripleCells Z)).obj (edgeShape (mark y) (mark x))) 1}
    (ho' : SSet.π₀.mk (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal mark y x x).fstMap) R'.handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o'))
    -- the triangle on the source of the first handle and its curve
    (Δ₁ : HandleTriangle (markPair hZ.isTripleSegal mark y y x)
      (markPair hZ.isTripleSegal mark y y x).sndMap
      ((hZ.words D).pair (IsAlternating.zero y) hh (rfl : 0 + 1 = 1)).pair 0 R.handle
      (faceAt (between (m := 3) 0 1) R.member))
    (hcounit : IsCounitSquare hZ.isPlane_edgePlane.isSegalSpace_row
      hZ.isPlane_edgePlane.isSegalSpace_column
      (imageAt (forgetPlane (mark y) (mark y))
        (imageAt ((chainFibre (tripleCells Z)).map
          (markPair hZ.isTripleSegal mark y y x).fstMap) R.handle))
      (mapPoint (forgetPlane (mark y) (mark y))
        (mapPoint ((chainFibre (tripleCells Z)).map
          (markPair hZ.isTripleSegal mark y y x).fstMap) Δ₁.triangle)))
    -- the triangle on the target of the second handle and its curve
    (Δ₂ : HandleTriangle (markPair hZ.isTripleSegal mark y x x)
      (markPair hZ.isTripleSegal mark y x x).fstMap
      ((hZ.words D).pair hh (IsAlternating.zero x) (rfl : 1 + 0 = 1)).pair 1 R'.handle
      (faceAt (between (m := 3) 0 1) R'.member))
    {c c' : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (edgePlane Z)) _⦋0⦌}
    (hbox : imageAt (forgetPlane (mark x) (mark x)) (imageAt ((chainFibre (tripleCells Z)).map
      (markPair hZ.isTripleSegal mark y x x).sndMap) R'.handle) = capBox c)
    (htop : mapPoint (forgetPlane (mark x) (mark x)) (mapPoint ((chainFibre (tripleCells Z)).map
      (markPair hZ.isTripleSegal mark y x x).sndMap) Δ₂.triangle) = capTop c)
    (hc : SSet.π₀.mk c = SSet.π₀.mk c') :
    SSet.π₀.mk c' ∈ capClasses hZ.isPlane_edgePlane := by
  obtain ⟨q, hq, hqbox, hqtop⟩ := hu
  obtain ⟨q', hq', hqbox', hqtop'⟩ := hu'
  refine hZ.mk_mem_capClasses_of_forget ?_ hbox htop hc
  refine isUnitSquare_of_splitTriples hZ.isTripleSegal hZ.isCompleteSegalSpace_tripleRow
    hZ.rlp_tripleCells_edge (hZ.isAdjointable_tripleCells_edge hA₂) (hZ.words D) hf hh T T'
    Γ Γ₃ hΓ hbefore (fun u p hu hp hm he ↦ ?_) hbefore' (fun u p hu hp hm he ↦ ?_) ho ho' Δ₁
    (hZ.isCounitSquare_chainForget hcounit rfl rfl) Δ₂
    (fun i ↦ rlp_chainFibre_tripleCells hZ.fibrant hZ.segal _ i)
  · refine hZ.exists_zigzags_of_isUniversalCap D hf hh hA₁ hm he.symm ?_ ?_ hq
    · rw [planeBox, hu]; exact hqbox
    · rw [planeTriangle, hp]; exact hqtop
  · refine hZ.exists_zigzags_of_isUniversalCap D hh hf hA₁ hm he.symm ?_ ?_ hq'
    · rw [planeBox, hu]; exact hqbox'
    · rw [planeTriangle, hp]; exact hqtop'

end IsSolid

end TangleGeneral.Values
