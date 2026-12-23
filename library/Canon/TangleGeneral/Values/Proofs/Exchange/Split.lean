import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SplitPins
import Canon.TangleGeneral.Values.Proofs.Exchange.Principle

/-!
# A unit square from two members split at triples

The exchange principle, with the pins chosen from the values of the two members.  Two members with
wholes joined by a path are split at triples, the handle of the lower index first in one and that
of the higher index second in the other; the target of a unit is pinned as the composite of pins
in two parts, since pins of the composite alone could be turned by any automorphism of it.  As in
the principle nothing is asked of the first direction beyond the Segal conditions.

## Main results

* `TangleGeneral.Values.isUnitSquare_of_splitMembers`
* `TangleGeneral.Values.isUnitSquare_of_splitTriples`: both members split at one triple of letters.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange
open CobordismGeneral.Values (IsCounitSquare)
open scoped Bicategory

noncomputable section

namespace TangleGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  (hW : IsTripleSegal W) (hc : ∀ k a, IsCompleteSegalSpace ((W.obj k).obj a))
  (hrlp : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((W.obj (op ⦋1⦌) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
  (hA : ∀ e, IsAdjointable (W.obj (op ⦋1⦌)) e)

/-- The pairs at three of the objects of a word system. -/
abbrev markPair {β : Type} (mark : β → Objects W) (a b c : β) :=
  pairShape hW (mark a) (mark b) (mark c)

/-- The triples at four of the objects of a word system. -/
abbrev markTriple {β : Type} (mark : β → Objects W) (a b c d : β) :=
  tripleShape hW (mark a) (mark b) (mark c) (mark d)

variable {mark : Bool → Objects W}
  (D : WordSystem (isSegalFamily_chainFibre hW) (fun a b => edgeShape (mark a) (mark b))
    (fun a b c => markPair hW mark a b c)
    (fun a b c d => markTriple hW mark a b c d))
  {x y : Bool} (hf : IsAlternating x y 1) (hh : IsAlternating y x 1)

include hc hrlp hA in
/-- **Two members split at triples give a unit square.** The handle of the first is a counit by a
triangle on its source, the rows before the handles are units of dualities, and each first short
edge of the two triangles closes the row before to a curve in the component of a degenerate edge;
then the second handle carries a unit over the triangle on its target. -/
theorem isUnitSquare_of_splitMembers
    {R : RawRows (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3))}
    {R' : RawRows (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3))}
    {k₃ : ChainShape (Objects W)} {x₃ : ShapeBicat (isSegalFamily_chainFibre hW) k₃}
    {q : k₃ ⟶ (markPair hW mark y y x).shape}
    {q' : k₃ ⟶ (markPair hW mark y x x).shape}
    {S : SplitAfter R q 1 x₃} {S' : SplitAfter R' q' 0 x₃}
    {p : k₃ ⟶ (markPair hW mark y x x).shape}
    {p' : k₃ ⟶ (markPair hW mark y y x).shape}
    (T : SplitBefore S p (D.pair hh (IsAlternating.zero x) rfl))
    (T' : SplitBefore S' p' (D.pair (IsAlternating.zero y) hh rfl))
    (hcol : ∀ i : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((((chainFibre W).obj k₃) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op))
    (he : q ≫ (markPair hW mark y y x).compMap =
      p ≫ (markPair hW mark y x x).compMap)
    (he' : q' ≫ (markPair hW mark y x x).compMap =
      p' ≫ (markPair hW mark y y x).compMap)
    (hee' : q ≫ (markPair hW mark y y x).compMap =
      q' ≫ (markPair hW mark y x x).compMap)
    (hq : (shapeMap (isSegalFamily_chainFibre hW) q).obj x₃ =
        (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3)).pair)
    (hq' : (shapeMap (isSegalFamily_chainFibre hW) q').obj x₃ =
        (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3)).pair)
    (hp : (shapeMap (isSegalFamily_chainFibre hW) p).obj x₃ =
        (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3)).pair)
    (hp' : (shapeMap (isSegalFamily_chainFibre hW) p').obj x₃ =
        (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3)).pair)
    {r : k₃ ⟶ (markPair hW mark x y x).shape}
    (hr : p ≫ (markPair hW mark y x x).sndMap = r ≫ (markPair hW mark x y x).compMap)
    (hrx : (shapeMap (isSegalFamily_chainFibre hW) r).obj x₃ =
      (D.pair hf hh (rfl : 1 + 1 = 2)).pair)
    {r' : k₃ ⟶ (markPair hW mark y x y).shape}
    (hr' : p' ≫ (markPair hW mark y y x).fstMap = r' ≫ (markPair hW mark y x y).compMap)
    (hrx' : (shapeMap (isSegalFamily_chainFibre hW) r').obj x₃ =
      (D.pair hh hf (rfl : 1 + 1 = 2)).pair)
    (Γ : SSet.Edge R.whole R'.whole)
    (Γ₃ : SSet.Edge (columnAt 1 S.after) (columnAt 1 S'.after))
    (hΓ : imageAt ((chainFibre W).map (q ≫ (markPair hW mark y y x).compMap)) Γ₃.edge =
      columnAt 1 Γ.edge)
    -- the rows before the handles
    {a₀ : levelPoint ((chainFibre W).obj (edgeShape (mark y) (mark x))) 0}
    (hbefore : SSet.π₀.mk
        (edgeSource _ (imageAt ((chainFibre W).map (markPair hW mark y x x).fstMap) T.square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₀))
    (hu : ∀ (u : D.empty x ⟶ D.loop hf hh)
        (c : levelPoint (pinned ((chainFibre W).obj (markPair hW mark x y x).shape)) 0),
      mapPoint (pinnedι _) u.edge = edgeSource _
          (imageAt ((chainFibre W).map (markPair hW mark y x x).sndMap) T.square) →
      mapPoint (pinnedι _) c =
          mapPoint ((chainFibre W).map r)
            (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (S.column 0)) →
      markOf (pinnedMark _) c = (D.pair hf hh (rfl : 1 + 1 = 2)).pair.mark →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) u.edge =
          mapPoint (pinnedMap ((chainFibre W).map (markPair hW mark x y x).compMap)) c →
      ∃ v₀, Nonempty (D.Zigzags hf hh u v₀))
    {a₀' : levelPoint ((chainFibre W).obj (edgeShape (mark y) (mark x))) 0}
    (hbefore' : SSet.π₀.mk
        (edgeSource _ (imageAt ((chainFibre W).map (markPair hW mark y y x).sndMap) T'.square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₀'))
    (hu' : ∀ (u' : D.empty y ⟶ D.loop hh hf)
        (c : levelPoint (pinned ((chainFibre W).obj (markPair hW mark y x y).shape)) 0),
      mapPoint (pinnedι _) u'.edge = edgeSource _
          (imageAt ((chainFibre W).map (markPair hW mark y y x).fstMap) T'.square) →
      mapPoint (pinnedι _) c =
          mapPoint ((chainFibre W).map r')
            (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (S'.column 0)) →
      markOf (pinnedMark _) c = (D.pair hh hf (rfl : 1 + 1 = 2)).pair.mark →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) u'.edge =
          mapPoint (pinnedMap ((chainFibre W).map (markPair hW mark y x y).compMap)) c →
      ∃ v₀, Nonempty (D.Zigzags hh hf u' v₀))
    -- the factors beside the handles
    {o : levelPoint ((chainFibre W).obj (edgeShape (mark y) (mark x))) 1}
    (ho : SSet.π₀.mk (imageAt ((chainFibre W).map (markPair hW mark y y x).sndMap) R.handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o))
    {o' : levelPoint ((chainFibre W).obj (edgeShape (mark y) (mark x))) 1}
    (ho' : SSet.π₀.mk (imageAt ((chainFibre W).map (markPair hW mark y x x).fstMap) R'.handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o'))
    -- the triangle on the source of the first handle and its curve
    (Δ₁ : HandleTriangle (markPair hW mark y y x) (markPair hW mark y y x).sndMap
      (D.pair (IsAlternating.zero y) hh (rfl : 0 + 1 = 1)).pair 0 R.handle
      (faceAt (between (m := 3) 0 1) R.member))
    (hcounit : IsCounitSquare (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌))
      (imageAt (chainForget (edgeShape (mark y) (mark y)))
        (imageAt ((chainFibre W).map (markPair hW mark y y x).fstMap) R.handle))
      (mapPoint (chainForget (edgeShape (mark y) (mark y)))
        (mapPoint ((chainFibre W).map (markPair hW mark y y x).fstMap) Δ₁.triangle)))
    -- the triangle on the target of the second handle and its curve
    (Δ₂ : HandleTriangle (markPair hW mark y x x) (markPair hW mark y x x).fstMap
      (D.pair hh (IsAlternating.zero x) (rfl : 1 + 0 = 1)).pair 1 R'.handle
      (faceAt (between (m := 3) 0 1) R'.member))
    :
    IsUnitSquare (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌))
      (imageAt (chainForget (edgeShape (mark x) (mark x)))
        (imageAt ((chainFibre W).map (markPair hW mark y x x).sndMap) R'.handle))
      (mapPoint (chainForget (edgeShape (mark x) (mark x)))
        (mapPoint ((chainFibre W).map (markPair hW mark y x x).sndMap) Δ₂.triangle)) := by
  obtain ⟨P, P', hwhole⟩ := exists_splitPins_pair (T := T) (T' := T')
    (w' := D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3))
    (v' := D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3)) hcol he he' hee' hq hp hq' hp' Γ Γ₃ hΓ
  -- the rows before the handles
  let hY := isSegalFamily_chainFibre hW
  obtain ⟨δ, hδ, ⟨i⟩⟩ := P.exists_before_whiskLeft hbefore
  obtain ⟨ε, hε, ⟨i'⟩⟩ := P'.exists_before_whiskRight hbefore'
  let u : D.empty x ⟶ D.loop hf hh :=
    (imageHom hY (markPair hW mark y x x).sndMap
    (D.pair hh (IsAlternating.zero x) rfl).snd_eq
    (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3)).snd_eq).obj P.row
  let u' : D.empty y ⟶ D.loop hh hf :=
    (imageHom hY (markPair hW mark y y x).fstMap
    (D.pair (IsAlternating.zero y) hh rfl).fst_eq
    (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3)).fst_eq).obj P'.row
  -- their targets are composites of pins in two parts
  let cu := mapPoint (pinnedMap ((chainFibre W).map r))
    (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) (P.pins 0))
  let cu' := mapPoint (pinnedMap ((chainFibre W).map r'))
    (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) (P'.pins 0))
  obtain ⟨v₀, ⟨z⟩⟩ := hu u cu
    ((mapPoint_imageHom_row _ _ _ P.square P.edge_row).trans
      (congrArg (fun t => edgeSource _ (imageAt _ t)) P.image_square))
    ((imageAt_pinnedι_map r _).trans (congrArg _ ((rowAt_imageAt _ _ _).symm.trans
      (congrArg (rowAt _) (P.image_pins 0)))))
    ((columnMark_imageAt _ _).trans ((congrArg _ ((columnMark_rowAt _ _).trans
      (P.mark_pins 0))).trans (congrArg MarkedBicat.mark hrx)))
    (vertex_imageHom_row_pins P.edge_row P.columnAt_square hr)
  obtain ⟨v₀', ⟨z'⟩⟩ := hu' u' cu'
    ((mapPoint_imageHom_row _ _ _ P'.square P'.edge_row).trans
      (congrArg (fun t => edgeSource _ (imageAt _ t)) P'.image_square))
    ((imageAt_pinnedι_map r' _).trans (congrArg _ ((rowAt_imageAt _ _ _).symm.trans
      (congrArg (rowAt _) (P'.image_pins 0)))))
    ((columnMark_imageAt _ _).trans ((congrArg _ ((columnMark_rowAt _ _).trans
      (P'.mark_pins 0))).trans (congrArg MarkedBicat.mark hrx')))
    (vertex_imageHom_row_pins P'.edge_row P'.columnAt_square hr')
  obtain ⟨ra⟩ := P.after_iso
  obtain ⟨ra'⟩ := P'.after_iso
  have h := isUnitSquare_of_rows hW hc hrlp D hf hh hA
    P.rows P'.rows hwhole (u := u) ⟨v₀, ⟨z⟩⟩ (u' := u') ⟨v₀', ⟨z'⟩⟩ hδ ⟨i⟩ ⟨ra⟩ P.idle_iso hε ⟨i'⟩
    ⟨ra'⟩ P'.idle_iso
    ((congrArg SSet.π₀.mk ((imageAt_pinnedι_map _ _).trans
      (congrArg _ P.image_handle))).trans ho)
    ((congrArg SSet.π₀.mk ((imageAt_pinnedι_map _ _).trans
      (congrArg _ P'.image_handle))).trans ho')
    (Δ₁.copy P.image_handle.symm (faceAt_eq_first P.rows P.image_member))
    (by rw [HandleTriangle.copy_triangle, P.image_handle]; exact hcounit)
    (Δ₂.copy P'.image_handle.symm (faceAt_eq_first P'.rows P'.image_member))
  rw [HandleTriangle.copy_triangle, P'.image_handle] at h
  exact h

/-- Three letters back, forth and back, as a triple of words. -/
abbrev letterTriple :=
  D.triple hh hf hh (rfl : 1 + 1 = 2) (rfl : 1 + 1 = 2) (rfl : 2 + 1 = 3) (rfl : 1 + 2 = 3)

include hc hrlp hA in
/-- **Two members split at one triple give a unit square.** -/
theorem isUnitSquare_of_splitTriples
    {R : RawRows (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3))}
    {R' : RawRows (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3))}
    {S : SplitAfter R (markTriple hW mark y x y x).outerLeft 1
      (letterTriple hW D hf hh).triple}
    {S' : SplitAfter R' (markTriple hW mark y x y x).outerRight 0
      (letterTriple hW D hf hh).triple}
    (T : SplitBefore S (markTriple hW mark y x y x).outerRight
      (D.pair hh (IsAlternating.zero x) rfl))
    (T' : SplitBefore S' (markTriple hW mark y x y x).outerLeft
      (D.pair (IsAlternating.zero y) hh rfl))
    (Γ : SSet.Edge R.whole R'.whole)
    (Γ₃ : SSet.Edge (columnAt 1 S.after) (columnAt 1 S'.after))
    (hΓ : imageAt ((chainFibre W).map ((markTriple hW mark y x y x).outerLeft ≫
      (markPair hW mark y y x).compMap)) Γ₃.edge = columnAt 1 Γ.edge)
    -- the rows before the handles
    {a₀ : levelPoint ((chainFibre W).obj (edgeShape (mark y) (mark x))) 0}
    (hbefore : SSet.π₀.mk
        (edgeSource _ (imageAt ((chainFibre W).map (markPair hW mark y x x).fstMap) T.square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₀))
    (hu : ∀ (u : D.empty x ⟶ D.loop hf hh)
        (c : levelPoint (pinned ((chainFibre W).obj (markPair hW mark x y x).shape)) 0),
      mapPoint (pinnedι _) u.edge = edgeSource _
          (imageAt ((chainFibre W).map (markPair hW mark y x x).sndMap) T.square) →
      mapPoint (pinnedι _) c =
          mapPoint ((chainFibre W).map (markTriple hW mark y x y x).right)
            (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (S.column 0)) →
      markOf (pinnedMark _) c = (D.pair hf hh (rfl : 1 + 1 = 2)).pair.mark →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) u.edge =
          mapPoint (pinnedMap ((chainFibre W).map (markPair hW mark x y x).compMap)) c →
      ∃ v₀, Nonempty (D.Zigzags hf hh u v₀))
    {a₀' : levelPoint ((chainFibre W).obj (edgeShape (mark y) (mark x))) 0}
    (hbefore' : SSet.π₀.mk
        (edgeSource _ (imageAt ((chainFibre W).map (markPair hW mark y y x).sndMap) T'.square)) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) a₀'))
    (hu' : ∀ (u' : D.empty y ⟶ D.loop hh hf)
        (c : levelPoint (pinned ((chainFibre W).obj (markPair hW mark y x y).shape)) 0),
      mapPoint (pinnedι _) u'.edge = edgeSource _
          (imageAt ((chainFibre W).map (markPair hW mark y y x).fstMap) T'.square) →
      mapPoint (pinnedι _) c =
          mapPoint ((chainFibre W).map (markTriple hW mark y x y x).left)
            (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (S'.column 0)) →
      markOf (pinnedMark _) c = (D.pair hh hf (rfl : 1 + 1 = 2)).pair.mark →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) u'.edge =
          mapPoint (pinnedMap ((chainFibre W).map (markPair hW mark y x y).compMap)) c →
      ∃ v₀, Nonempty (D.Zigzags hh hf u' v₀))
    -- the factors beside the handles
    {o : levelPoint ((chainFibre W).obj (edgeShape (mark y) (mark x))) 1}
    (ho : SSet.π₀.mk (imageAt ((chainFibre W).map (markPair hW mark y y x).sndMap) R.handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o))
    {o' : levelPoint ((chainFibre W).obj (edgeShape (mark y) (mark x))) 1}
    (ho' : SSet.π₀.mk (imageAt ((chainFibre W).map (markPair hW mark y x x).fstMap) R'.handle) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o'))
    -- the triangle on the source of the first handle and its curve
    (Δ₁ : HandleTriangle (markPair hW mark y y x) (markPair hW mark y y x).sndMap
      (D.pair (IsAlternating.zero y) hh (rfl : 0 + 1 = 1)).pair 0 R.handle
      (faceAt (between (m := 3) 0 1) R.member))
    (hcounit : IsCounitSquare (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌))
      (imageAt (chainForget (edgeShape (mark y) (mark y)))
        (imageAt ((chainFibre W).map (markPair hW mark y y x).fstMap) R.handle))
      (mapPoint (chainForget (edgeShape (mark y) (mark y)))
        (mapPoint ((chainFibre W).map (markPair hW mark y y x).fstMap) Δ₁.triangle)))
    -- the triangle on the target of the second handle and its curve
    (Δ₂ : HandleTriangle (markPair hW mark y x x) (markPair hW mark y x x).fstMap
      (D.pair hh (IsAlternating.zero x) (rfl : 1 + 0 = 1)).pair 1 R'.handle
      (faceAt (between (m := 3) 0 1) R'.member))
    (hcol : ∀ i : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((((chainFibre W).obj (markTriple hW mark y x y x).shape) _⦋0⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)) :
    IsUnitSquare (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌))
      (imageAt (chainForget (edgeShape (mark x) (mark x)))
        (imageAt ((chainFibre W).map (markPair hW mark y x x).sndMap) R'.handle))
      (mapPoint (chainForget (edgeShape (mark x) (mark x)))
        (mapPoint ((chainFibre W).map (markPair hW mark y x x).sndMap) Δ₂.triangle)) :=
  isUnitSquare_of_splitMembers hW hc hrlp hA D hf hh T T' hcol
    (markTriple hW mark y x y x).total (markTriple hW mark y x y x).total.symm
    (markTriple hW mark y x y x).total (letterTriple hW D hf hh).outerLeft
    (letterTriple hW D hf hh).outerRight
    (letterTriple hW D hf hh).outerRight
    (letterTriple hW D hf hh).outerLeft
    (markTriple hW mark y x y x).rightComp.symm (letterTriple hW D hf hh).right
    (markTriple hW mark y x y x).leftComp.symm (letterTriple hW D hf hh).left
    Γ Γ₃ hΓ hbefore hu hbefore' hu' ho ho' Δ₁ hcounit Δ₂

end TangleGeneral.Values
