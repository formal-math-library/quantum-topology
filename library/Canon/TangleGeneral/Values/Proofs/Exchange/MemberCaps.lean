import Canon.TangleGeneral.Values.Proofs.Exchange.MemberStep
import Canon.TangleGeneral.Values.Proofs.Exchange.Rows.Readings
import Canon.TangleGeneral.Values.Proofs.Exchange.WordPoints

/-!
# Caps from the values of the members of an exchange

In a solid with adjoints let two members of an exchange, their middle rows cut in two, have a path
between them.  When the values before their handles are universal caps of the bottom plane and the
values at the first handle are a counit in the edge plane, a corner joined to one with the values
at the second handle is a universal cap of the edge plane.

## Main results

* `TangleGeneral.Values.IsSolid.mk_mem_capClasses_of_sheets`: **caps from values of members.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange
open CobordismGeneral.Values (IsCounitSquare)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3}

/-- Word points of the letters of a member exist in a solid. -/
theorem IsSolid.exists_hasLetters (hZ : IsSolid Z) {o : Bool → Objects (tripleCells Z)}
    {S : Sheet (tripleCells Z) 3 3 1} (hS : IsFirstMember o S) :
    ∃ D : WordPoints (tripleCells Z) o, HasLetters hZ.isTripleSegal hS D := by
  obtain ⟨D, hD⟩ := hZ.exists_wordPoints o (Bool.rec hS.letterRight hS.letterLeft)
  exact ⟨D, fun hf hh ↦ ⟨hD false hf, hD true hh⟩⟩

/-- **Caps from values of members.** The values before the handles of two members are universal
caps, those at the first handle a counit; then a corner joined to one with the values at the
second handle is a universal cap. -/
theorem IsSolid.mk_mem_capClasses_of_sheets (hZ : IsSolid Z) (hA₁ : AdmitsAdjoints 1 Z)
    (hA₂ : AdmitsAdjoints 2 Z) {o : Bool → Objects (tripleCells Z)}
    {S S' C C' : Sheet (tripleCells Z) 3 3 1} (hS : IsFirstMember o S)
    (hS' : IsSecondMember o S S') (hC : IsFirstCut S C) (hC' : IsSecondCut S S' C')
    (hP : HasMemberPath hZ.isTripleSegal o S S')
    -- the caps before the handles
    (hb : S.IsPiece (between (m := 3) 1 3) (between (m := 3) 0 1) (vertexInto 1 0))
    (hbt : S.IsPiece (SimplexCategory.δ (0 : Fin 4)) (vertexInto 3 1) (vertexInto 1 0))
    {q : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (bottomPlane Z)) _⦋0⦌}
    (hq : SSet.π₀.mk q ∈ capClasses hZ.isPlane_bottomPlane)
    (hqbox : imageAt (bottomCells Z).inv (SSet.yonedaEquiv (S.value hb)) = capBox q)
    (hqtop : mapPoint (bottomCells Z).inv (SSet.yonedaEquiv (S.value hbt)) = capTop q)
    (hb' : S'.IsPiece (between (m := 3) 0 2) (between (m := 3) 0 1) (vertexInto 1 0))
    (hbt' : S'.IsPiece (SimplexCategory.δ (3 : Fin 4)) (vertexInto 3 1) (vertexInto 1 0))
    {q' : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (bottomPlane Z)) _⦋0⦌}
    (hq' : SSet.π₀.mk q' ∈ capClasses hZ.isPlane_bottomPlane)
    (hqbox' : imageAt (bottomCells Z).inv (SSet.yonedaEquiv (S'.value hb')) = capBox q')
    (hqtop' : mapPoint (bottomCells Z).inv (SSet.yonedaEquiv (S'.value hbt')) = capTop q')
    -- the counit at the first handle
    (hh₁ : S.IsPiece (between (m := 3) 0 2) (between (m := 3) 1 2) (𝟙 ⦋1⦌))
    (hht : C.IsPiece (between (m := 3) 0 2)
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)) (vertexInto 1 0))
    (hcounit : IsCounitSquare hZ.isPlane_edgePlane.isSegalSpace_row
      hZ.isPlane_edgePlane.isSegalSpace_column
      (imageAt (tripleSlice Z).hom (SSet.yonedaEquiv (S.value hh₁)))
      (mapPoint (tripleSlice Z).hom (SSet.yonedaEquiv (C.value hht))))
    -- the corner at the second handle
    (hh₂ : S'.IsPiece (between (m := 3) 1 3) (between (m := 3) 1 2) (𝟙 ⦋1⦌))
    (hht' : C'.IsPiece (between (m := 3) 1 3)
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)) (vertexInto 1 1))
    {c c' : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (edgePlane Z)) _⦋0⦌}
    (hbox : imageAt (tripleSlice Z).hom (SSet.yonedaEquiv (S'.value hh₂)) = capBox c)
    (htop : mapPoint (tripleSlice Z).hom (SSet.yonedaEquiv (C'.value hht')) = capTop c)
    (hc : SSet.π₀.mk c = SSet.π₀.mk c') :
    SSet.π₀.mk c' ∈ capClasses hZ.isPlane_edgePlane := by
  have hw : ∀ (c : ChainShape (Objects (tripleCells Z))) {q q' : SimplexCategoryᵒᵖ} (ψ : q ⟶ q'),
      IsWeakEquivalence ((((chainFibre (tripleCells Z)).obj c) _⦋0⦌).map ψ) :=
    fun c _ _ ψ ↦ isWeakEquivalence_tripleCells_map_zero hZ.segal c ψ
  obtain ⟨D, hD⟩ := hZ.exists_hasLetters hS
  have hf : IsAlternating false true 1 := by simp [IsAlternating]
  have hh : IsAlternating true false 1 := by simp [IsAlternating]
  obtain ⟨e₁, e₁'⟩ := first_handle_reading hZ hS D hD hf hh hC hh₁ hht
  obtain ⟨e₂, e₂'⟩ := second_handle_reading hZ hS D hD hf hh hS' hC' hh₂ hht'
  refine hZ.mk_mem_capClasses_of_members hA₁ hA₂ hS hS' hC hC' hD hP hf hh
    (hasBottomCap_first hZ hS D hD hw hf hh hb hbt hq hqbox hqtop)
    (hasBottomCap_second hZ hS D hD hw hf hh hS' hb' hbt' hq' hqbox' hqtop') ?_
    (e₂.trans hbox) (e₂'.trans htop) hc
  rw [← e₁, ← e₁'] at hcounit
  exact hcounit

end TangleGeneral.Values
