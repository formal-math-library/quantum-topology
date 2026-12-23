import Canon.TangleGeneral.Values.Proofs.Exchange.Rows.First
import Canon.TangleGeneral.Values.Proofs.Exchange.Rows.Second
import Canon.TangleGeneral.Values.Proofs.Exchange.SolidStep

/-!
# The exchange step of two members in a solid

Two members of an exchange with their middle rows cut in two and a path between their wholes and
last columns are split at the triple of their letters, so in a solid with adjoints the corner on
the target of the second handle is a universal cap of the edge plane as soon as the rows before
the handles are universal caps in the bottom plane and the first handle carries a counit.

## Main definitions

* `TangleGeneral.Values.HasMemberPath`: the path between two members.

## Main results

* `TangleGeneral.Values.IsSolid.mk_mem_capClasses_of_members`: **the exchange step of members.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange
open CobordismGeneral.Values (IsCounitSquare)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}

/-- **A path between two members**: edges between their wholes and between their last columns at
all vertices, the second over the last column of the first. -/
def HasMemberPath (hW : IsTripleSegal W) (o : Bool → Objects W) (S S' : Sheet W 3 3 1) : Prop :=
  ∀ (w : S.IsPiece (between (m := 3) 0 3) (between (m := 3) 0 3) (𝟙 ⦋1⦌))
    (hmk : ∀ i, S.mark ((between (m := 3) 0 3).toOrderHom i) = ![o true, o false] i)
    (w' : S'.IsPiece (between (m := 3) 0 3) (between (m := 3) 0 3) (𝟙 ⦋1⦌))
    (hmk' : ∀ i, S'.mark ((between (m := 3) 0 3).toOrderHom i) = ![o true, o false] i)
    (v : S.IsPiece (𝟙 ⦋3⦌) (vertexInto 3 3) (𝟙 ⦋1⦌))
    (hmk₃ : ∀ i, S.mark ((𝟙 ⦋3⦌ : ⦋3⦌ ⟶ ⦋3⦌).toOrderHom i) =
      ![o true, o false, o true, o false] i)
    (v' : S'.IsPiece (𝟙 ⦋3⦌) (vertexInto 3 3) (𝟙 ⦋1⦌))
    (hmk₃' : ∀ i, S'.mark ((𝟙 ⦋3⦌ : ⦋3⦌ ⟶ ⦋3⦌).toOrderHom i) =
      ![o true, o false, o true, o false] i),
    ∃ (Γ : SSet.Edge (S.point w hmk) (S'.point w' hmk'))
      (Γ₃ : SSet.Edge (S.point v hmk₃) (S'.point v' hmk₃')),
      imageAt ((chainFibre W).map ((markTriple hW o true false true false).outerLeft ≫
        (markPair hW o true true false).compMap)) Γ₃.edge = columnAt 1 Γ.edge

variable (hW : IsTripleSegal W) {o : Bool → Objects W} {S S' : Sheet W 3 3 1}
  (hS : IsFirstMember o S) (hS' : IsSecondMember o S S') {D : WordPoints W o}
  (hD : HasLetters hW hS D) (hf : IsAlternating false true 1) (hh : IsAlternating true false 1)
  (hw : ∀ (c : ChainShape (Objects W)) {q q' : SimplexCategoryᵒᵖ} (ψ : q ⟶ q'),
    IsWeakEquivalence ((((chainFibre W).obj c) _⦋0⦌).map ψ))

/-- The path gives edges between the wholes and the last columns of the rows of the members. -/
theorem HasMemberPath.exists_edges (hP : HasMemberPath hW o S S') :
    ∃ (Γ : SSet.Edge (firstRows hW hS D hf hh).whole (hS'.wordRows hW (D := D) hf hh).whole)
      (Γ₃ : SSet.Edge (columnAt 1 (firstSplitAfter hS D hf hh hD hw).after)
        (columnAt 1 (hS'.splitAfter hW hw hS hD hf hh).after)),
      imageAt ((chainFibre W).map ((markTriple hW o true false true false).outerLeft ≫
        (markPair hW o true true false).compMap)) Γ₃.edge = columnAt 1 Γ.edge := by
  have w := S.isPiece_of_comp hS.whole (𝟙 _) (between (m := 3) 0 3) (𝟙 _) (Category.id_comp _)
    (Category.comp_id _) (Category.id_comp _)
  have v := S.isPiece_of_comp hS.after (𝟙 _) (vertexInto 1 1) (𝟙 _) (Category.id_comp _)
    (show _ = vertexInto 3 3 by decide) (Category.id_comp _)
  have v' := S'.isPiece_of_comp hS'.after (𝟙 _) (vertexInto 1 1) (𝟙 _) (Category.id_comp _)
    (show _ = vertexInto 3 3 by decide) (Category.id_comp _)
  have e₁ : (firstRows hW hS D hf hh).whole = S.point w _ :=
    S.faceAt_point_eq hS.whole _ _ (Category.comp_id _) w
  have e₂ : (hS'.wordRows hW (D := D) hf hh).whole = S'.point (hS'.isPiece_row _) hS'.mark_ends :=
    S'.faceAt_point_eq hS'.whole hS'.mark_ends _ (Category.comp_id _) _
  have e₃ : columnAt 1 (firstSplitAfter hS D hf hh hD hw).after = S.point v hS.mark_vertex :=
    S.faceAt_point_eq hS.after hS.mark_vertex _ (by decide) v
  have e₄ : columnAt 1 (hS'.splitAfter hW hw hS hD hf hh).after = S'.point v' hS'.mark_vertex :=
    S'.faceAt_point_eq hS'.after hS'.mark_vertex _ (by decide) v'
  rw [e₁, e₂, e₃, e₄]
  exact hP _ _ _ _ v _ v' _

variable {Z : Local.Diagram 3}

/-- **The exchange step of two members in a solid.** -/
theorem IsSolid.mk_mem_capClasses_of_members (hZ : IsSolid Z) (hA₁ : AdmitsAdjoints 1 Z)
    (hA₂ : AdmitsAdjoints 2 Z) {o : Bool → Objects (tripleCells Z)}
    {S S' C C' : Sheet (tripleCells Z) 3 3 1} (hS : IsFirstMember o S)
    (hS' : IsSecondMember o S S') (hC : IsFirstCut S C) (hC' : IsSecondCut S S' C')
    {D : WordPoints (tripleCells Z) o} (hD : HasLetters hZ.isTripleSegal hS D)
    (hP : HasMemberPath hZ.isTripleSegal o S S')
    (hf : IsAlternating false true 1) (hh : IsAlternating true false 1)
    (hu : HasBottomCap hZ
      (edgeSource _ (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal o true false false).sndMap)
        (S.point hS.before fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl)))
      (mapPoint ((chainFibre (tripleCells Z)).map
          (markTriple hZ.isTripleSegal o true false true false).right)
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (S.point (hS.column 0) hS.mark_vertex))))
    (hu' : HasBottomCap hZ
      (edgeSource _ (imageAt ((chainFibre (tripleCells Z)).map
        (markPair hZ.isTripleSegal o true true false).fstMap)
        (S'.point hS'.before hS'.mark_before)))
      (mapPoint ((chainFibre (tripleCells Z)).map
          (markTriple hZ.isTripleSegal o true false true false).left)
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (S'.point (hS'.column 0) hS'.mark_vertex))))
    (hcounit : IsCounitSquare hZ.isPlane_edgePlane.isSegalSpace_row
      hZ.isPlane_edgePlane.isSegalSpace_column
      (imageAt (forgetPlane (o true) (o true))
        (imageAt ((chainFibre (tripleCells Z)).map
          (markPair hZ.isTripleSegal o true true false).fstMap)
          (S.point hS.handle fun i ↦ by rw [hS.mark_eq]; fin_cases i <;> rfl)))
      (mapPoint (forgetPlane (o true) (o true))
        (mapPoint ((chainFibre (tripleCells Z)).map
          (markPair hZ.isTripleSegal o true true false).fstMap)
          (C.point hC.triangle fun i ↦ by rw [hC.mark_eq, hS.mark_eq]; fin_cases i <;> rfl))))
    {c c' : (mapSpace (shape CobordismLow.Local.pairCorner).toDiagram (edgePlane Z)) _⦋0⦌}
    (hbox : imageAt (forgetPlane (o false) (o false)) (imageAt ((chainFibre (tripleCells Z)).map
      (markPair hZ.isTripleSegal o true false false).sndMap)
        (S'.point hS'.handle hS'.mark_handle)) = capBox c)
    (htop : mapPoint (forgetPlane (o false) (o false)) (mapPoint ((chainFibre (tripleCells Z)).map
      (markPair hZ.isTripleSegal o true false false).sndMap)
        (C'.point hC'.triangle (hC'.mark_handle hS'))) = capTop c)
    (hc : SSet.π₀.mk c = SSet.π₀.mk c') :
    SSet.π₀.mk c' ∈ capClasses hZ.isPlane_edgePlane := by
  have hw : ∀ (c : ChainShape (Objects (tripleCells Z))) {q q' : SimplexCategoryᵒᵖ} (ψ : q ⟶ q'),
      IsWeakEquivalence ((((chainFibre (tripleCells Z)).obj c) _⦋0⦌).map ψ) :=
    fun c _ _ ψ ↦ isWeakEquivalence_tripleCells_map_zero hZ.segal c ψ
  obtain ⟨Γ, Γ₃, hΓ⟩ := hP.exists_edges hZ.isTripleSegal hS hS' hD hf hh hw
  obtain ⟨a₀, hbefore⟩ := exists_firstSplitBefore_idle hS D hf hh hD hw
  obtain ⟨a₀', hbefore'⟩ := hS'.exists_before_idle hZ.isTripleSegal hw hS hD hf hh
  obtain ⟨o₁, ho⟩ := exists_firstRows_idle hS D hf hh
  obtain ⟨o₁', ho'⟩ := hS'.exists_beside_idle hZ.isTripleSegal
    ((D.wordSystem hZ.isTripleSegal).pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3))
  exact hZ.mk_mem_capClasses_of_splitTriples D hf hh hA₁ hA₂
    (firstSplitBefore hS D hf hh hD hw) (hS'.splitBefore hZ.isTripleSegal hw hS hD hf hh)
    Γ Γ₃ hΓ hbefore hu hbefore' hu' ho ho' (firstTriangle hS D hf hh hD hC) hcounit
    (hC'.handleTriangle hZ.isTripleSegal hS' hS hD hf hh) hbox htop hc

end TangleGeneral.Values
