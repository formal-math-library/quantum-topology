import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Adjoints
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPins
import Canon.Lemmas.TangleGeneral.BaseChangeFibres

/-!
# Adjoints along a change of objects

A map of bisimplicial Segal spaces which makes the pinned edges of the source the homotopy
pullback of those of the target along the marks is an equivalence on the edges between any two
marks.  When the rows of edges and triangles of the target are complete, it therefore reflects
adjointable edges and squares carrying units.  The condition holds as soon as the edges of the
source are the homotopy pullback of those of the target along their vertices.

## Main results

* `TangleGeneral.Values.isHomotopyPullback_pinnedMap_of_vertexLeg`
* `TangleGeneral.Values.isAdjointable_of_mapPoint`
* `TangleGeneral.Values.isUnitSquare_of_map`, with `exists_adjunction_capMap_of_map`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismGeneral
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace TangleGeneral.Values

variable {Y' Y : SimplicialObject (SimplicialObject SSet.{0})} (ψ : Y' ⟶ Y)
  (hr' : ∀ a, IsSegalSpace (Y'.obj a))
  (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
  (H : ∀ b, IsHomotopyPullback (((pinnedMap ψ).app (op ⦋1⦌)).app b)
    (((marksLeg Y').app (op ⦋1⦌)).app b) (((marksLeg Y).app (op ⦋1⦌)).app b)
    (((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app (op ⦋1⦌)).app b))

include hr' hr in
/-- When a level of the source is the homotopy pullback of that of the target along the vertices,
so is the pinned level along the marks. -/
theorem isHomotopyPullback_pinnedMap_of_vertexLeg (a b : SimplexCategoryᵒᵖ)
    (h : IsHomotopyPullback ((ψ.app a).app b) (((vertexLeg Y').app a).app b)
      (((vertexLeg Y).app a).app b) (((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b)) :
    IsHomotopyPullback (((pinnedMap ψ).app a).app b) (((marksLeg Y').app a).app b)
      (((marksLeg Y).app a).app b)
      (((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app a).app b) := by
  refine Algebras.isHomotopyPullback_pinnedMap_of_points hr' hr ψ a b fun i => ?_
  have := (hr a).kanComplex_obj b
  have := (hr' a).kanComplex_obj b
  have := (hr (op ⦋0⦌)).kanComplex_obj b
  have := (hr' (op ⦋0⦌)).kanComplex_obj b
  have : SSet.KanComplex (((vertexRows (Y' _⦋0⦌)).obj a).obj b) :=
    kanComplex_vertexPower a ((Y' _⦋0⦌).obj b)
  have : SSet.KanComplex (((vertexRows (Y _⦋0⦌)).obj a).obj b) :=
    kanComplex_vertexPower a ((Y _⦋0⦌).obj b)
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  exact isWeakEquivalence_hoPullback_map_of_isHomotopyPullback h _

include hr' hc' hr hc hc₁ hc₂ H in
/-- An edge is adjointable as soon as its image is. -/
theorem isAdjointable_of_mapPoint {f : levelPoint Y' 1} (hf : IsAdjointable Y (mapPoint ψ f)) :
    IsAdjointable Y' f := by
  refine ⟨{g | IsAdjointable Y (mapPoint ψ g)}, hf, fun g hg => ⟨?_, ?_⟩⟩
  · obtain ⟨z, hz, e, he⟩ := IsAdjointable.exists_right hg
    obtain ⟨ω, hω, h₁, h₂⟩ := Algebras.exists_isAdjunctionCell_right_of_pullback ψ hr' hc' hr hc
      hc₁ hc₂ H g hz e
    exact ⟨ω, hω, h₁, he.congr h₂.symm⟩
  · obtain ⟨z, hz, e, he⟩ := IsAdjointable.exists_left hg
    obtain ⟨ω, hω, h₁, h₂⟩ := Algebras.exists_isAdjunctionCell_left_of_pullback ψ hr' hc' hr hc
      hc₁ hc₂ H g hz e
    exact ⟨ω, hω, h₁, he.congr h₂.symm⟩

variable (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
  ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
  {U : ((Y' _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y' 2} {L : levelPoint (pinned Y') 2}
  {P : levelPoint (pinned Y') 1} {k : ((pinned Y' _⦋1⦌) _⦋1⦌) _⦋0⦌}
  {w : (isMarked_pinned hr' hc').isPinned.Cell (edgeOf (pinned Y') P 0 1)
    (edgeOf (pinned Y') L 0 2)}
  {a b : MarkedBicat (isMarked_pinned hr' hc')} {f : a ⟶ b} {g : b ⟶ a}

include hr hc hc₁ hc₂ H hY in
/-- A square is a unit at given pins as soon as its image carries a unit. -/
theorem exists_adjunction_capMap_of_map
    (hU : IsUnitSquare hr hc (imageAt ψ U) (mapPoint ψ z))
    (hadj : IsAdjointable Y (edgeOf Y (mapPoint ψ z) 0 1))
    (hL : mapPoint (pinnedι Y') L = z) (hk : imageAt (pinnedι Y') k = U)
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    (α : (isMarked_pinned hr' hc').isPinned.Cell (edgeOf (pinned Y') L 0 1) f.edge) [IsIso α]
    (β : (isMarked_pinned hr' hc').isPinned.Cell (edgeOf (pinned Y') L 1 2) g.edge) [IsIso β]
    (φ : (isMarked_pinned hr' hc').isPinned.Cell (edgeOf (pinned Y') P 0 1) (idArr a).edge)
    [IsIso φ] : ∃ adj : Bicategory.Adjunction f g, capMap w α g β = φ ≫ adj.unit := by
  let h' := isMarked_pinned hr' hc'
  let F := pinnedMarkMap ψ hr' hc' hr hc
  let w' := h'.isPinned.mapCell (isMarked_pinned hr hc).isPinned F.space
    (IsPinned.mapPoint_edgeOf F.space P 0 1) (IsPinned.mapPoint_edgeOf F.space L 0 2) w
  have hw' : HoPoint.arrow w' = HoArrow.ofEdge (imageAt F.space k) := by
    rw [IsPinned.arrow_mapCell, hw, HoArrow.map_ofEdge]
  have := F.isIso_toArr α
  have := F.isIso_toArr β
  have := F.isIso_toArr φ
  have : IsIso (F.toArr φ ≫ F.idCell a) := IsIso.comp_isIso' inferInstance inferInstance
  obtain ⟨adj₀, h₀⟩ := IsUnitSquare.exists_adjunction hr hc hY hU hc₁ hc₂ hadj
    (L := mapPoint F.space L) (P := mapPoint F.space P) (k := imageAt F.space k)
    ((imageAt_pinnedι_pinnedMap ψ (b := 0) L).trans (congrArg (mapPoint ψ) hL))
    ((imageAt_pinnedι_pinnedMap ψ k).trans (congrArg (imageAt ψ) hk)) hw'
    (f := F.mapHom f) (g := F.mapHom g) (F.toArr α) (F.toArr β) (F.toArr φ ≫ F.idCell a)
  have hff : ∀ x y, (F.homFunctor x y).IsEquivalence := fun x y =>
    Algebras.isEquivalence_homFunctor_pinnedMarkMap hr' hc' hr hc H x y
  have : (F.pseudofunctor.mapFunctor a a).Full := (hff a a).full
  have : (F.pseudofunctor.mapFunctor b b).Full := (hff b b).full
  have : (F.pseudofunctor.mapFunctor a b).Faithful := (hff a b).faithful
  have : (F.pseudofunctor.mapFunctor b a).Faithful := (hff b a).faithful
  obtain ⟨adj, hadj₁, -⟩ := CobordismGeneral.Values.exists_adjunction_of_map F.pseudofunctor adj₀
  refine ⟨adj, ?_⟩
  let η : 𝟙 a ⟶ f ≫ g := (inv φ ≫ capMap w α g β :)
  suffices e : η = adj.unit by
    rw [← e]
    exact (IsIso.hom_inv_id_assoc φ _).symm
  have : (F.pseudofunctor.mapFunctor a a).Faithful := (hff a a).faithful
  refine (F.pseudofunctor.mapFunctor a a).map_injective ?_
  show F.pseudofunctor.map₂ η = F.pseudofunctor.map₂ adj.unit
  rw [hadj₁]
  refine (cancel_mono (F.pseudofunctor.mapComp f g).hom).1 ?_
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change F.cell η ≫ F.compCell f g = F.idCell a ≫ adj₀.unit
  have e₁ : F.toArr (capMap w α g β) ≫ F.compCell f g =
      capMap w' (F.toArr α) (F.arr g) (F.toArr β) := by
    refine (congrArg (· ≫ F.compCell f g) (h'.isPinned.mapCell_comp
      (isMarked_pinned hr hc).isPinned F.space
      (hy := IsPinned.mapPoint_edgeOf F.space L 0 2) w _)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (F.toArr_bracket _ _ α β))
  refine (cancel_epi (F.toArr φ)).1 ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.compCell f g)
    ((F.toArr_comp φ η).symm.trans (congrArg F.toArr (IsIso.hom_inv_id_assoc φ _)))).trans ?_)
  exact e₁.trans (h₀.trans (Category.assoc _ _ _))

include hr hc hc₁ hc₂ H hY in
/-- Squares carrying units are reflected: it is enough that the bottom of the square is, at some
pins, an identity. -/
theorem isUnitSquare_of_map
    (hU : IsUnitSquare hr hc (imageAt ψ U) (mapPoint ψ z))
    (hadj : IsAdjointable Y (edgeOf Y (mapPoint ψ z) 0 1))
    (hL : mapPoint (pinnedι Y') L = z) (hk : imageAt (pinnedι Y') k = U)
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    (α : (isMarked_pinned hr' hc').isPinned.Cell (edgeOf (pinned Y') L 0 1) f.edge) [IsIso α]
    (β : (isMarked_pinned hr' hc').isPinned.Cell (edgeOf (pinned Y') L 1 2) g.edge) [IsIso β]
    (φ : (isMarked_pinned hr' hc').isPinned.Cell (edgeOf (pinned Y') P 0 1) (idArr a).edge)
    [IsIso φ] : IsUnitSquare hr' hc' U z := by
  obtain ⟨adj, h⟩ :=
    exists_adjunction_capMap_of_map ψ hr' hc' hr hc hc₁ hc₂ H hY hU hadj hL hk hw α β φ
  exact ⟨L, P, k, w, a, b, f, g, α, β, φ, adj, hL, hk, hw, inferInstance, inferInstance,
    inferInstance, h⟩

end TangleGeneral.Values
