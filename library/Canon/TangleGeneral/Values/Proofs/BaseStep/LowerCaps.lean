import Canon.TangleGeneral.Values.Proofs.BaseStep.Gluing
import Canon.TangleGeneral.Values.Proofs.BaseStep.UpperClasses

/-!
# Lower caps from the pairs one dimension down

A lower half reads as a square of the bottom plane through its first short edge, and its band as
a map out of the boundary of the corner, whose triangle is its top.  If the lower halves map to
the pairs of a band and a universal cap of the bottom plane, with that square as the square of
the cap, up to a homotopy which keeps the triangle, then every lower half lies, up to a path,
under a universal cap with the square of its short edge and the triangle of its band on top.

## Main definitions

* `TangleGeneral.Values.capBoxEval`, `capTopEval`, `boundaryTop`: square and triangle of a corner.
* `TangleGeneral.Values.shortSquareMap`: the squares of short edges, as a map of spaces.

## Main results

* `TangleGeneral.Values.exists_isUniversalCap_of_pairs`: the exact form, from pairs.
* `TangleGeneral.Values.exists_isUniversalCap_of_isHomotopic`: the form up to homotopy.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (pairFace_mem_corner topVertices)
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le cornerLeft)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The squares of maps out of the corner. -/
abbrev capBoxEval (Z : Local.Diagram 2) :
    mapSpace (shape pairCorner).toDiagram Z ⟶
      (NUpleSimplicialSpace.cells 1 Z _⦋1⦌) _⦋1⦌ :=
  faceEval (pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.δ (2 : Fin 3)))
    (pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide)))

/-- The triangles on the top of maps out of the corner. -/
abbrev capTopEval (Z : Local.Diagram 2) :
    mapSpace (shape pairCorner).toDiagram Z ⟶
      (NUpleSimplicialSpace.cells 1 Z _⦋2⦌) _⦋0⦌ :=
  faceEval (pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))
    (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))

/-- The triangle on the top is part of the boundary of the corner. -/
theorem topTriangle_mem_cornerBoundary :
    labelledFace (pairMap (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ cornerBoundary :=
  (congrArg (fun f ↦ labelledFace f ∈ cornerBoundary) boxFace_topVertices).mp
    (cornerBoundary.lower (boxFace_mem topVertices)
      CobordismLow.DimensionTwo.DualPart.topVertices_mem_cornerBoundary)

/-- The triangle on the top of a map out of the boundary of the corner. -/
def boundaryTop {Z : Local.Diagram 2}
    (o : (mapSpace (shape cornerBoundary).toDiagram Z) _⦋0⦌) :
    levelPoint (NUpleSimplicialSpace.cells 1 Z) 2 :=
  pairValue o (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) topTriangle_mem_cornerBoundary

/-- The boundary of a map out of the corner has its triangle on top. -/
theorem boundaryTop_precomp {Z : Local.Diagram 2}
    (c : (mapSpace (shape pairCorner).toDiagram Z) _⦋0⦌) :
    boundaryTop ((mapSpace.precomp (shapeMap cornerBoundary_le) Z).app (op ⦋0⦌) c) = capTop c :=
  rfl

variable {X : Local.Diagram 3} {Y : Local.Diagram 2}

/-- The squares of the short edges between two vertices, as a map of spaces. -/
def shortSquareMap (φ : Y ⟶ edgePlane X) {s : Faces CobordismLow.Local.pairIndex} (lo hi : Fin 4)
    (hlh : lo ≤ hi) (h : labelledFace (topEdge lo hi hlh) ∈ s) :
    mapSpace (shape s).toDiagram Y ⟶
      (NUpleSimplicialSpace.cells 1 (bottomPlane X) _⦋1⦌) _⦋1⦌ :=
  mapSpace.postcomp _ φ ≫ faceEval (topEdge lo hi hlh) h ≫
    X.map (eqToHom (congrArg op squareIndex))

/-- On vertices it is the square of the short edge. -/
theorem shortSquareMap_app_zero (φ : Y ⟶ edgePlane X) {s : Faces CobordismLow.Local.pairIndex}
    (lo hi : Fin 4) (hlh : lo ≤ hi) (h : labelledFace (topEdge lo hi hlh) ∈ s)
    (o : (mapSpace (shape s).toDiagram Y) _⦋0⦌) :
    (shortSquareMap φ lo hi hlh h).app (op ⦋0⦌) o = shortSquare φ lo hi hlh h o :=
  (NatTrans.comp_app_apply _ _ _ _).trans ((NatTrans.comp_app_apply _ _ _ _).trans
    (congrArg edgeSquare (faceEval_app_zero _ _ _)))

variable (hX : IsSolid X) {φ : Y ⟶ edgePlane X} {MU MW : SSet.{0}} {u : MU ⟶ MW}
  {l : MU ⟶ mapSpace (shape cornerLeft).toDiagram Y}

/-- **Lower caps, up to homotopy.**  If a family of maps out of the corner is homotopic to one
landing in universal caps and has the square of the short edge and the triangle of the band, every
lower half lies under a universal cap with these. -/
theorem exists_isUniversalCap_of_isHomotopic
    (top : MW ⟶ (NUpleSimplicialSpace.cells 1 (bottomPlane X) _⦋2⦌) _⦋0⦌)
    {ρ c : MU ⟶ mapSpace (shape pairCorner).toDiagram (bottomPlane X)}
    (hρ : ∀ z, SSet.π₀.mk (ρ.app (op ⦋0⦌) z) ∈ capClasses hX.isPlane_bottomPlane)
    (hc : Canon.IsHomotopic ρ c)
    (hbox : c ≫ capBoxEval (bottomPlane X) =
      l ≫ shortSquareMap φ 1 2 (by decide) topEdge_mem_cornerLeft)
    (htop : c ≫ capTopEval (bottomPlane X) = u ≫ top) (z : MU _⦋0⦌) :
    ∃ z', SSet.π₀.mk z' = SSet.π₀.mk z ∧
      ∃ b : (mapSpace (shape pairCorner).toDiagram (bottomPlane X)) _⦋0⦌,
        IsUniversalCap hX.isPlane_bottomPlane b ∧
        capBox b = shortSquare φ 1 2 (by decide) topEdge_mem_cornerLeft (l.app (op ⦋0⦌) z') ∧
        capTop b = top.app (op ⦋0⦌) (u.app (op ⦋0⦌) z') := by
  refine ⟨z, rfl, c.app (op ⦋0⦌) z, (mk_mem_capClasses_iff.1 (hρ z)).of_π₀_eq (hc.π₀_mk_eq z),
    ?_, ?_⟩
  · exact (faceEval_app_zero _ _ _).symm.trans
      ((NatTrans.comp_app_apply _ _ _ _).symm.trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hbox (op ⦋0⦌)) z).trans
          ((NatTrans.comp_app_apply _ _ _ _).trans (shortSquareMap_app_zero φ 1 2 _ _ _))))
  · exact (faceEval_app_zero _ _ _).symm.trans
      ((NatTrans.comp_app_apply _ _ _ _).symm.trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app htop (op ⦋0⦌)) z).trans
          (NatTrans.comp_app_apply _ _ _ _)))

/-- **Lower caps from the pairs one dimension down.**  If lower halves map over their bands to
pairs with a universal cap whose square is that of their short edge, every lower half lies under
a universal cap with this square and with the triangle of its band on top. -/
theorem exists_isUniversalCap_of_pairs
    (gB : MW ⟶ mapSpace (shape cornerBoundary).toDiagram (bottomPlane X))
    (ρ : MU ⟶ pullback gB (mapSpace.precomp (shapeMap cornerBoundary_le) (bottomPlane X)))
    (hfst : ρ ≫ pullback.fst _ _ = u)
    (hcap : ∀ z, SSet.π₀.mk ((ρ ≫ pullback.snd _ _).app (op ⦋0⦌) z) ∈
      capClasses hX.isPlane_bottomPlane)
    (hsq : ρ ≫ pullback.snd _ _ ≫ capBoxEval (bottomPlane X) =
      l ≫ shortSquareMap φ 1 2 (by decide) topEdge_mem_cornerLeft) (z : MU _⦋0⦌) :
    ∃ z', SSet.π₀.mk z' = SSet.π₀.mk z ∧
      ∃ b : (mapSpace (shape pairCorner).toDiagram (bottomPlane X)) _⦋0⦌,
        IsUniversalCap hX.isPlane_bottomPlane b ∧
        capBox b = shortSquare φ 1 2 (by decide) topEdge_mem_cornerLeft (l.app (op ⦋0⦌) z') ∧
        capTop b = boundaryTop (gB.app (op ⦋0⦌) (u.app (op ⦋0⦌) z')) := by
  obtain ⟨z', hz', b, hb, hbox, htop⟩ := exists_isUniversalCap_of_isHomotopic (u := u) hX
    (gB ≫ faceEval _ topTriangle_mem_cornerBoundary) (ρ := ρ ≫ pullback.snd _ _)
    (c := ρ ≫ pullback.snd _ _) hcap rfl ((Category.assoc _ _ _).trans hsq)
    (((Category.assoc _ _ _).trans (congrArg (ρ ≫ ·)
      (pullback.condition_assoc (f := gB)
        (g := mapSpace.precomp (shapeMap cornerBoundary_le) (bottomPlane X))
        (faceEval _ topTriangle_mem_cornerBoundary)).symm)).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hfst)))) z
  exact ⟨z', hz', b, hb, hbox, htop.trans ((NatTrans.comp_app_apply _ _ _ _).trans
    (faceEval_app_zero _ _ _))⟩

end TangleGeneral.Values

end
