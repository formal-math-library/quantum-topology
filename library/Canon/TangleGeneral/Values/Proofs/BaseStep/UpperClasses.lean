import Canon.TangleGeneral.Values.Proofs.BaseStep.Halves
import Canon.TangleGeneral.Values.Proofs.BaseStep.UpperCap
import Canon.TangleGeneral.Values.Proofs.Bridge.Summand
import Canon.TangleGeneral.Values.Proofs.CapGood.Solid
import Canon.TangleGeneral.Values.Proofs.Pointed.Projections

/-!
# Right edges of universal caps over lower halves

A plane maps to the edge plane of a solid, whose edges are squares of the bottom plane.  The
chosen pairs of a band and a right edge are those under a universal cap of the reversed bottom
plane with the triangle of the band on top.  When every lower half is, up to a path, under a
universal cap of the bottom plane with the triangle of its band on top, the right edge of a
universal cap over a lower half is a chosen one with the band of this half.

## Main definitions

* `TangleGeneral.Values.shortSquare`: a short edge as a square of the bottom plane.
* `TangleGeneral.Values.upperClasses`: the chosen pairs.

## Main results

* `TangleGeneral.Values.mk_mem_upperClasses`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
  SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart (pairFace_mem_corner)
open CobordismLow.Local (pairIndex pairCorner cornerLeft)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- A vertex over the end of a path, in the component of a given one over its start. -/
theorem exists_app_eq_and_π₀_mk_eq {E B : SSet.{0}} (p : E ⟶ B) [Fibration p] [SSet.KanComplex B]
    (x : E _⦋0⦌) {v : B _⦋0⦌} (h : SSet.π₀.mk (p.app _ x) = SSet.π₀.mk v) :
    ∃ x' : E _⦋0⦌, p.app _ x' = v ∧ SSet.π₀.mk x' = SSet.π₀.mk x := by
  obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  obtain ⟨y, hy, hy'⟩ := Canon.exists_lift_edge p x 1 e.edge e.src_eq
  exact ⟨E.δ 0 y, (SSet.δ_naturality_apply p 0 y).trans (hy' ▸ e.tgt_eq),
    (SSet.π₀.sound (SSet.Edge.mk y hy rfl)).symm⟩

variable {X : Local.Diagram 3} {Y : Local.Diagram 2}

/-- The first short edge on the top of a map out of the corner. -/
theorem edgeOf_capTop_left (z : (mapSpace (shape pairCorner).toDiagram Y) _⦋0⦌) :
    edgeOf (NUpleSimplicialSpace.cells 1 Y) (capTop z) 0 1 =
      pairValue z (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (cornerLeft_le_pairCorner topEdge_mem_cornerLeft) :=
  (map_fst_pairValue z (SimplexCategory.mkOfLe (0 : Fin 3) ((0 : Fin 3) ⊔ 1) le_sup_left)
    (h' := pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))).trans
      (pairValue_congr z (by decide) rfl)

/-- The second short edge on the top of a map out of the corner. -/
theorem edgeOf_capTop_right (z : (mapSpace (shape pairCorner).toDiagram Y) _⦋0⦌) :
    edgeOf (NUpleSimplicialSpace.cells 1 Y) (capTop z) 1 2 =
      pairValue z (SimplexCategory.mkOfLe (n := 3) 2 3 (Fin.le_last 2))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (cornerRight_le_pairCorner topEdge_mem_cornerRight) :=
  (map_fst_pairValue z (SimplexCategory.mkOfLe (1 : Fin 3) ((1 : Fin 3) ⊔ 2) le_sup_left)
    (h' := pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))).trans
      (pairValue_congr z (by decide) rfl)

/-- The short edge between two vertices, as a square of the bottom plane. -/
def shortSquare (φ : Y ⟶ edgePlane X) {s : Faces pairIndex} (lo hi : Fin 4) (hlh : lo ≤ hi)
    (h : labelledFace (topEdge lo hi hlh) ∈ s) (o : (mapSpace (shape s).toDiagram Y) _⦋0⦌) :
    (((NUpleSimplicialSpace.cells 1 (bottomPlane X)) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  edgeSquare (pairValue ((mapSpace.postcomp _ φ).app (op ⦋0⦌) o)
    (SimplexCategory.mkOfLe (n := 3) lo hi hlh) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) h)

/-- Restriction keeps the squares of short edges. -/
theorem shortSquare_precomp (φ : Y ⟶ edgePlane X) {s t : Faces pairIndex} (hst : s ≤ t)
    {lo hi : Fin 4} {hlh : lo ≤ hi} (h : labelledFace (topEdge lo hi hlh) ∈ s)
    (o : (mapSpace (shape t).toDiagram Y) _⦋0⦌) :
    shortSquare φ lo hi hlh h ((mapSpace.precomp (shapeMap hst) Y).app (op ⦋0⦌) o) =
      shortSquare φ lo hi hlh (hst h) o := by
  refine congrArg edgeSquare (Eq.trans ?_ (faceValue_precomp hst
    ((mapSpace.postcomp _ φ).app (op ⦋0⦌) o) _ h))
  exact congrArg (fun t ↦ faceValue t _ h) (((NatTrans.comp_app_apply _ _ _ _).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (mapSpace_precomp_postcomp (shapeMap hst) φ).symm
      (op ⦋0⦌)) o).symm).trans (NatTrans.comp_app_apply _ _ _ _))

variable (hX : IsSolid X) (φ : Y ⟶ edgePlane X) {MU MW : SSet.{0}}
  (w : MW ⟶ mapSpace (shape (cornerLeft ⊓ rightEdge)).toDiagram Y)
  (top : MW _⦋0⦌ → levelPoint (NUpleSimplicialSpace.cells 1 (bottomPlane X)) 2)

/-- **The chosen pairs of a band and a right edge**: those under a universal cap of the reversed
bottom plane with the edge as square and the triangle of the band on top. -/
def upperClasses : Set (SSet.π₀ (pullback w (edgeEndsMap Y) : SSet.{0})) :=
  {c | ∃ y, SSet.π₀.mk y = c ∧
    ∃ v : (mapSpace (shape pairCorner).toDiagram (Values.reverse 1 (bottomPlane X))) _⦋0⦌,
      IsUniversalCap hX.isPlane_bottomPlane.reverse_snd v ∧
      capBox v = shortSquare φ 2 3 (Fin.le_last 2) topEdge_mem_rightEdge
        ((pullback.snd w (edgeEndsMap Y)).app (op ⦋0⦌) y) ∧
      capTop v = top ((pullback.fst w (edgeEndsMap Y)).app (op ⦋0⦌) y)}

variable {hX φ w top}

/-- **The right edge of a universal cap over a lower half is chosen.** -/
theorem mk_mem_upperClasses (hY : IsPlane Y) [SSet.KanComplex MU]
    {u : MU ⟶ MW} {l : MU ⟶ mapSpace (shape cornerLeft).toDiagram Y}
    (hl : l ≫ mapSpace.precomp (shapeMap inf_le_left) Y = u ≫ w)
    (hA : AdmitsAdjoints 2 X)
    (hlow : ∀ z, ∃ z', SSet.π₀.mk z' = SSet.π₀.mk z ∧
      ∃ c : (mapSpace (shape pairCorner).toDiagram (bottomPlane X)) _⦋0⦌,
        IsUniversalCap hX.isPlane_bottomPlane c ∧
        capBox c = shortSquare φ 1 2 (by decide) topEdge_mem_cornerLeft (l.app (op ⦋0⦌) z') ∧
        capTop c = top (u.app (op ⦋0⦌) z'))
    (z : MU _⦋0⦌) (b : (mapSpace (shape pairCorner).toDiagram Y) _⦋0⦌)
    (y : (pullback w (edgeEndsMap Y) : SSet.{0}) _⦋0⦌) (hb : IsUniversalCap hY b)
    (hz : (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y).app (op ⦋0⦌) b =
      l.app (op ⦋0⦌) z)
    (h₁ : (pullback.fst w (edgeEndsMap Y)).app (op ⦋0⦌) y = u.app (op ⦋0⦌) z)
    (h₂ : (pullback.snd w (edgeEndsMap Y)).app (op ⦋0⦌) y = (capRightSide Y).app (op ⦋0⦌) b) :
    SSet.π₀.mk y ∈ upperClasses hX φ w top := by
  let L := mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y
  have := Canon.mapSpace.fibration_precomp (shapeMap cornerLeft_le_pairCorner) hY.fibrant
  have := Canon.fibration_pullback_fst l L
  let θ : pullback l L ⟶ pullback w (edgeEndsMap Y) :=
    pullback.lift (pullback.fst l L ≫ u) (pullback.snd l L ≫ capRightSide Y) (by
      rw [Category.assoc, ← hl, pullback.condition_assoc, Category.assoc,
        ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
      rfl)
  have h₀ : ∀ q, (pullback.fst w (edgeEndsMap Y)).app (op ⦋0⦌) (θ.app (op ⦋0⦌) q) =
      u.app (op ⦋0⦌) ((pullback.fst l L).app (op ⦋0⦌) q) := fun q ↦ by
    rw [← NatTrans.comp_app_apply, pullback.lift_fst, NatTrans.comp_app_apply]
  have h₀' : ∀ q, (pullback.snd w (edgeEndsMap Y)).app (op ⦋0⦌) (θ.app (op ⦋0⦌) q) =
      (capRightSide Y).app (op ⦋0⦌) ((pullback.snd l L).app (op ⦋0⦌) q) := fun q ↦ by
    rw [← NatTrans.comp_app_apply, pullback.lift_snd, NatTrans.comp_app_apply]
  obtain ⟨q, hq₁, hq₂⟩ := Types.exists_of_isPullback
    ((IsPullback.of_hasPullback l L).map ((evaluation _ _).obj (op ⦋0⦌))) z b hz.symm
  obtain ⟨z', hz', c, hc, hcbox, hctop⟩ := hlow z
  obtain ⟨q', hq', hqq⟩ := exists_app_eq_and_π₀_mk_eq (pullback.fst l L) q (v := z')
    ((congrArg SSet.π₀.mk hq₁).trans hz'.symm)
  have hy : θ.app (op ⦋0⦌) q = y := Types.ext_of_isPullback
    ((IsPullback.of_hasPullback w (edgeEndsMap Y)).map ((evaluation _ _).obj (op ⦋0⦌)))
    ((h₀ q).trans ((congrArg _ hq₁).trans h₁.symm))
    ((h₀' q).trans ((congrArg _ hq₂).trans h₂.symm))
  let b' := (pullback.snd l L).app (op ⦋0⦌) q'
  have hb' : IsUniversalCap hY b' := hb.of_π₀_eq (by
    rw [← hq₂]
    exact ((SSet.mapπ₀_mk _ q).symm.trans (congrArg _ hqq.symm)).trans (SSet.mapπ₀_mk _ q'))
  have hleft : L.app (op ⦋0⦌) b' = l.app (op ⦋0⦌) z' := by
    rw [← hq', ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.condition]
  obtain ⟨v, hv, hvbox, hvtop⟩ := hX.exists_isUniversalCap_reverse hA
    (hb'.postcomp φ hX.isPlane_edgePlane) hc (by
    rw [hcbox, ← hleft, shortSquare_precomp]
    exact congrArg edgeSquare (edgeOf_capTop_left _))
  refine ⟨θ.app (op ⦋0⦌) q', ?_, v, hv, ?_, ?_⟩
  · rw [← hy, ← SSet.mapπ₀_mk θ q', hqq, SSet.mapπ₀_mk]
  · refine hvbox.trans (Eq.trans ?_ (congrArg
      (shortSquare φ 2 3 (Fin.le_last 2) topEdge_mem_rightEdge) (h₀' q')).symm)
    refine Eq.trans ?_ (shortSquare_precomp φ _ topEdge_mem_rightEdge b').symm
    exact congrArg edgeSquare (edgeOf_capTop_right _)
  · refine hvtop.trans (hctop.trans (congrArg top ?_))
    exact ((h₀ q').trans (congrArg (u.app (op ⦋0⦌)) hq')).symm

end TangleGeneral.Values

end
