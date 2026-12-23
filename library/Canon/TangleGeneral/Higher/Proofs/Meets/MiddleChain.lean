import Canon.TangleGeneral.Higher.Proofs.Birth.EndFactorMove
import Canon.TangleGeneral.Higher.Proofs.Meets.DualTailIn
import Canon.TangleGeneral.Higher.Proofs.Meets.SymmetrisedEnd

/-!
# The chain of deformations after the move of framings at a meet

After a move of framings to the chosen maps of a meet the walls come in to the intervals of the
starts, the factor at the end comes down, the values are released, the planes are symmetrised and
the labels move and wait.  All these keep reached deformations.

## Main results

* `TangleGeneral.Higher.SimplexData.Stage.IsReached.meetChain`: **the chain is reached.**
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle HigherCat
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

-- The paths with starts in a meet are subtypes nested deeper than the default.
set_option maxRecDepth 1000

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet.{0})} {ax : Fin (k + (m + 1))}

/-- **The chain after a move of framings is reached**: walls in to the starts of the meet, the
factor at the end moved, release, relabelling and waiting, over the symmetric planes. -/
theorem SimplexData.Stage.IsReached.meetChain {κ : Type} [Fintype κ]
    {R₀ : κ → Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ} {a₀ : κ}
    (hone : ∃ i : s, g i = 1) (C : DualChoice S ax R₀ a₀) {f₀ : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ C.dualStage)
    (slot : ∀ {L}, S.Data L → (d.unop ⟶ cellIndex (k + (m + 2)) (k + (m + 2))))
    (hslot : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → slot D = slot D')
    (hslot' : ∀ {L L'} (f : L ⟶ L') (D : S.Data L), slot (S.comap f D) = slot D)
    (hax : (ax : ℕ) + 1 = k + (m + 1)) (hm : 0 < m + 1)
    (hR₀ : ∀ (a : Fin ((p : ℕ) + 1)) (r : Fin (k + (m + 1))), (p : ℕ) + 1 ≤ m + 1 + a →
      (r : ℕ) = k + (m + 1) + a - ((p : ℕ) + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    {u : ∀ {L}, S.Data L → (meetFrameSet p fun i : s ↦ g i : SSet.{0}).obj L}
    (hu : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → u D = u D')
    (hun : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
      u (S.comap f D) = (meetFrameSet p fun i : s ↦ g i : SSet.{0}).map f (u D))
    (side : ∀ {L}, S.Data L → ∀ r, Fin ((d.unop r).len + 1) → Bool)
    (hin : ∀ {L} (D : S.Data L), IsWalledIn p ((C.isDualEnds D).saddlePath hax hm hR₀) 1 (side D)
      (C.intervals D) (meetEndIntervals hone (u D) (slot D)))
    (hinMem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      dualGraph (C.isDualEnds D) C.action
        (C.isPlanePlaced_meetIn hone hax hm hR₀ slot side hin w D)
        (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem _ D) (C.isSource _ D) ∈ Z.obj L)
    (f : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (hf : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (f D))
    (hpos : ∀ {L} (D : S.Data L) x, 0 < f D x)
    (congr₁ : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      meetEndIntervals hone (u D) (slot D) = meetEndIntervals hone (u D') (slot D') ∧
        ∀ x : ExtSimplex L.unop.len, f D x.1 = f D' x.1)
    (natural₁ : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L),
      (meetEndIntervals hone (u (S.comap φ D)) (slot (S.comap φ D)) =
          fun a ↦ (meetEndIntervals hone (u D) (slot D) a).spatial φ.unop.toOrderHom) ∧
        ∀ x : ExtSimplex L'.unop.len,
          f (S.comap φ D) x.1 = f D (ExtSimplex.map φ.unop.toOrderHom x).1)
    (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      let E := (C.ends D).withEndFactor ((C.ends D).movedFactor (f D) w)
      IsPlanePlaced (E.timedFrame R₀ a₀ fun _ ↦ 1).centre (E.timedFrame R₀ a₀ fun _ ↦ 1).plane
        ((E.timedFrame R₀ a₀ fun _ ↦ 1).timedHeight ax fun _ ↦ 0)
        (meetEndIntervals hone (u D) (slot D)))
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      dualGraph ((C.isDualEnds D).withMovedFactor (hf D) (hpos D) w) C.action (hplaced w D)
        (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem _ D) (C.isSource _ D) ∈ Z.obj L) :
    let G := C.factorMove (fun D ↦ meetEndIntervals hone (u D) (slot D)) f hf hpos congr₁ natural₁
      hplaced hmem
    ∀ (hrelease : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
        planeGraphLabelled (G.isPlaneField _ D) (G.contDiff_centre _ D) (G.contDiff_height _ D)
          (G.placed _ D) G.action (G.releasedShare w D) (G.source (fun _ ↦ 1) D)
          (sectionPoints _ (G.point D) (G.point_mem (fun _ ↦ 1) D))
          (fun q ↦ G.isSource (fun _ ↦ 1) D q.1.2) ∈ Z.obj L)
      (hmeet : (G.releaseChoice hrelease).EndsInMeet p fun i : s ↦ g i)
      (hrelabel : ((G.releaseChoice hrelease).symmetrised hone hmeet
        fun _ _ _ ↦ rfl).RelabelMem),
      SimplexData.Stage.IsReached f₀
        (((G.releaseChoice hrelease).symmetrised hone hmeet fun _ _ _ ↦ rfl).waitStage
          hrelabel) := by
  intro G hrelease hmeet hrelabel
  have hin₁ := C.isReached_meetInMove hone hax hm hR₀ slot hu hun hslot hslot' side hin hinMem hreach
  have hG : SimplexData.Stage.IsReached f₀ G.stage :=
    hin₁.joinGraphs fun D ↦ C.graph_factorMove_zero _ f hf hpos congr₁ natural₁ hplaced hmem
      (C.meetInMove hone hax hm hR₀ slot hu hun hslot hslot' side hin hinMem).toGraphChoice D
      (inIntervals_one p _ _) rfl rfl rfl
      fun _ ↦ ⟨rfl, rfl, rfl, fun _ ↦ rfl⟩
  have hrel := hG.release G hrelease
  rw [← (G.releaseChoice hrelease).stage_symmetrised hone hmeet fun _ _ _ ↦ rfl] at hrel
  exact hrel.relabelWait _ (fun D x ↦ G.share_releaseChoice_one hrelease D x) hrelabel

end TangleGeneral.Higher

end
