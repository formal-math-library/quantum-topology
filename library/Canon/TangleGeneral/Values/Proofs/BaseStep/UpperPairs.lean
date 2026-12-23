import Canon.TangleGeneral.Values.Proofs.BaseStep.LoopSquare
import Canon.TangleGeneral.Values.Proofs.BaseStep.LowerCaps

/-!
# Upper halves from the pairs one dimension down

A band reads into the boundary of the corner of the bottom plane read backwards.  When its four
sides are the ends of the right short edge over it, pairs of it and a map out of that corner are
pairs of it and a right short edge, the square of the corner being that of the edge.  The pairs
with a universal cap become those chosen by the triangle on the top of the band.

## Main results

* `TangleGeneral.Values.exists_upperPairsIso`
* `TangleGeneral.Values.mem_upperClasses_iff`
* `TangleGeneral.Values.exists_upperHalves_of_pairs`: upper halves are the chosen pairs.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  SSet.modelCategoryQuillen
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le cornerLeft)
open Canon (mapSpace componentsLift)

noncomputable section

namespace TangleGeneral.Values

variable {X : Local.Diagram 3} {p : NUpleSimplicialSpace.Obj X} {MW : SSet.{0}}
  (gW : MW ⟶ mapSpace (shape cornerBoundary).toDiagram (Values.reverse 1 (bottomPlane X)))
  (w : MW ⟶ mapSpace (shape (cornerLeft ⊓ rightEdge)).toDiagram (loopFibre X p))

/-- The restriction to the boundary of maps out of the corner of the bottom plane read backwards. -/
abbrev reverseBoundaryMap (X : Local.Diagram 3) :
    mapSpace (shape pairCorner).toDiagram (Values.reverse 1 (bottomPlane X)) ⟶
      mapSpace (shape cornerBoundary).toDiagram (Values.reverse 1 (bottomPlane X)) :=
  mapSpace.precomp (shapeMap cornerBoundary_le) _

/-- **Pairs over a band with four given sides**: corners of the bottom plane read backwards are
right short edges of the based fibre. -/
theorem exists_upperPairsIso
    (hw : gW ≫ boundarySides (Values.reverse 1 (bottomPlane X)) = w ≫ endsToSides X p) :
    ∃ θ : pullback gW (reverseBoundaryMap X) ≅ pullback w (edgeEndsMap (loopFibre X p)),
      θ.hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      θ.hom ≫ pullback.snd _ _ ≫ faceEval (topEdge 2 3 (Fin.le_last 2)) topEdge_mem_rightEdge ≫
          loopSquare X p =
        pullback.snd _ _ ≫ faceEval squareFace squareFace_mem := by
  have sq₁ := (IsPullback.of_hasPullback gW (reverseBoundaryMap X)).paste_vert
    (isPullback_boundarySides (Values.reverse 1 (bottomPlane X)))
  have sq₂ := (IsPullback.of_hasPullback w (edgeEndsMap (loopFibre X p))).paste_vert
    (isPullback_endsToSides X p)
  rw [← hw] at sq₂
  exact ⟨sq₁.isoIsPullback _ _ sq₂, sq₁.isoIsPullback_hom_fst _ _ sq₂, by
    simp⟩

/-- The triangle on the top of a band read backwards, as one of the bottom plane. -/
def upperTop (o : MW _⦋0⦌) :
    Bridge.levelPoint (NUpleSimplicialSpace.cells 1 (bottomPlane X)) 2 :=
  boundaryTop (Z := Values.reverse 1 (bottomPlane X)) (gW.app (op ⦋0⦌) o)

variable {gW w}

/-- The square of a right short edge of the based fibre as one of the bottom plane. -/
theorem shortSquare_loopSub (r : (mapSpace (shape rightEdge).toDiagram (loopFibre X p)) _⦋0⦌) :
    (faceEval (topEdge 2 3 (Fin.le_last 2)) topEdge_mem_rightEdge ≫ loopSquare X p).app (op ⦋0⦌) r =
      shortSquare (loopSub X p).ι 2 3 (Fin.le_last 2) topEdge_mem_rightEdge r :=
  (NatTrans.comp_app_apply _ _ _ _).trans ((congrArg ((loopSquare X p).app (op ⦋0⦌))
    (faceEval_app_zero _ _ _)).trans (NatTrans.comp_app_apply _ _ _ _))

variable {θ : pullback gW (reverseBoundaryMap X) ≅ pullback w (edgeEndsMap (loopFibre X p))}

/-- A pair whose image is a given pair of a band and an edge has the square of the edge. -/
theorem capBox_of_upperPairs
    (h₂ : θ.hom ≫ pullback.snd _ _ ≫
        faceEval (topEdge 2 3 (Fin.le_last 2)) topEdge_mem_rightEdge ≫ loopSquare X p =
      pullback.snd _ _ ≫ faceEval squareFace squareFace_mem)
    (q : (pullback gW (reverseBoundaryMap X) : SSet.{0}) _⦋0⦌) :
    capBox ((pullback.snd gW (reverseBoundaryMap X)).app (op ⦋0⦌) q) =
      shortSquare (loopSub X p).ι 2 3 (Fin.le_last 2) topEdge_mem_rightEdge
        ((pullback.snd w (edgeEndsMap (loopFibre X p))).app (op ⦋0⦌) (θ.hom.app (op ⦋0⦌) q)) :=
  (faceEval_app_zero squareFace squareFace_mem _).symm.trans
    (((NatTrans.comp_app_apply _ _ _ _).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) q).symm).trans
      (((NatTrans.comp_app_apply _ _ _ _).trans (NatTrans.comp_app_apply _ _ _ _)).trans
        (shortSquare_loopSub _)))

/-- A pair over a band has the triangle of the band on top. -/
theorem capTop_of_upperPairs (h₁ : θ.hom ≫ pullback.fst _ _ = pullback.fst _ _)
    (q : (pullback gW (reverseBoundaryMap X) : SSet.{0}) _⦋0⦌) :
    capTop ((pullback.snd gW (reverseBoundaryMap X)).app (op ⦋0⦌) q) =
      upperTop gW ((pullback.fst w (edgeEndsMap (loopFibre X p))).app (op ⦋0⦌)
        (θ.hom.app (op ⦋0⦌) q)) :=
  (boundaryTop_precomp _).symm.trans (congrArg boundaryTop
    (((NatTrans.comp_app_apply _ _ _ _).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app pullback.condition (op ⦋0⦌)) q).symm).trans
      ((NatTrans.comp_app_apply _ _ _ _).trans (congrArg (gW.app (op ⦋0⦌))
        ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) q).symm.trans
          (NatTrans.comp_app_apply _ _ _ _))))))

variable (hX : IsSolid X)

/-- **Pairs with a universal cap are the chosen ones.** -/
theorem mem_upperClasses_iff (h₁ : θ.hom ≫ pullback.fst _ _ = pullback.fst _ _)
    (h₂ : θ.hom ≫ pullback.snd _ _ ≫
        faceEval (topEdge 2 3 (Fin.le_last 2)) topEdge_mem_rightEdge ≫ loopSquare X p =
      pullback.snd _ _ ≫ faceEval squareFace squareFace_mem)
    (c : SSet.π₀ (pullback w (edgeEndsMap (loopFibre X p)) : SSet.{0})) :
    c ∈ upperClasses hX (loopSub X p).ι w (upperTop gW) ↔
      SSet.mapπ₀ θ.inv c ∈ SSet.mapπ₀ (pullback.snd gW (reverseBoundaryMap X)) ⁻¹'
        capClasses hX.isPlane_bottomPlane.reverse_snd := by
  have hinv : ∀ y, θ.hom.app (op ⦋0⦌) (θ.inv.app (op ⦋0⦌) y) = y := fun y ↦
    (NatTrans.comp_app_apply _ _ _ _).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app θ.inv_hom_id (op ⦋0⦌)) y)
  constructor
  · rintro ⟨y, rfl, v, hv, hbox, htop⟩
    have hqb := capBox_of_upperPairs h₂ (θ.inv.app (op ⦋0⦌) y)
    have hqt := capTop_of_upperPairs h₁ (θ.inv.app (op ⦋0⦌) y)
    rw [hinv] at hqb hqt
    have hv' : (pullback.snd gW (reverseBoundaryMap X)).app (op ⦋0⦌) (θ.inv.app (op ⦋0⦌) y) = v :=
      Types.ext_of_isPullback ((isPullback_capBox_capTop
          (Values.reverse 1 (bottomPlane X))).map ((evaluation _ _).obj (op ⦋0⦌)))
        ((faceEval_app_zero _ _ _).trans
          ((hqb.trans hbox.symm).trans (faceEval_app_zero _ _ _).symm))
        ((faceEval_app_zero _ _ _).trans
          ((hqt.trans htop.symm).trans (faceEval_app_zero _ _ _).symm))
    rw [Set.mem_preimage, SSet.mapπ₀_mk, SSet.mapπ₀_mk, hv']
    exact mk_mem_capClasses_iff.2 hv
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    rw [Set.mem_preimage, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    intro hv
    refine ⟨y, rfl, _, mk_mem_capClasses_iff.1 hv, ?_, ?_⟩
    · exact (capBox_of_upperPairs h₂ _).trans (congrArg _ (congrArg _ (hinv y)))
    · exact (capTop_of_upperPairs h₁ _).trans (congrArg _ (congrArg _ (hinv y)))

/-- **Upper halves from the pairs one dimension down.**  If pairs of a band and a universal cap of
the bottom plane read backwards are the upper halves, these are the chosen pairs of their bands
and right short edges, and their right short edges have as squares those of the caps. -/
theorem exists_upperHalves_of_pairs
    (hw : gW ≫ boundarySides (Values.reverse 1 (bottomPlane X)) = w ≫ endsToSides X p)
    {MV : SSet.{0}} [SSet.KanComplex MW] {s : MV ⟶ MW}
    (ρ : MV ⟶ pullback gW (reverseBoundaryMap X)) (hs : ρ ≫ pullback.fst _ _ = s)
    {hmem : ∀ z, SSet.π₀.mk (ρ.app (op ⦋0⦌) z) ∈
      SSet.mapπ₀ (pullback.snd gW (reverseBoundaryMap X)) ⁻¹'
        capClasses hX.isPlane_bottomPlane.reverse_snd}
    (hρ : Canon.IsWeakEquivalence (componentsLift
      (SSet.mapπ₀ (pullback.snd gW (reverseBoundaryMap X)) ⁻¹'
        capClasses hX.isPlane_bottomPlane.reverse_snd) ρ hmem)) :
    ∃ r : MV ⟶ mapSpace (shape rightEdge).toDiagram (loopFibre X p),
      ∃ hr : r ≫ edgeEndsMap (loopFibre X p) = s ≫ w,
      r ≫ faceEval (topEdge 2 3 (Fin.le_last 2)) topEdge_mem_rightEdge ≫ loopSquare X p =
          ρ ≫ pullback.snd _ _ ≫ faceEval squareFace squareFace_mem ∧
      ∃ h, Canon.IsWeakEquivalence (componentsLift (upperClasses hX (loopSub X p).ι w
        (upperTop gW)) (pullback.lift s r hr.symm) h) := by
  obtain ⟨θ, h₁, h₂⟩ := exists_upperPairsIso gW w hw
  have hr : (ρ ≫ θ.hom ≫ pullback.snd _ _) ≫ edgeEndsMap (loopFibre X p) = s ≫ w := by
    rw [← hs, ← h₁]
    simp only [Category.assoc, pullback.condition]
  refine ⟨ρ ≫ θ.hom ≫ pullback.snd _ _, hr, by simp only [Category.assoc, h₂], ?_⟩
  have e : pullback.lift s (ρ ≫ θ.hom ≫ pullback.snd _ _) hr.symm = ρ ≫ θ.hom :=
    pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc, h₁, hs])
      (by rw [pullback.lift_snd, Category.assoc])
  rw [e]
  have := Canon.mapSpace.fibration_precomp (shapeMap cornerBoundary_le)
    hX.isPlane_bottomPlane.reverse_snd.fibrant
  have := Canon.mapSpace.fibration_precomp
    (shapeMap (inf_le_right : cornerLeft ⊓ rightEdge ≤ rightEdge))
    (isInjectivelyFibrant_loopFibre X p hX.fibrant)
  have := Canon.fibration_pullback_fst gW (reverseBoundaryMap X)
  have := Canon.fibration_pullback_fst w (edgeEndsMap (loopFibre X p))
  have hY : SSet.KanComplex (pullback gW (reverseBoundaryMap X) : SSet.{0}) :=
    isFibrant_of_fibration (pullback.fst gW (reverseBoundaryMap X))
  have hY' : SSet.KanComplex (pullback w (edgeEndsMap (loopFibre X p)) : SSet.{0}) :=
    isFibrant_of_fibration (pullback.fst w (edgeEndsMap (loopFibre X p)))
  have hset : upperClasses hX (loopSub X p).ι w (upperTop gW) =
      SSet.mapπ₀ θ.inv ⁻¹' (SSet.mapπ₀ (pullback.snd gW (reverseBoundaryMap X)) ⁻¹'
        capClasses hX.isPlane_bottomPlane.reverse_snd) :=
    Set.ext fun c ↦ (mem_upperClasses_iff hX h₁ h₂ c).trans Set.mem_preimage.symm
  rw [hset]
  exact ⟨fun z ↦ by
      rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, Category.assoc, θ.hom_inv_id,
        Category.comp_id]
      exact hmem z,
    CobordismLow.Slices.isWeakEquivalence_componentsLift_preimage (.of_isIso θ.inv) _
      (by rw [Category.assoc, θ.hom_inv_id, Category.comp_id]) hρ _⟩

end TangleGeneral.Values

end
