import Canon.CobordismGeneral.Values.Proofs.LowerUnits.BirthPath
import Canon.TangleGeneral.Values.Proofs.Exchange.Planes.RegularBirths

/-!
# The corners of the regular births in the bottom plane

Models on the corner of a configuration of a cancelling pair which end at the symmetric corner
give maps in the component of the corner of the birth: the cubic moves to the parabola over the
intervals moving to the symmetric ones.  The reflected cubic over the shifted cuts and the sliding
parabola over the strips of an end of the exchange end there.

## Main definitions

* `TangleGeneral.Values.centredGraph`: the cubic moving to the parabola.

## Main results

* `TangleGeneral.Values.π₀_mk_symmetricCorner`: models ending at the symmetric corner.
* `TangleGeneral.Values.π₀_mk_shiftedCorner_planeMirror`: **the two births have one corner.**
* `TangleGeneral.Values.π₀_mk_slidingCorner`: **the sliding corners are corners of the birth.**
-/

open CategoryTheory Simplicial Opposite Set HigherCat
open CobordismLow (MovingGrid)
open CobordismLow.Sites (pairGrid pairProfile)
open CobordismLow.Local (pairIndex pairRegion pairCorner)
open CobordismGeneral.Values (mirrorRegion shiftVertices symmetricGrid centredGrid centredProfile
  shiftedReflection shiftedReflection_symmetricGrid reflectGrid isTransverse_corner
  isTransverse_shiftedReflection IsBirthEnd birthPlane slidingGrid slidingProfile
  isTransverse_sliding)
open Canon (mapSpace)
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} {ε : ℝ}

/-- Models on the mirrored configuration, read on the corner inside it, agreeing with others give
equal maps. -/
theorem shiftedCorner_comp_memberMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : SolidGrid E ((appendZeroFunctor 2 1).obj pairIndex)} {q : (Fin 2 → ℝ) × E → ℝ}
    (h : IsShapeModel τ (appendZeroFunctor 2 1) mirrorRegion G q)
    {G' : SolidGrid F ((appendZeroFunctor 2 1).obj pairIndex)} {q' : (Fin 2 → ℝ) × F → ℝ}
    (h' : IsShapeModel τ (appendZeroFunctor 2 1) pairCorner G' q') (p : E) (p' : F)
    (hlo : ∀ r y, (G.reindex ((appendZeroFunctor 2 1).map shiftVertices)).lo r y p =
      G'.lo r y p')
    (hhi : ∀ r y, (G.reindex ((appendZeroFunctor 2 1).map shiftVertices)).hi r y p =
      G'.hi r y p')
    (hq : ∀ z, q (z, p) = q' (z, p')) : shiftedCorner ≫ h.memberMap p = h'.memberMap p' := by
  ext J L x
  obtain ⟨⟨n⟩⟩ := L
  have hs := labelledFace_shiftVertices_comp_mem x.1 x.2
  have e := τ.value_congr_along (h (shiftVertices.op ≫ x.1) hs).1
    (h (shiftVertices.op ≫ x.1) hs).2 (h' x.1 x.2).1 (h' x.1 x.2).2
    (ContinuousAffineMap.const ℝ ℝ p) (ContinuousAffineMap.const ℝ ℝ p')
    (fun r y _ ↦ by simpa [SolidGrid.reindex] using hlo r _)
    (fun r y _ ↦ by simpa [SolidGrid.reindex] using hhi r _)
    (fun z _ ↦ hq z) fun _ : Fin (n + 1) ↦ (0 : ℝ)
  have := congrArg SSet.yonedaEquiv e
  rw [yonedaEquiv_codiscSimplex_comp, yonedaEquiv_codiscSimplex_comp] at this
  exact this

/-- Equal intervals of the plane stay equal with one near zero in the last direction. -/
theorem planeConst_congr {k : Fin 2 → SimplexCategory}
    {D D' : MovingGrid PUnit fun r ↦ (k r).len}
    (h : ∀ r y, D.lo r y ⟨⟩ = D'.lo r y ⟨⟩ ∧ D.hi r y ⟨⟩ = D'.hi r y ⟨⟩) :
    ∀ (r : Fin 3) (y : Fin (((appendZeroFunctor 2 1).obj k r).len + 1)),
      (planeConst D).lo r y 0 = (planeConst D').lo r y 0 ∧
        (planeConst D).hi r y 0 = (planeConst D').hi r y 0 := fun r y ↦
  match r, y with
  | 0, y => h 0 y
  | 1, y => h 1 y
  | 2, _ => ⟨rfl, rfl⟩

/-- The moving height at the two ends. -/
theorem movingHeight_ends (ε : ℝ) (g : ℝ × ℝ → ℝ) (z : Fin 2 → ℝ) :
    movingHeight ε g (z, 0) = ε * (z 1 - g (z 0, 0)) ∧
      movingHeight ε g (z, 1) = ε * (z 1 - g (z 0, 1)) := by
  simp [movingHeight, CobordismGeneral.Values.planeHeight,
    Real.smoothTransition.zero_of_nonpos le_rfl, Real.smoothTransition.one_of_one_le le_rfl]

/-- The cubic moving to the parabola with its minimum at zero. -/
def centredGraph (x : ℝ × ℝ) : ℝ :=
  (1 - x.2) * pairProfile 0 (x.1 + x.2) + x.2 * ((x.1 + x.2 - 1) ^ 2 - 6 / 5)

/-- It is smooth. -/
theorem contDiff_centredGraph : ContDiff ℝ ∞ centredGraph := by
  unfold centredGraph pairProfile
  fun_prop

/-- The corner of a map out of the configuration is its composite with the inclusion. -/
theorem regionCorner_ofHom {X : Local.Diagram 2} (w : (shape pairRegion).toDiagram ⟶ X) :
    regionCorner (mapSpace.ofHom w) = mapSpace.ofHom (shapeMap
      (CobordismLow.Local.pairCorner_le_old.trans (CobordismLow.Local.pairOld_le.trans
        CobordismLow.Local.pairCell_le)) ≫ w) := by
  simp only [regionCorner, oldData, toCorner, mapSpace.precomp_ofHom]
  refine congrArg mapSpace.ofHom ?_
  rw [← Category.assoc]
  exact congrArg (· ≫ w) rfl

variable {D₀ D₁ : MovingGrid PUnit fun r ↦ (pairIndex r).len} {g : ℝ × ℝ → ℝ}

/-- **Models on the corner which end at the symmetric corner** are in the component of the corner
of the birth. -/
theorem π₀_mk_symmetricCorner (hτ : τ.AllowsRegular) (hε : |ε| = 1)
    (h : IsShapeModel τ (appendZeroFunctor 2 1) pairCorner (planeSolid D₀ D₁) (movingHeight ε g))
    (hD : ∀ r y, D₁.lo r y ⟨⟩ = symmetricGrid.lo r y ⟨⟩ ∧ D₁.hi r y ⟨⟩ = symmetricGrid.hi r y ⟨⟩)
    (hg : ∀ X, g (X, 1) = X ^ 2 - 6 / 5) :
    SSet.π₀.mk (mapSpace.ofHom (h.memberMap 0)) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom (planeBirth hτ hε))) := by
  have hC : IsShapeModel τ (appendZeroFunctor 2 1) pairCorner
      (planeSolid (pairGrid PUnit) symmetricGrid) (movingHeight ε centredGraph) :=
    isShapeModel_plane (D₀ := pairGrid PUnit) (D₁ := symmetricGrid) contDiff_centredGraph hε hτ
      fun f hf ↦ isTransverse_corner (CobordismLow.Local.vertexIndex 1 f.unop) hf
        (isSome_colour_vertexIndex f.unop)
  rw [regionCorner_ofHom]
  refine (h.π₀_mk_memberMap 0 1).trans (Eq.trans ?_ ((hC.π₀_mk_memberMap 1 0).trans ?_))
  · refine congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v))
      (h.memberMap_congr hC 1 1 (fun r y ↦ ?_) (fun r y ↦ ?_) fun z ↦ ?_)
    · exact (planeSolid_ends _ _ r y).2.1.trans
        ((planeConst_congr hD r y).1.trans (planeSolid_ends _ _ r y).2.1.symm)
    · exact (planeSolid_ends _ _ r y).2.2.trans
        ((planeConst_congr hD r y).2.trans (planeSolid_ends _ _ r y).2.2.symm)
    · simp [movingHeight_ends, centredGraph, hg]
  · exact congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v))
      (hC.memberMap_congr (IsShapeModel.mono (isShapeModel_planeBirth hτ hε)
          (CobordismLow.Local.pairCorner_le_old.trans (CobordismLow.Local.pairOld_le.trans
            CobordismLow.Local.pairCell_le))) 0 0
        (fun r y ↦ (planeSolid_ends _ _ r y).1.1.trans (planeSolid_ends _ _ r y).1.1.symm)
        (fun r y ↦ (planeSolid_ends _ _ r y).1.2.trans (planeSolid_ends _ _ r y).1.2.symm)
        fun z ↦ by simp [movingHeight_ends, centredGraph])

/-- **The two births have one corner.** -/
theorem π₀_mk_shiftedCorner_planeMirror (hτ : τ.AllowsRegular) (hε : |ε| = 1) :
    SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ planeMirror hτ hε)) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom (planeBirth hτ hε))) := by
  have hr : ∀ (y : Fin 4) (v : I),
      (planeMove (shiftedReflection (pairGrid PUnit)) (shiftedReflection symmetricGrid)).lo 0 y v =
          (shiftedReflection centredGrid).lo 0 y v ∧
        (planeMove (shiftedReflection (pairGrid PUnit))
            (shiftedReflection symmetricGrid)).hi 0 y v =
          (shiftedReflection centredGrid).hi 0 y v := fun y v ↦ by
    simp [centredGrid, shiftedReflection, reflectGrid, planeMove, MovingGrid.comap,
      MovingGrid.mix, MovingGrid.reindex]
    constructor <;> ring
  have hR : IsShapeModel τ (appendZeroFunctor 2 1) pairCorner
      (planeSolid (shiftedReflection (pairGrid PUnit)) (shiftedReflection symmetricGrid))
      (movingHeight ε fun x ↦ centredGraph (-x.1, x.2)) :=
    isShapeModel_plane (g := fun x ↦ centredGraph (-x.1, x.2))
      (D₀ := shiftedReflection (pairGrid PUnit)) (D₁ := shiftedReflection symmetricGrid)
      (contDiff_centredGraph.comp (contDiff_fst.neg.prodMk contDiff_snd)) hε hτ fun f hf ↦
      isTransverse_congr (isTransverse_shiftedReflection
        (CobordismLow.Local.vertexIndex 1 f.unop) hf (isSome_colour_vertexIndex f.unop)) id
        (Fin.forall_fin_two.2 ⟨fun y v ↦ hr _ v, fun y v ↦ ⟨rfl, rfl⟩⟩) fun _ _ ↦ rfl
  refine Eq.trans ?_ (π₀_mk_symmetricCorner hτ hε hR shiftedReflection_symmetricGrid
    fun X ↦ by simp [centredGraph])
  refine congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v))
    (shiftedCorner_comp_memberMap _ hR 0 0 (fun r y ↦ ?_) (fun r y ↦ ?_) fun z ↦ ?_)
  · rw [planeSolid_reindex]
    exact (planeSolid_ends _ _ r y).1.1.trans (planeSolid_ends _ _ r y).1.1.symm
  · rw [planeSolid_reindex]
    exact (planeSolid_ends _ _ r y).1.2.trans (planeSolid_ends _ _ r y).1.2.symm
  · simp [movingHeight_ends, centredGraph]

/-- **The sliding corners are corners of the birth**: the parabola over the strips of an end of
the exchange gives a map in the component of the corner of the birth. -/
theorem π₀_mk_slidingCorner {θ : pairIndex ⟶ pairIndex} (h : IsBirthEnd ε θ)
    (hτ : τ.AllowsRegular)
    (hm : IsShapeModel τ (appendZeroFunctor 2 1) pairCorner
      (planeSolid (k := pairIndex) ((birthPlane h.abs_eq.le).reindex fun r ↦ (θ r).toOrderHom)
        ((birthPlane h.abs_eq.le).reindex fun r ↦ (θ r).toOrderHom))
      (movingHeight ε fun x ↦ x.1 ^ 2 - ε * x.1)) :
    SSet.π₀.mk (mapSpace.ofHom (hm.memberMap 0)) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom (planeBirth hτ h.abs_eq))) := by
  have hS : IsShapeModel τ (appendZeroFunctor 2 1) pairCorner
      (planeSolid (k := pairIndex) ((birthPlane h.abs_eq.le).reindex fun r ↦ (θ r).toOrderHom)
        symmetricGrid)
      (movingHeight ε fun x ↦ x.1 ^ 2 - (1 - x.2) * ε * x.1 - 6 / 5 * x.2) :=
    isShapeModel_plane (g := fun x ↦ x.1 ^ 2 - (1 - x.2) * ε * x.1 - 6 / 5 * x.2) (by fun_prop)
      h.abs_eq hτ fun f hf ↦ isTransverse_sliding h h.abs_eq.le
        (CobordismLow.Local.vertexIndex 1 f.unop) hf (isSome_colour_vertexIndex f.unop)
  refine Eq.trans ?_ (π₀_mk_symmetricCorner hτ h.abs_eq hS (fun r y ↦ ⟨rfl, rfl⟩)
    fun X ↦ by simp)
  exact congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v)) (hm.memberMap_congr hS 0 0
    (fun r y ↦ (planeSolid_ends _ _ r y).1.1.trans (planeSolid_ends _ _ r y).1.1.symm)
    (fun r y ↦ (planeSolid_ends _ _ r y).1.2.trans (planeSolid_ends _ _ r y).1.2.symm)
    fun z ↦ by simp [movingHeight_ends])

end TangleGeneral.Values

end
