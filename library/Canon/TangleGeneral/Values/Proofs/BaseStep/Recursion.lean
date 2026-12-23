import Canon.TangleGeneral.Assembly.Proofs.StepPairsBelow
import Canon.TangleGeneral.Targets.Proofs.Reverse
import Canon.TangleGeneral.Values.Proofs.BaseStep.TriangleCaps
import Canon.TangleGeneral.Values.Proofs.Pointed.Solid
import Canon.TangleGeneral.Values.Proofs.Pointed.SolidReverse

/-!
# The base of the caps from the based plane one dimension down

The based plane is the based fibre of the based solid, whose bottom plane read backwards is the
based plane of the truncation of the target read backwards.  So when boundaries with universal
caps are lower halves there, and theories on the band read into these boundaries by a weak
equivalence, the upper halves are the pairs of a band and a universal cap, and the same holds in
the based plane of the target.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_capPairs_of_iso`: pairs over isomorphic boundaries.
* `TangleGeneral.Values.basedPlane_pointed_succ`: the based plane as a pointed based fibre.
* `TangleGeneral.Values.isWeakEquivalence_capPairs_basedPlane_of_below`: **the step**.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  SSet.modelCategoryQuillen
open CobordismLow.Local (capPairs pairCorner cornerBoundary cornerBoundary_le)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Values

/-- **Pairs over isomorphic boundaries with the same chosen caps.** -/
theorem isWeakEquivalence_capPairs_of_iso {N S S' B B' K : SSet.{0}} [SSet.KanComplex N]
    {g : N ⟶ S} {π : B ⟶ S} [Fibration π] {g' : N ⟶ S'} {π' : B' ⟶ S'} [Fibration π']
    (r : S ≅ S') (e : B ≅ B') (hg : g ≫ r.hom = g') (hπ : π ≫ r.hom = e.hom ≫ π')
    {U : Set (SSet.π₀ B)} {U' : Set (SSet.π₀ B')} (hU : SSet.mapπ₀ e.hom ⁻¹' U' = U) {ev : N ⟶ K}
    (h : Canon.IsWeakEquivalence ((capPairs g' π' U').ι ≫ pullback.fst _ _ ≫ ev)) :
    Canon.IsWeakEquivalence ((capPairs g π U).ι ≫ pullback.fst _ _ ≫ ev) := by
  have := Canon.fibration_pullback_fst g π
  have := Canon.fibration_pullback_fst g' π'
  have : SSet.KanComplex (pullback g π : SSet.{0}) := isFibrant_of_fibration (pullback.fst g π)
  have : SSet.KanComplex (pullback g' π' : SSet.{0}) :=
    isFibrant_of_fibration (pullback.fst g' π')
  let φ : pullback g π ⟶ pullback g' π' :=
    pullback.map g π g' π' (𝟙 _) e.hom r.hom (by rw [hg, Category.id_comp]) hπ
  have hiff : ∀ z, z ∈ SSet.mapπ₀ (pullback.snd g π) ⁻¹' U ↔
      SSet.mapπ₀ φ z ∈ SSet.mapπ₀ (pullback.snd g' π') ⁻¹' U' := fun z ↦ by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
    rw [Set.mem_preimage, Set.mem_preimage, ← hU, Set.mem_preimage, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
      SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    exact Iff.of_eq (congrArg (fun f : pullback g π ⟶ B' ↦ SSet.π₀.mk (f.app (op ⦋0⦌) z) ∈ U')
      (pullback.lift_snd _ _ _).symm)
  let l := componentsLift _ ((capPairs g π U).ι ≫ φ) fun z ↦ by
    rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk φ]
    exact (hiff _).1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ z)
  have hl := Canon.isWeakEquivalence_componentsLift (Canon.IsWeakEquivalence.of_isIso φ) hiff
    (Canon.componentsLift_ι _ _ _ : l ≫ _ = _)
  have hfst : φ ≫ pullback.fst g' π' = pullback.fst g π :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have he : l ≫ (capPairs g' π' U').ι ≫ pullback.fst _ _ ≫ ev =
      (capPairs g π U).ι ≫ pullback.fst _ _ ≫ ev := by
    rw [Canon.componentsLift_ι_assoc, Category.assoc, reassoc_of% hfst]
  rw [← he]
  exact hl.comp h

/-- Maps into isomorphic diagrams are isomorphic. -/
def postcompIso (A : Local.Diagram 2) {Y Y' : Local.Diagram 2} (φ : Y ≅ Y') :
    mapSpace A Y ≅ mapSpace A Y' where
  hom := mapSpace.postcomp A φ.hom
  inv := mapSpace.postcomp A φ.inv
  hom_inv_id := by rw [← mapSpace.postcomp_comp, φ.hom_inv_id, mapSpace.postcomp_id]
  inv_hom_id := by rw [← mapSpace.postcomp_comp, φ.inv_hom_id, mapSpace.postcomp_id]

/-- **The based plane with its base object is the based fibre of the based solid.** -/
theorem basedPlane_pointed_succ (j : ℕ) (X : Local.Diagram (j + 3))
    (x : NUpleSimplicialSpace.Obj X) :
    (⟨basedPlane (j + 1) X x, basedPoint (j + 1) X x⟩ :
        Σ Y : Local.Diagram 2, NUpleSimplicialSpace.Obj Y) =
      ⟨loopFibre (basedSolid j X x) (basedSolidPoint j X x),
        loopPoint (basedSolid j X x) (basedSolidPoint j X x)⟩ := by
  induction j
  case zero => rfl
  case succ j ih => exact ih (loopFibre X x) (loopPoint X x)

variable {N MU MV MW : SSet.{0}} [SSet.KanComplex N] [SSet.KanComplex MU] [SSet.KanComplex MV]
  [SSet.KanComplex MW]

/-- The triangle form of the base of the caps, in a plane which is a based fibre. -/
theorem isWeakEquivalence_capPairs_of_eq_loopFibre {S : Local.Diagram 3}
    {p : NUpleSimplicialSpace.Obj S} (hS : IsSolid S) (hA : AdmitsAdjoints 2 S)
    {Y : Local.Diagram 2} {y : NUpleSimplicialSpace.Obj Y}
    (e : (⟨Y, y⟩ : Σ Y : Local.Diagram 2, NUpleSimplicialSpace.Obj Y) =
      ⟨loopFibre S p, loopPoint S p⟩)
    (hY : IsPlane Y) {τ : N ⟶ Y.obj (op (DualPart.cellIndex 2 0))}
    (hτ : ∀ v : Fin 2, τ ≫ Y.map (triangleVertex (![0, 2] v)) = SSet.const (objPoint y _))
    {u : MU ⟶ MW} [Fibration u] {s : MV ⟶ MW}
    {eL : MU ⟶ Y.obj (op (DualPart.cellIndex 1 0))}
    {eR : MV ⟶ Y.obj (op (DualPart.cellIndex 1 0))}
    {eW : MW ⟶ Y.obj (op (DualPart.cellIndex 0 0))}
    (hL : eL ≫ Y.map (edgeEnd 0) = SSet.const (objPoint y _))
    (hR : eR ≫ Y.map (edgeEnd 1) = SSet.const (objPoint y _))
    (hu : eL ≫ Y.map (edgeEnd 1) = u ≫ eW) (hs : eR ≫ Y.map (edgeEnd 0) = s ≫ eW)
    {a : N ⟶ MU} {b : N ⟶ MV} (hab : a ≫ u = b ≫ s)
    (hψ : Canon.IsWeakEquivalence (pullback.lift a b hab))
    (hτl : τ ≫ Y.map (triangleEdge 2) = a ≫ eL) (hτr : τ ≫ Y.map (triangleEdge 0) = b ≫ eR)
    {τW : MW ⟶ (bottomPlane S).obj (op (DualPart.cellIndex 2 0))}
    (hτW : ∀ v : Fin 2, τW ≫ (bottomPlane S).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (bottomPoint S p) _))
    (hlong : τW ≫ (bottomPlane S).map (triangleEdge 1) =
      eW ≫ (eqToHom (congrArg Sigma.fst e)).app _ ≫ lowerVertex S p)
    (hlow : ∀ c : MU ⟶ mapSpace (shape pairCorner).toDiagram (bottomPlane S),
      c ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ = u ≫ boundaryReading τW hτW →
      c ≫ faceEval squareFace squareFace_mem =
        eL ≫ (eqToHom (congrArg Sigma.fst e)).app _ ≫ lowerSquare S p →
      ∀ z, SSet.π₀.mk (c.app (op ⦋0⦌) z) ∈ capClasses hS.isPlane_bottomPlane)
    (hupp : ∀ ρ : MV ⟶ pullback (boundaryReading (Y := Values.reverse 1 (bottomPlane S)) τW
        (reverse_outer_vertices hτW)) (reverseBoundaryMap S),
      ρ ≫ pullback.fst _ _ = s →
      ρ ≫ pullback.snd _ _ ≫ faceEval squareFace squareFace_mem =
        eR ≫ (eqToHom (congrArg Sigma.fst e)).app _ ≫ loopSquare S p →
      ∃ h, Canon.IsWeakEquivalence (componentsLift
        (SSet.mapπ₀ (pullback.snd (boundaryReading (Y := Values.reverse 1 (bottomPlane S)) τW
          (reverse_outer_vertices hτW)) (reverseBoundaryMap S)) ⁻¹'
            capClasses hS.isPlane_bottomPlane.reverse_snd) ρ h)) :
    Canon.IsWeakEquivalence
      ((capPairs (boundaryReading τ hτ) (mapSpace.precomp (shapeMap cornerBoundary_le) Y)
        (capClasses hY)).ι ≫ pullback.fst _ _ ≫ a) := by
  cases e
  simp only [eqToHom_refl, NatTrans.id_app, Category.id_comp] at hlong hlow hupp
  have := IsSolid.isWeakEquivalence_capPairs_of_triangles hS hA hτ hL hR hu hs hψ
    (hτl.trans (congrArg (· ≫ eL) (pullback.lift_fst a b hab).symm))
    (hτr.trans (congrArg (· ≫ eR) (pullback.lift_snd a b hab).symm)) hτW hlong hlow hupp
    (Canon.IsWeakEquivalence.of_isIso (𝟙 MU))
  rwa [Category.comp_id, pullback.lift_fst] at this

variable {j k : ℕ} {X : Local.Diagram (j + 3)}

/-- The target one dimension down, read backwards in its last direction. -/
abbrev reversedTruncation (X : Local.Diagram (j + 3)) : Local.Diagram (j + 2) :=
  Values.reverse (Fin.last (j + 1)) ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X)

/-- It is an injectively fibrant target. -/
theorem isTangleTarget_reversedTruncation (hX : IsTangleTarget k X)
    (hf : Canon.IsInjectivelyFibrant X) :
    IsTangleTarget k (reversedTruncation X) ∧
      Canon.IsInjectivelyFibrant (reversedTruncation X) :=
  ⟨(IsTangleTarget.truncation hX).revDirections _, isInjectivelyFibrant_reverse _
    (Canon.IsInjectivelyFibrant.of_adjunction
      ((appendInitAdjunction (j + 2)).whiskerLeft SSet.{0}) hf)⟩

/-- **The step.**  In the based plane of a target boundaries with universal caps are lower halves
when they are in that of the reversed truncation, theories on the band read there by a weak
equivalence with homotopic boundaries under which upper halves are lower halves, and the corners
of theories on the halves are universal caps. -/
theorem isWeakEquivalence_capPairs_basedPlane_of_below (hX : IsTangleTarget k X)
    (hf : Canon.IsInjectivelyFibrant X) (hk : k ≤ j + 1) (x : NUpleSimplicialSpace.Obj X)
    (hY : IsPlane (basedPlane (j + 1) X x))
    {τ : N ⟶ (basedPlane (j + 1) X x).obj (op (DualPart.cellIndex 2 0))}
    (hτ : ∀ v : Fin 2, τ ≫ (basedPlane (j + 1) X x).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (basedPoint (j + 1) X x) _))
    {u : MU ⟶ MW} [Fibration u] {s : MV ⟶ MW}
    {eL : MU ⟶ (basedPlane (j + 1) X x).obj (op (DualPart.cellIndex 1 0))}
    {eR : MV ⟶ (basedPlane (j + 1) X x).obj (op (DualPart.cellIndex 1 0))}
    {eW : MW ⟶ (basedPlane (j + 1) X x).obj (op (DualPart.cellIndex 0 0))}
    (hL : eL ≫ (basedPlane (j + 1) X x).map (edgeEnd 0) =
      SSet.const (objPoint (basedPoint (j + 1) X x) _))
    (hR : eR ≫ (basedPlane (j + 1) X x).map (edgeEnd 1) =
      SSet.const (objPoint (basedPoint (j + 1) X x) _))
    (hu : eL ≫ (basedPlane (j + 1) X x).map (edgeEnd 1) = u ≫ eW)
    (hs : eR ≫ (basedPlane (j + 1) X x).map (edgeEnd 0) = s ≫ eW)
    {a : N ⟶ MU} {b : N ⟶ MV} (hab : a ≫ u = b ≫ s)
    (hψ : Canon.IsWeakEquivalence (pullback.lift a b hab))
    (hτl : τ ≫ (basedPlane (j + 1) X x).map (triangleEdge 2) = a ≫ eL)
    (hτr : τ ≫ (basedPlane (j + 1) X x).map (triangleEdge 0) = b ≫ eR)
    {τW : MW ⟶ (bottomPlane (basedSolid j X x)).obj (op (DualPart.cellIndex 2 0))}
    (hτW : ∀ v : Fin 2, τW ≫ (bottomPlane (basedSolid j X x)).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (bottomPoint _ (basedSolidPoint j X x)) _))
    (hlong : τW ≫ (bottomPlane (basedSolid j X x)).map (triangleEdge 1) =
      eW ≫ (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ j X x))).app _ ≫
        lowerVertex _ (basedSolidPoint j X x))
    (hlow : ∀ c : MU ⟶ mapSpace (shape pairCorner).toDiagram (bottomPlane (basedSolid j X x)),
      c ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ = u ≫ boundaryReading τW hτW →
      c ≫ faceEval squareFace squareFace_mem =
        eL ≫ (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ j X x))).app _ ≫
          lowerSquare _ (basedSolidPoint j X x) →
      ∀ (hb : IsPlane (bottomPlane (basedSolid j X x))) z,
        SSet.π₀.mk (c.app (op ⦋0⦌) z) ∈ capClasses hb)
    (hmem : ∀ ρ : MV ⟶ pullback (boundaryReading
        (Y := Values.reverse 1 (bottomPlane (basedSolid j X x))) τW
        (reverse_outer_vertices hτW)) (reverseBoundaryMap (basedSolid j X x)),
      ρ ≫ pullback.fst _ _ = s →
      ρ ≫ pullback.snd _ _ ≫ faceEval squareFace squareFace_mem =
        eR ≫ (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ j X x))).app _ ≫
          loopSquare _ (basedSolidPoint j X x) →
      ∀ (hb : IsPlane (Values.reverse 1 (bottomPlane (basedSolid j X x)))) z,
        SSet.π₀.mk ((ρ ≫ pullback.snd _ _).app (op ⦋0⦌) z) ∈ capClasses hb)
    {N' K : SSet.{0}} [SSet.KanComplex N']
    {g' : N' ⟶ mapSpace (shape cornerBoundary).toDiagram
      (basedPlane j (reversedTruncation X) (truncationBase X x))}
    {r : N' ⟶ K}
    (h' : ∀ hY' : IsPlane (basedPlane j (reversedTruncation X) (truncationBase X x)),
      Canon.IsWeakEquivalence ((capPairs g' (mapSpace.precomp (shapeMap cornerBoundary_le) _)
        (capClasses hY')).ι ≫ pullback.fst _ _ ≫ r))
    {e : MW ⟶ N'} (he : Canon.IsWeakEquivalence e)
    (hg : Canon.IsHomotopic
      (boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid j X x))) τW
          (reverse_outer_vertices hτW) ≫
        mapSpace.postcomp _ (bottomPlaneReverseIso j X x).hom) (e ≫ g'))
    (hup : Canon.IsWeakEquivalence (s ≫ e ≫ r)) :
    Canon.IsWeakEquivalence
      ((capPairs (boundaryReading τ hτ) (mapSpace.precomp (shapeMap cornerBoundary_le) _)
        (capClasses hY)).ι ≫ pullback.fst _ _ ≫ a) := by
  have hC : ∀ i : Fin (j + 3), j + 1 ≤ (i : ℕ) → SatisfiesCSS X i :=
    fun i hi ↦ hX.satisfiesCSS i (hk.trans hi)
  have hS := isSolid_basedSolid j x hf hX.isNFoldSegal hC
  have hA := admitsAdjoints_basedSolid j x hf hX.isNFoldSegal hC
    (hX.admitsAdjoints (j + 2) (hk.trans (Nat.le_succ _)) (Nat.lt_succ_self _))
  obtain ⟨hT, hTf⟩ := isTangleTarget_reversedTruncation hX hf
  have hY' : IsPlane (basedPlane j (reversedTruncation X) (truncationBase X x)) :=
    isPlane_basedPlane j _ hTf hT.isNFoldSegal (hT.satisfiesCSS _ hk)
  have hb := hS.isPlane_bottomPlane.reverse_snd
  let φ := bottomPlaneReverseIso j X x
  have := mapSpace.fibration_precomp (shapeMap cornerBoundary_le) hb.fibrant
  have := mapSpace.fibration_precomp (shapeMap cornerBoundary_le) hY'.fibrant
  have := mapSpace.kanComplex (X := (shape cornerBoundary).toDiagram) hb.fibrant
  -- the invariant below, in the bottom plane read backwards
  have hpairs := isWeakEquivalence_capPairs_of_iso
    (g := g' ≫ (postcompIso (shape cornerBoundary).toDiagram φ).inv)
    (π := reverseBoundaryMap (basedSolid j X x)) (g' := g')
    (postcompIso (shape cornerBoundary).toDiagram φ)
    (postcompIso (shape pairCorner).toDiagram φ)
    (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (mapSpace_precomp_postcomp _ _) (U := capClasses hb) (U' := capClasses hY')
    (preimage_capClasses_bottomPlaneReverseIso hY') (h' hY')
  have hg' : Canon.IsHomotopic
      (boundaryReading (Y := Values.reverse 1 (bottomPlane (basedSolid j X x))) τW
          (reverse_outer_vertices hτW))
      (e ≫ g' ≫ (postcompIso (shape cornerBoundary).toDiagram φ).inv) := by
    have := hg.postcomp (postcompIso (shape cornerBoundary).toDiagram φ).inv
    rwa [Category.assoc, Category.assoc,
      show mapSpace.postcomp _ φ.hom =
        (postcompIso (shape cornerBoundary).toDiagram φ).hom from rfl,
      Iso.hom_inv_id, Category.comp_id] at this
  refine isWeakEquivalence_capPairs_of_eq_loopFibre hS hA (basedPlane_pointed_succ j X x) hY hτ
    hL hR hu hs hab hψ hτl hτr hτW hlong (fun c h₁ h₂ ↦ hlow c h₁ h₂ _) fun ρ h₁ h₂ ↦ ?_
  have hm : ∀ z, SSet.π₀.mk (ρ.app (op ⦋0⦌) z) ∈
      SSet.mapπ₀ (pullback.snd _ (reverseBoundaryMap (basedSolid j X x))) ⁻¹' capClasses hb :=
    fun z ↦ by
      rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply]
      exact hmem ρ h₁ h₂ hb z
  exact ⟨hm, isWeakEquivalence_componentsLift_of_capPairs hpairs he hg' ρ hm hup
    (Canon.IsHomotopic.of_eq (by rw [reassoc_of% h₁]))⟩

end TangleGeneral.Values
