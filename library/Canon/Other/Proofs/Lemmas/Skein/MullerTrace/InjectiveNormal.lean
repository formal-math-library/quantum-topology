import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeCount
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalSystem.Motion
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideDisc
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftHeightField
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SlidDiagram
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningGeneralPosition
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.NormalSystem
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Reduction
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ShadowIsotopy

/-!
# Injectivity from the leading terms of normal diagrams

A slid irreducible diagram moved by a diffeomorphism fixing the boundary has no back piece on a
boundary edge, as it would bound a half disc, so slid simple multicurves can be moved to normal
shadows, and two with equal numbers of points on the edges differ by a motion. Hence a map of the
Muller algebra which on a simple multicurve is a unit multiple of the value of a tangle invariant
on the slid tangle is injective, if this invariant gives a normal diagram with positive signs its
crossing numbers as unit lead.

## Main results

* `Canon.SurfaceGluing.isNormalShadow_of_forall_not_isBackPiece`
* `Canon.MarkedSurface.ShiftBoxes.not_isBackPiece_of_isBoundary`
* `Canon.MarkedSurface.ShiftBoxes.exists_isNormalShadow_slideMotion`
* `Canon.MarkedSurface.ShiftBoxes.exists_slideMotion_of_isNormalShadow`
* `Canon.MarkedSurface.MullerAlgebra.injective_of_shiftValue`
-/

noncomputable section

open Set Filter Topology Function Metric MulOpposite
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {S : MarkedSurface}

/-- The shadow of the image of a tangle is the image of its shadow. -/
lemma Skein.StatedTangle.fst_image_map (α : StatedTangle S.punctured)
    (ψ : S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured) :
    Prod.fst '' (α.map ψ).image = ψ '' (Prod.fst '' α.image) := by
  simp only [Tangle.image, StatedTangle.support_map, image_image, proj_framedMap]

/-- A shadow is normal for a cutting when every embedded diagram over it with positive signs is
isotopic to one over it which is in normal position. -/
def SurfaceGluing.IsNormalShadow (G : SurfaceGluing S) (Tp : ∀ k, IdealTriangulation (G.piece k))
    (X : Set S.punctured) : Prop :=
  ∀ α : StatedTangle S.punctured, α.IsPlus → α.IsEmbeddedDiagram → Prod.fst '' α.image = X →
    ∃ (α' : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured),
      α.IsIsotopic α' ∧ α'.IsPlus ∧ G.IsNormal Tp α'.toTangle β ∧ Prod.fst '' α'.image = X

/-- The shadow of an embedded diagram transverse to a triangulation, without trivial loop and
without back piece, is normal. -/
theorem SurfaceGluing.isNormalShadow_of_forall_not_isBackPiece {G : SurfaceGluing S}
    {T : IdealTriangulation S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
    {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {α₀ : Tangle S.punctured} (hd : α₀.IsEmbeddedDiagram)
    (hl : ∀ l, ¬α₀.IsTrivialLoop l) (htr : T.IsTransverseTangle α₀)
    (hback : ∀ c a b p z, ¬T.IsBackPiece α₀ c a b p z) :
    G.IsNormalShadow Tp (Prod.fst '' α₀.image) := by
  intro α hp hα hX
  -- the ends of `α₀` get the heights that `α` has at the same points
  have hends : ∀ q : α₀.End, ∃ e : α.End, (α.endPoint e).proj.1 = (α₀.endPoint q).proj.1 := by
    intro q
    obtain ⟨w, hw⟩ := ((α.toTangle.range_shadow).trans (hX.trans α₀.range_shadow.symm)).ge
      ⟨α₀.endParam q, rfl⟩
    obtain ⟨e, he⟩ := α.toTangle.exists_endPoint_of_mem_support
      (α.toTangle.range_pointAt ▸ mem_range_self w)
      ((congrArg (𝓡∂ 2).IsBoundaryPoint hw).mpr (α₀.isTangleBand.end_boundary q.1 q.2))
    exact ⟨e, (congrArg (fun z : FramedPoint S.punctured => z.proj.1) he).trans hw⟩
  choose e he using hends
  have hinj : ∀ q q', (α₀.endPoint q).proj.1 = (α₀.endPoint q').proj.1 → q = q' := fun q q' h =>
    α₀.endPoint_injective (hd.proj_eq (p := α₀.endParam q) (q := α₀.endParam q') h)
  let u : α₀.End → Ioo (0 : ℝ) 1 := fun q =>
    ⟨(α.endPoint (e q)).height, α.isTangleBand.arc_height _ _ (endTime_mem _)⟩
  have hu : Injective fun q => (α₀.endComponent q, u q) := fun q q' h => by
    have hc : SameBoundaryEdge (α₀.endPoint q).proj.1 (α₀.endPoint q').proj.1 :=
      (Tangle.sameBoundaryEdge_iff_endComponent_eq q q').2 (congrArg Prod.fst h)
    rw [← he q, ← he q'] at hc
    have heq : e q = e q' := by_contra fun hne => α.isTangleBand.heights_ne _ _ hne hc
      (congrArg (fun z : Set S.punctured × Ioo (0 : ℝ) 1 => (z.2 : ℝ)) h)
    exact hinj q q' ((he q).symm.trans (heq ▸ he q'))
  set α₁ := hd.withEndHeights u hu
  have hd₁ : α₁.IsEmbeddedDiagram := hd.isEmbeddedDiagram_withEndHeights hu
  have hsh : ∀ c, α₁.strandShadow c = α₀.strandShadow c := fun c => by cases c <;> rfl
  obtain ⟨H, hH, β, hβ⟩ := exists_isNormal_of_forall_not_isBackPiece htri hG
    (fun c t ht i hi hm => hsh c ▸ htr c t ht i hi (hsh c ▸ hm)) hd₁
    (fun l => by
      by_contra hn
      exact hl l (T.isTrivialLoop_of_forall_notMem_skeleton hd fun t ht =>
        hn ⟨t, (hsh (.inl l)).symm ▸ ht⟩))
    fun c a b p z hz => hback c a b p z
      { lt := hz.lt, left_mem := hz.left_mem, right_mem := hz.right_mem
        left_mem_skeleton := hsh c ▸ hz.left_mem_skeleton
        right_mem_skeleton := hsh c ▸ hz.right_mem_skeleton
        continuousOn := hz.continuousOn, mapsTo := hz.mapsTo
        face_eq := fun t ht => (hz.face_eq t ht).trans (congrFun (hsh c) t)
        left_side := hz.left_side, right_side := hz.right_side }
  set α' : StatedTangle S.punctured := ⟨H.tangle hd₁.isVertical, fun _ => 1⟩
  have himg : Prod.fst '' α'.image = Prod.fst '' α₀.image := by
    rw [← Tangle.range_shadow, ← Tangle.range_shadow]
    refine congrArg range (funext fun q => ?_)
    rcases q with q | q <;> rfl
  have hpos : ∀ q, (α'.endPoint q).proj.1 = (α₀.endPoint q).proj.1 ∧
      (α'.endPoint q).height = (α.endPoint (e q)).height := fun q =>
    ⟨rfl, by
      refine Eq.trans ?_ ((hH q).trans
        (congrArg (fun z : S.punctured × ℝ => z.2) (hd.proj_endPoint_withEndHeights hu q) :))
      show (1 - 1 : ℝ) * _ + 1 * H.arcHeight q.1 (endTime q.2) = _
      ring⟩
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  refine ⟨α', β, StatedTangle.isIsotopic_of_shadow_eq hα (Tangle.Heights.isEmbeddedDiagram_tangle
    H hd₁) (hX.trans himg.symm) (fun p _ _ => (hp p).symm) ?_, fun _ => rfl, hβ, himg⟩
  intro p p' q q' h h' _ hlt
  have key : ∀ p q, (α.endPoint p).proj.1 = (α'.endPoint q).proj.1 → e q = p := fun p q h =>
    α.toTangle.endPoint_injective (hα.proj_eq (p := α.toTangle.endParam (e q))
      (q := α.toTangle.endParam p) ((he q).trans ((hpos q).1.symm.trans h.symm)))
  rw [(hpos q).2, (hpos q').2, key p q h, key p' q' h']
  exact hlt

namespace MarkedSurface

variable (B : ShiftBoxes S)

/-- A slid irreducible diagram moved by a diffeomorphism fixing the boundary has no back piece on
a boundary edge. -/
theorem ShiftBoxes.not_isBackPiece_of_isBoundary (T : IdealTriangulation S) {L : Link S}
    (hL : L.IsIrreducible) {h : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h)
    {ψ : S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
    (hψ : ∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ψ x = x)
    {c : Fin ((B.shiftTangle L h H).toTangle.map ψ).numLoops ⊕
      Fin ((B.shiftTangle L h H).toTangle.map ψ).numArcs} {a b : ℝ}
    {p : Fin T.numFaces × Fin 3} {z : ℝ → EuclideanPlane}
    (he : (T.edge (T.side p.1 p.2)).IsBoundary) :
    ¬T.IsBackPiece ((B.shiftTangle L h H).toTangle.map ψ) c a b p z := by
  classical
  let α := (B.shiftTangle L h H).toTangle
  intro hz
  obtain ⟨ha, hb⟩ := hz.left_mem_inner
  obtain ⟨hc, ha'⟩ := IdealTriangulation.eq_endTime_of_isBoundary hz.left_mem he ha
  obtain ⟨-, hb'⟩ := IdealTriangulation.eq_endTime_of_isBoundary hz.right_mem he hb
  rcases c with i | j
  · simp at hc
  have hlt := hz.lt
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> first
      | exact ⟨rfl, rfl⟩
      | linarith
  have hα : α.IsEmbeddedDiagram := B.isEmbeddedDiagram_shiftTangle hL.1 H
  have hzi : InjOn z (Icc 0 1) := fun s hs t ht e => ((hα.map ψ).2.2.2.2 j j s hs t ht
    (Subtype.ext ((hz.face_eq s hs).symm.trans ((congrArg (T.face p.1) e).trans
      (hz.face_eq t ht))))).2
  obtain ⟨G, hGc, hGi, hGs, hGb, -⟩ :=
    exists_sideDisc hz.continuousOn hzi hz.mapsTo hz.left_side hz.right_side
  have hseg : segment ℝ (z 0) (z 1) ⊆ stdTriangleSide p.2 :=
    (convex_openSegment _ _).segment_subset hz.left_side hz.right_side
  have hG : MapsTo G (closedBall 0 1) (stdTriangleInterior ∪ stdTriangleSide p.2) := fun w hw => by
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h1 | h1
    · exact .inl (hGb ⟨w, mem_ball_zero_iff.2 h1, rfl⟩)
    rcases hGs.le ⟨w, mem_sphere_zero_iff_norm.2 h1, rfl⟩ with ⟨t, ht, e⟩ | e
    · rw [← e]
      rcases ht.1.eq_or_lt with rfl | h0
      · exact .inr hz.left_side
      rcases ht.2.eq_or_lt with rfl | h2
      · exact .inr hz.right_side
      exact .inl (hz.mapsTo ⟨h0, h2⟩)
    · exact .inr (hseg e)
  have hmk : MapsTo (T.face p.1) (stdTriangleInterior ∪ stdTriangleSide p.2) S.markedᶜ := by
    rintro w (hw | hw)
    · exact T.notMem_marked p.1 w hw
    · obtain ⟨t, ht, e⟩ := (T.face_side p.1 p.2).mapsTo hw
      exact fun hm => (T.edge _).notMem_marked t ht (e ▸ hm)
  -- the motion undone
  let F : S.carrier → S.carrier := fun x => if hx : x ∈ S.marked then x else ψ.symm ⟨x, hx⟩
  have hF : ∀ x : S.punctured, F x = ψ.symm x := fun x => dif_neg x.2
  have hFc : ContinuousOn F S.markedᶜ := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp ψ.symm.continuous).congr fun x => (hF x).symm)
  have hFi : InjOn F S.markedᶜ := fun x hx y hy e => congrArg Subtype.val
    (ψ.symm.injective (Subtype.ext (((hF ⟨x, hx⟩).symm.trans e).trans (hF ⟨y, hy⟩))))
  have hFb : ∀ x ∈ S.boundary, x ∉ S.marked → F x = x := fun x hx hm =>
    (hF ⟨x, hm⟩).trans (congrArg Subtype.val
      (ψ.symm_apply_eq.2 (hψ ⟨x, hm⟩ hx).symm))
  have hFn : ∀ x ∉ S.boundary, x ∉ S.marked → F x ∉ S.boundary := fun x hx hm hb1 => by
    have h1 : ψ.symm ⟨x, hm⟩ = (⟨x, hm⟩ : S.punctured) := by
      rw [hF ⟨x, hm⟩] at hb1
      exact (hψ _ hb1).symm.trans (ψ.apply_symm_apply _)
    rw [hF ⟨x, hm⟩, h1] at hb1
    exact hx hb1
  have hbd : ∀ w ∈ stdTriangleSide p.2, T.face p.1 w ∈ S.boundary := fun w hw =>
    he ((T.face_side p.1 p.2).mapsTo hw)
  let i := arcOf L j
  have hcurve : ∀ t ∈ Icc (0 : ℝ) 1, F (T.face p.1 (z t)) = B.slideCurve L.toCurveDiagram i t :=
    fun t ht => by
      rw [hz.face_eq t ht]
      exact (hF (ψ (B.slidePunctured L.toCurveDiagram i t))).trans
        (congrArg Subtype.val (ψ.symm_apply_apply _))
  have hi : L.toCurveDiagram.isArc i = true := arcOf_isArc L j
  let l : ℝ → EuclideanPlane := fun t => AffineMap.lineMap (z 0) (z 1) t
  have hl : l '' Icc 0 1 = segment ℝ (z 0) (z 1) := (segment_eq_image_lineMap ℝ _ _).symm
  have hlm : MapsTo l (Icc 0 1) (stdTriangleSide p.2) := fun t ht =>
    hseg (hl.subset ⟨t, ht, rfl⟩)
  have hlne : z 0 ≠ z 1 := fun e =>
    zero_ne_one (hzi (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e)
  have hσ : ∀ t ∈ Icc (0 : ℝ) 1, F (T.face p.1 (l t)) = T.face p.1 (l t) := fun t ht =>
    hFb _ (hbd _ (hlm ht)) (hmk (.inr (hlm ht)))
  refine B.false_of_halfDisc hL hi he (g := fun w => F (T.face p.1 (G w)))
    (σ := fun t => F (T.face p.1 (l t))) (a := 0) (b := 1) ?_ ?_ zero_le_one ?_ ?_ ?_ ?_ ?_ ?_
  · exact (hFc.comp ((T.face_continuousOn p.1).mono (union_subset stdTriangleInterior_subset
      (stdTriangleSide_subset _))) hmk).comp hGc hG
  · exact (hFi.comp (T.injOn_face_interior_union_side p.1 p.2) hmk).comp hGi hG
  · exact (hFc.comp ((T.face_continuousOn p.1).mono (stdTriangleSide_subset _))
      (fun w hw => hmk (.inr hw))).comp (AffineMap.lineMap_continuous.continuousOn) hlm
  · intro s hs t ht e
    simp only [hσ s hs, hσ t ht] at e
    exact AffineMap.lineMap_injective ℝ hlne ((T.face_side p.1 p.2).injOn (hlm hs) (hlm ht) e)
  · rintro _ ⟨t, ht, rfl⟩
    show F (T.face p.1 (l t)) ∈ _
    rw [hσ t ht]
    exact (T.face_side p.1 p.2).mapsTo (hlm ht)
  · simp only [l, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, endParam, cond_false,
      cond_true]
    rw [hcurve 0 (left_mem_Icc.2 zero_le_one), hcurve 1 (right_mem_Icc.2 zero_le_one)]
  · rw [← image_image (fun w => F (T.face p.1 w)) G, hGs, image_union, image_image, ← hl,
      image_image, hi]
    exact congrArg (· ∪ _) (image_congr hcurve)
  · rintro _ ⟨w, hw, rfl⟩
    have hw' := hGb ⟨w, hw, rfl⟩
    exact hFn _ (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (T.face_mem_interior p.1 hw')) (T.notMem_marked p.1 _ hw')

/-- A slid irreducible diagram can be moved to a normal shadow, fixing the ends. -/
theorem ShiftBoxes.exists_isNormalShadow_slideMotion {T : IdealTriangulation S}
    {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
    {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {D : CurveDiagram S} (hD : D.IsIrreducible) :
    ∃ Φ, B.IsSlideMotion D Φ ∧ G.IsNormalShadow Tp (Φ 1 '' B.slidImage D) := by
  obtain ⟨K, hK⟩ := exists_shiftField B hD.1.flatLink
  set α := B.shiftTangle hD.1.flatLink _ hK.isShiftHeight.toIsLinkHeight
  have hL : hD.1.flatLink.IsIrreducible := hD
  have hα := B.isEmbeddedDiagram_shiftTangle hL.1 hK.isShiftHeight.toIsLinkHeight
  obtain ⟨Φ, hΦ, h0, hfix, htr, hback⟩ := T.exists_family_backPieces_boundary hα
    (B.not_isTrivialLoop_shiftTangle hL hK.isShiftHeight.toIsLinkHeight)
  have hfix' : ∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ s, Φ s x = x :=
    fun x hx s => (hfix x hx).self_of_nhds s
  refine ⟨Φ, ⟨hΦ, h0, fun i hi b s => ?_⟩, ?_⟩
  · have hb : B.slideCurve D i (endParam b) ∈ S.boundary :=
      B.slideCurve_end D hi b ▸ B.edgePlace_mem_boundary _ _
    rw [hfix' (B.slidePunctured D i (endParam b)) hb s]
    show B.slideCurve D i (endParam b) ∈ _
    rw [B.slideCurve_end D hi b]
    exact B.edgePlace_mem_landing _ _
  · have himg : Prod.fst '' (α.map (Φ 1)).image = Φ 1 '' B.slidImage D := by
      rw [StatedTangle.fst_image_map, B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight]
      rfl
    rw [← himg]
    exact G.isNormalShadow_of_forall_not_isBackPiece htri hG (hα.map (Φ 1))
      (fun i hi => B.not_isTrivialLoop_shiftTangle hL hK.isShiftHeight.toIsLinkHeight i hi.of_map)
      htr
      fun c a b p z hz => B.not_isBackPiece_of_isBoundary T hL hK.isShiftHeight.toIsLinkHeight
        (fun x hx => hfix' x hx 1) (hback c a b p z hz) hz

/-- On one boundary edge every slid end lies in one landing interval, so a motion which carries
each of them only between ends on its edge keeps it in that interval. -/
theorem ShiftBoxes.isSlideMotion_of_between (T : IdealTriangulation S) {D D' : CurveDiagram S}
    {Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2))
    (h0 : ∀ x, Φ 0 x = x)
    (hbetween : ∀ e, (T.edge e).IsBoundary → ∀ x ∈ B.slidImage D,
      (x : S.carrier) ∈ (T.edge e).inner → ∀ s, ∃ u ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
        T.edge e u ∈ Subtype.val '' (B.slidImage D ∪ B.slidImage D') ∧
        T.edge e v ∈ Subtype.val '' (B.slidImage D ∪ B.slidImage D') ∧
        ∃ w ∈ uIcc u v, T.edge e w = Φ s x) :
    B.IsSlideMotion D Φ := by
  refine ⟨hΦ, h0, fun i hi b s => ?_⟩
  set x := B.slidePunctured D i (endParam b)
  have hxl : (x : S.carrier) ∈ B.landing ⟨_, D.isTransverse.end_mem_marked hi b⟩ :=
    mem_of_eq_of_mem (B.slideCurve_end D hi b) (B.edgePlace_mem_landing _ _)
  have hxb : (x : S.carrier) ∈ S.boundary :=
    mem_of_eq_of_mem (B.slideCurve_end D hi b) (B.edgePlace_mem_boundary _ _)
  obtain ⟨e, he⟩ := T.exists_edge_of_isBoundaryPoint
    ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hxb)
  have heb : (T.edge e).IsBoundary := (T.edge e).isInterior_or_isBoundary.resolve_left
    fun h => (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h he) hxb
  obtain ⟨u, hu, v, hv, huX, hvX, w, hw, hwe⟩ := hbetween e heb x
    (mem_iUnion.2 ⟨i, endParam b, by cases b <;> simp [hi, paramDomain, endParam], rfl⟩) he s
  have hend : ∀ G : CurveDiagram S, ∀ y ∈ B.slidImage G, (y : S.carrier) ∈ (T.edge e).inner →
      (y : S.carrier) ∈ B.landing ⟨_, D.isTransverse.end_mem_marked hi b⟩ := by
    intro G y hy hye
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hy
    rcases mem_innerDomain_or_eq_endParam ht with hin | ⟨hj, c, rfl⟩
    · refine absurd (heb hye) ?_
      show B.slideCurve G j t ∉ S.boundary
      rw [B.slideCurve_inner G hin]
      exact B.slide_notMem_boundary (notMem_boundary_inner G hin)
    · have hl : (B.slidePunctured G j (endParam c) : S.carrier) ∈
          B.landing ⟨_, G.isTransverse.end_mem_marked hj c⟩ :=
        mem_of_eq_of_mem (B.slideCurve_end G hj c) (B.edgePlace_mem_landing _ _)
      rwa [B.eq_of_landing_mem_inner T hl hxl hye he] at hl
  have hl : ∀ r ∈ Ioo (0 : ℝ) 1, T.edge e r ∈ Subtype.val '' (B.slidImage D ∪ B.slidImage D') →
      T.edge e r ∈ B.landing ⟨_, D.isTransverse.end_mem_marked hi b⟩ := by
    rintro r hr ⟨y, hy | hy, hye⟩ <;>
      exact hye ▸ hend _ y hy (hye ▸ mem_image_of_mem _ hr)
  have hsub : uIcc u v ⊆ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset hu hv
  rw [← hwe]
  refine B.image_subset_landing min_le_max ((T.edge e).continuousOn.mono
    (hsub.trans Ioo_subset_Icc_self)) ((T.edge e).injOn.mono hsub) (image_mono hsub) ?_ ?_
    ⟨w, hw, rfl⟩
  · rcases min_choice u v with h | h <;> rw [h]
    exacts [hl u hu huX, hl v hv hvX]
  · rcases max_choice u v with h | h <;> rw [h]
    exacts [hl u hu huX, hl v hv hvX]

/-- Two slid simple multicurves with normal shadows and equal numbers of points on the edges differ
by a slide motion. -/
theorem ShiftBoxes.exists_slideMotion_of_isNormalShadow {T : IdealTriangulation S}
    {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
    {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {D D' : CurveDiagram S} (hD : D.IsCrossingless)
    (hD' : D'.IsCrossingless) (hN : G.IsNormalShadow Tp (B.slidImage D))
    (hN' : G.IsNormalShadow Tp (B.slidImage D'))
    (hcount : ShiftBoxes.edgePoints T (B.slidImage D) = ShiftBoxes.edgePoints T (B.slidImage D')) :
    ∃ Φ, B.IsSlideMotion D Φ ∧ Φ 1 '' B.slidImage D = B.slidImage D' := by
  have hsys : ∀ {E : CurveDiagram S}, E.IsCrossingless → G.IsNormalShadow Tp (B.slidImage E) →
      T.IsNormalSystem (B.slidImage E) := fun {E} hE h => by
    obtain ⟨K, hK⟩ := exists_shiftField B hE.flatLink
    obtain ⟨α, β, -, -, hn, himg⟩ := h _ (B.isPlus_shiftTangle hK.isShiftHeight.toIsLinkHeight)
      (B.isEmbeddedDiagram_shiftTangle (L := hE.flatLink) hE hK.isShiftHeight.toIsLinkHeight)
      (B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight)
    exact himg ▸ hn.isNormalSystem htri hG
  obtain ⟨Φ, hΦ, h0, himg, hedge, hI⟩ :=
    (hsys hD hN).exists_motion (hsys hD' hN') fun e => congrFun hcount e
  refine ⟨Φ, B.isSlideMotion_of_between T (D' := D') hΦ h0 fun e _ x hx hxe s => ?_, himg⟩
  obtain ⟨u, hu, hue⟩ := hxe
  obtain ⟨v, hv, hve⟩ := hedge 1 e x ⟨u, hu, hue⟩
  have hsub : uIcc u v ⊆ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset hu hv
  refine ⟨u, hu, v, hv, ⟨x, .inl hx, hue.symm⟩,
    ⟨Φ 1 x, .inr (himg ▸ mem_image_of_mem _ hx), hve.symm⟩, ?_⟩
  exact hI x hx e ⟨u, hu, hue⟩ ((T.edge e).toFun '' uIcc u v)
    (isPreconnected_uIcc.image _ ((T.edge e).continuousOn.mono (hsub.trans Ioo_subset_Icc_self)))
    (image_mono hsub) ⟨u, left_mem_uIcc, hue⟩ ⟨v, right_mem_uIcc, hve⟩ s

open BasedQuantumTorus in
/-- The map is injective and the classes of simple multicurves with simultaneous ends are
independent. -/
theorem MullerAlgebra.injective_of_shiftValue {k : Type*} [CommRing k] {v : kˣ}
    (B : ShiftBoxes S) (T : IdealTriangulation S) (G : SurfaceGluing S)
    (Tp : ∀ j, IdealTriangulation (G.piece j)) {π : ∀ j, Fin (Tp j).numEdges → Fin T.numEdges}
    (htri : ∀ j, (G.piece j).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ)
    (F : StatedTangle S.punctured → T.gluing.ChekhovFockAlgebra v⁻¹)
    (hiso : ∀ α α', α.IsIsotopic α' → F α = F α')
    (hval : ∀ (D : CurveDiagram S) (hD : D.IsCrossingless)
      (h : Fin hD.flatLink.numCurves → ℝ → ℝ) (H : IsShiftHeight B hD.flatLink h),
      ∃ c : k, IsUnit c ∧ unop (μ (mk k v hD.flatLink)) = c • F
        (B.shiftTangle hD.flatLink h H.toIsLinkHeight))
    (hnormalLead : ∀ (α : StatedTangle S.punctured) (β : ∀ j, Tangle (G.piece j).punctured),
      α.IsPlus → G.IsNormal Tp α.toTangle β →
      HasUnitLead (F α) fun e => (T.crossingCount α.toTangle e : ℤ)) :
    Function.Injective μ ∧
      LinearIndepOn k id (mk k v '' {L : Link S | L.IsIrreducible ∧ ∀ i t, L.height i t = 0}) := by
  refine injective_of_slideMotions B T (G.IsNormalShadow Tp) μ
    (span_irreducible S k v fun _ hp => B.mem_boundary hp)
    (fun D hD => B.exists_isNormalShadow_slideMotion htri hG hD)
    (fun D hD hN => ?_) fun D D' hD hD' hN hN' hcount =>
      B.exists_slideMotion_of_isNormalShadow htri hG hD hD' hN hN' hcount
  obtain ⟨K, hK⟩ := exists_shiftField B hD.flatLink
  obtain ⟨c, hc, hv⟩ := hval D hD _ hK.isShiftHeight
  obtain ⟨α', β, hi, hp, hn, himg⟩ := hN _ (B.isPlus_shiftTangle hK.isShiftHeight.toIsLinkHeight)
    (B.isEmbeddedDiagram_shiftTangle (L := hD.flatLink) hD hK.isShiftHeight.toIsLinkHeight)
    (B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight)
  rw [hv, hiso _ _ hi]
  refine HasUnitLead.smul ?_ hc
  convert hnormalLead α' β hp hn using 2 with e
  rw [IdealTriangulation.crossingCount, ShiftBoxes.edgePoints, ← himg, image_image]

end MarkedSurface

end Canon

end
