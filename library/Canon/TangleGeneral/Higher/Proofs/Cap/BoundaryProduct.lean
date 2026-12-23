import Canon.TangleGeneral.Higher.Proofs.Cap.BoundaryLevel
import Canon.TangleGeneral.Slices.Proofs.LabelPaths

/-!
# The straight products of the faces of caps

The middle level of a face of a cap is labelled on the band over the extended simplex of
parameters by the directions of its points, with constant paths.  Labels of slices receive it as
the slice waiting for half of the time, and it commutes with the structure maps.

## Main definitions

* `TangleGeneral.Higher.capProduct`: the middle level of a face, labelled on the band.

## Main results

* `TangleGeneral.Higher.capProduct_receive`: it is received as the waiting slice.
* `TangleGeneral.Higher.capProduct_spatial`, `capProduct_reindex`: it commutes with the structure
  maps.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Slices (IsRegular spanMiddle sliceSimplex sliceBord slicePoint inclTime
  labelPlane delayLabel absorbPath absorbPath_withPath slicedPlane_absorbPath atTime
  atTime_spanMiddle_mem_boxFamily)
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart pathMap)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {L : SimplexCategoryᵒᵖ} (x : (smoothFrameSet k n : SSet.{0}).obj L)

/-- The band over the extended simplex of a family. -/
abbrev capBandMap : C(ExtSimplex L.unop.len × CapSphere n, CapFrames k n × CapSphere n) :=
  (framesOf x).prodMap (ContinuousMap.id _)

/-- The planes along it. -/
abbrev capPlanesAlong : C(ExtSimplex L.unop.len × CapSphere n,
    RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))) :=
  capBandPlanes.comp (capBandMap x)

/-- A point of the band with the constant path at its plane. -/
def capPointLabel : C(ExtSimplex L.unop.len × CapSphere n, PathSpace (capPlanesAlong x)) where
  toFun z := ⟨(z, ContinuousMap.const I (capPlanesAlong x z)), rfl⟩
  continuous_toFun := (continuous_id.prodMk
    (ContinuousMap.continuous_const'.comp (capPlanesAlong x).continuous)).subtype_mk _

variable {kk kk' : Fin (k + (n + 1)) → ℕ}
  {g : ∀ i : Fin (k + (n + 1)), Fin (kk i + 1) →o Fin (capLengths k n i + 1)}
  (hσ : IsRegular (capFace x g).toPBordSimplex) (hg : ∃ i, g i 0 = g i (Fin.last _))

/-- **The middle level of a face, labelled on the band.** -/
def capProduct : LabelledSimplex (pathStart (capPlanesAlong x)) (fun i ↦ kk i.castSucc)
    L.unop.len where
  toPBordSimplex := sliceBord (capFace x g).toPBordSimplex hσ
  isSubmanifold := (sliceSimplex (capFace x g) hσ).isSubmanifold
  label := (capPointLabel x).comp (capDirection hσ hg)
  toSubmodule_label q := by
    refine Eq.trans ?_ ((sliceSimplex (capFace x g) hσ).toSubmodule_label q)
    rw [sliceLabel_capFace hσ hg q]
    rfl

/-- **It is received as the slice waiting for half of the time.** -/
theorem capProduct_receive :
    LabelledSimplex.move (a' := labelPlane 0 k n)
        (((absorbPath (inclTime 0 (k + n)) (basePoint 0 k (n + 1))).comp
          (pathMap (π := capPlanesAlong x) (π' := labelPlane 0 k n)
            (capBandLabel.comp (capBandMap x)) fun _ ↦ rfl)).comp ContinuousMap.snd)
        (fun _ _ ↦ slicedPlane_absorbPath _ _ _)
        (ContinuousMap.const _ (0 : I)) (capProduct x hσ hg) =
      LabelledSimplex.move ((delayLabel _ _).comp
          (ContinuousMap.prodMk (ContinuousMap.const _ 0) ContinuousMap.snd))
        (fun _ _ ↦ rfl) (ContinuousMap.const _ (0 : I)) (sliceSimplex (capFace x g) hσ) :=
  LabelledSimplex.ext_label rfl fun q hq _ ↦
    (absorbPath_withPath _ _ _).trans
      (congrArg (fun z ↦ delayLabel _ _ (0, z)) (sliceLabel_capFace hσ hg ⟨q, hq⟩).symm)

/-- Its labels. -/
theorem capProduct_label (q : Labels.points (sliceBord (capFace x g).toPBordSimplex hσ).M) :
    (capProduct x hσ hg).label q = capPointLabel x (capDirection hσ hg q) :=
  rfl

variable {x}

/-- Directions of equal points are equal. -/
theorem levelDirection_congr {τ τ' : Fin (n + 1) → ℝ} (e : τ = τ') (h : τ ≠ 0) (h' : τ' ≠ 0) :
    levelDirection τ h = levelDirection τ' h' := by
  subst e
  rfl

/-- The horizontal coordinates of a point of the middle level. -/
theorem slicePoint_castSucc (q : Labels.points (sliceBord (capFace x g).toPBordSimplex hσ).M) :
    (fun i : Fin (k + n) ↦ (slicePoint hσ q).1.1 (Sum.inr i.castSucc)) =
      fun i ↦ q.1.1 (Sum.inr i) :=
  funext fun i ↦ by simp [slicePoint, inclTime, Slices.lastVec, Fin.castSucc_ne_last]

include hg in
/-- The coordinates along the plane of a point of the middle level do not vanish. -/
theorem planeCoords_level_ne_zero
    (q : Labels.points (sliceBord (capFace x g).toPBordSimplex hσ).M) :
    planeCoords x q.1.2 (fun i ↦ q.1.1 (Sum.inr i)) ≠ 0 :=
  slicePoint_castSucc hσ q ▸
    (planeCoords_ne_zero (slicePoint hσ q).2 (slicePoint_last hσ hg q)).1

/-- The direction of a point of the middle level only depends on its horizontal coordinates. -/
theorem capDirection_snd (q : Labels.points (sliceBord (capFace x g).toPBordSimplex hσ).M) :
    (capDirection hσ hg q).2 = levelDirection (planeCoords x q.1.2 fun i ↦ q.1.1 (Sum.inr i))
      (planeCoords_level_ne_zero hσ hg q) :=
  levelDirection_congr (congrArg (planeCoords x q.1.2) (slicePoint_castSucc hσ q))
    (planeCoords_ne_zero (slicePoint hσ q).2 (slicePoint_last hσ hg q)).1
    (planeCoords_level_ne_zero hσ hg q)

/-- The parameter of the direction of a point is that of the point. -/
theorem capDirection_fst (q : Labels.points (sliceBord (capFace x g).toPBordSimplex hσ).M) :
    (capDirection hσ hg q).1 = q.1.2 :=
  rfl

/-- Cuts of equal families are equal. -/
theorem sliceBord_congr {k' : Fin (k + (n + 1)) → ℕ} {l : ℕ}
    {τ τ' : TangSimplex 0 k (n + 1) k' l} (e : τ = τ') (h : IsRegular τ.toPBordSimplex)
    (h' : IsRegular τ'.toPBordSimplex) :
    sliceBord τ.toPBordSimplex h = sliceBord τ'.toPBordSimplex h' := by
  subst e
  rfl

/-- The points of the band with constant paths commute with maps of parameters. -/
theorem capPointLabel_map {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L')
    (z : ExtSimplex L'.unop.len × CapSphere n) :
    pathMap (π := capPlanesAlong ((smoothFrameSet k n : SSet.{0}).map a x))
      (π' := capPlanesAlong x) ((extSimplexMap a.unop).prodMap (ContinuousMap.id (CapSphere n)))
      (fun _ ↦ rfl) (capPointLabel ((smoothFrameSet k n : SSet.{0}).map a x) z) =
    capPointLabel x (ExtSimplex.map a.unop.toOrderHom z.1, z.2) :=
  rfl

/-- The directions commute with maps of parameters. -/
theorem capDirection_map {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L')
    (hσ' : IsRegular (capFace ((smoothFrameSet k n : SSet.{0}).map a x) g).toPBordSimplex)
    (q : Labels.points
      (sliceBord (capFace ((smoothFrameSet k n : SSet.{0}).map a x) g).toPBordSimplex hσ').M)
    (q' : Labels.points (sliceBord (capFace x g).toPBordSimplex hσ).M)
    (h₁ : q'.1.2 = ExtSimplex.map a.unop.toOrderHom q.1.2) (h₂ : q'.1.1 = q.1.1) :
    capDirection hσ hg q' =
      (ExtSimplex.map a.unop.toOrderHom (capDirection hσ' hg q).1, (capDirection hσ' hg q).2) := by
  refine Prod.ext h₁ ((capDirection_snd hσ hg q').trans ((levelDirection_congr ?_ _ _).trans
    (capDirection_snd hσ' hg q).symm))
  rw [h₁, h₂]
  rfl

/-- **It commutes with maps of parameters.** -/
theorem capProduct_spatial {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L')
    (hσ' : IsRegular (capFace ((smoothFrameSet k n : SSet.{0}).map a x) g).toPBordSimplex) :
    LabelledSimplex.move (a' := pathStart (capPlanesAlong x))
        ((pathMap (π := capPlanesAlong ((smoothFrameSet k n : SSet.{0}).map a x))
          ((extSimplexMap a.unop).prodMap (ContinuousMap.id (CapSphere n))) fun _ ↦ rfl).comp
            ContinuousMap.snd)
        (fun _ _ ↦ rfl) (ContinuousMap.const _ (0 : I))
        (capProduct ((smoothFrameSet k n : SSet.{0}).map a x) hσ' hg) =
      (capProduct x hσ hg).spatial a.unop.toOrderHom := by
  have e : capFace ((smoothFrameSet k n : SSet.{0}).map a x) g =
      (capFace x g).spatial a.unop.toOrderHom := by
    rw [capFace, capMember_map, TangSimplex.spatial_reindex]
  refine LabelledSimplex.ext_label ((sliceBord_congr e hσ' (hσ.spatial _)).trans rfl)
    fun q hq hq' ↦ ?_
  change pathMap (π := capPlanesAlong ((smoothFrameSet k n : SSet.{0}).map a x))
      (π' := capPlanesAlong x) ((extSimplexMap a.unop).prodMap (ContinuousMap.id (CapSphere n)))
      (fun _ ↦ rfl)
      (capPointLabel ((smoothFrameSet k n : SSet.{0}).map a x) (capDirection hσ' hg ⟨q, hq⟩)) =
    capPointLabel x (capDirection hσ hg ⟨(q.1, ExtSimplex.map a.unop.toOrderHom q.2), hq'⟩)
  rw [capPointLabel_map, capDirection_map hσ hg a hσ' ⟨q, hq⟩
    ⟨(q.1, ExtSimplex.map a.unop.toOrderHom q.2), hq'⟩ rfl rfl]

include hg in
/-- **A nonempty face selects only the upper interval of the last time.** -/
theorem last_eq_one_of_mem {p : Total 0 (k + (n + 1)) L.unop.len} (hp : p ∈ (capFace x g).M)
    (j : Fin (kk (Fin.last (k + n)) + 1)) : (g (Fin.last (k + n)) j : ℕ) = 1 := by
  have hv : euclid 0 (k + (n + 1)) (p.1, p.2.1) ∈ fibre (capFace x g).M p.2.2 := hp
  have h : ((standardIntervals (capLengths k n (Fin.last (k + n))) L.unop.len).a
        (g (Fin.last (k + n)) 0) p.2.2 +
      (standardIntervals (capLengths k n (Fin.last (k + n))) L.unop.len).b
        (g (Fin.last (k + n)) (Fin.last _)) p.2.2) / 2 = 2 := spanMiddle_capFace hg hv
  have h₁ := (g (Fin.last (k + n)) j).isLt
  have h₂ := capLengths_eq (k := k) (n := n) (Fin.last (k + n))
  have h₃ := (g (Fin.last (k + n)) (Fin.last _)).isLt
  have h₄ : (g (Fin.last (k + n)) 0 : ℕ) ≤ g (Fin.last (k + n)) j :=
    (g (Fin.last (k + n))).monotone (Fin.zero_le j)
  by_contra hj
  have h₀ : (g (Fin.last (k + n)) 0 : ℕ) = 0 := by omega
  rcases Nat.eq_zero_or_pos (g (Fin.last (k + n)) (Fin.last _) : ℕ) with hl | hl
  · simp [standardIntervals, h₀, hl] at h
    linarith
  · have hl' : (g (Fin.last (k + n)) (Fin.last _) : ℕ) = 1 := by omega
    simp [standardIntervals, h₀, hl'] at h
    linarith

include hg in
/-- The middle of a face and of a part of it are at height two over a nonempty face. -/
theorem spanMiddle_of_mem {p : Total 0 (k + (n + 1)) L.unop.len} (hp : p ∈ (capFace x g).M)
    (g₂ : ∀ i : Fin (k + (n + 1)), Fin (kk' i + 1) →o Fin (kk i + 1)) (s : ExtSimplex L.unop.len) :
    spanMiddle ((capFace x fun i ↦ (g i).comp (g₂ i)).I (lastBox (k + n))) s = 2 := by
  change ((standardIntervals (capLengths k n (Fin.last (k + n))) L.unop.len).a
      (g (Fin.last (k + n)) (g₂ _ 0)) s +
    (standardIntervals (capLengths k n (Fin.last (k + n))) L.unop.len).b
      (g (Fin.last (k + n)) (g₂ _ (Fin.last _))) s) / 2 = 2
  simp [standardIntervals, last_eq_one_of_mem hg hp]
  norm_num

/-- Cuts commute with selecting intervals when the middles agree over the family. -/
theorem sliceBord_reindex {k' : Fin (k + (n + 1)) → ℕ} {l : ℕ}
    {τ : TangSimplex 0 k (n + 1) k' l}
    (f : ∀ i, Fin (kk i + 1) →o Fin (k' i + 1))
    (g₂ : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
    (h : IsRegular (τ.reindex f).toPBordSimplex)
    (h' : IsRegular (τ.reindex fun i ↦ (f i).comp (g₂ i)).toPBordSimplex)
    (hmid : ∀ p ∈ (τ.reindex f).M,
      spanMiddle ((τ.reindex fun i ↦ (f i).comp (g₂ i)).I (lastBox (k + n))) p.2.2 =
        spanMiddle ((τ.reindex f).I (lastBox (k + n))) p.2.2) :
    (sliceBord (τ.reindex f).toPBordSimplex h).reindex (fun i ↦ g₂ i.castSucc) =
      sliceBord (τ.reindex fun i ↦ (f i).comp (g₂ i)).toPBordSimplex h' := by
  refine PBordSimplex.ext rfl (Set.ext fun y ↦ ?_)
  let J := (τ.reindex fun i ↦ (f i).comp (g₂ i)).I
  let c := spanMiddle ((τ.reindex f).I (lastBox (k + n)))
  let c' := spanMiddle (J (lastBox (k + n)))
  constructor
  · rintro ⟨hm, hb⟩
    have hat : atTime c' y = atTime c y := by
      simp only [atTime, show c' y.2.2 = c y.2.2 from hmid _ hm]
    exact ⟨hat ▸ hm.1, (atTime_spanMiddle_mem_boxFamily (d := k + n) J).2 hb⟩
  · rintro ⟨hm, hb⟩
    have hp : atTime c' y ∈ (τ.reindex f).M :=
      ⟨hm, boxFamily_reindex_subset (τ.reindex f).I g₂ hb⟩
    have hat : atTime c y = atTime c' y := by
      simp only [atTime, show c' y.2.2 = c y.2.2 from hmid _ hp]
    exact ⟨show atTime c y ∈ (τ.reindex f).M from hat.symm ▸ hp,
      (atTime_spanMiddle_mem_boxFamily (d := k + n) J).1 hb⟩

/-- **It commutes with selecting intervals.** -/
theorem capProduct_reindex
    (g₂ : ∀ i : Fin (k + (n + 1)), Fin (kk' i + 1) →o Fin (kk i + 1))
    (hσ' : IsRegular (capFace x fun i ↦ (g i).comp (g₂ i)).toPBordSimplex)
    (hg' : ∃ i, (g i).comp (g₂ i) 0 = (g i).comp (g₂ i) (Fin.last _)) :
    (capProduct x hσ hg).reindex (fun i ↦ g₂ i.castSucc) = capProduct x hσ' hg' :=
  LabelledSimplex.ext_label
    (sliceBord_reindex g g₂ hσ hσ' fun p hp ↦ (spanMiddle_of_mem hg hp g₂ _).trans
      (spanMiddle_capFace hg (v := euclid 0 (k + (n + 1)) (p.1, p.2.1)) hp).symm)
    fun q hq hq' ↦ by
      refine (show _ = (capProduct x hσ hg).label ⟨q, hq.1⟩ from rfl).trans ?_
      refine (capProduct_label x hσ hg ⟨q, hq.1⟩).trans
        ((congrArg (capPointLabel x) (Prod.ext (x := capDirection hσ hg ⟨q, hq.1⟩)
          (y := capDirection hσ' hg' ⟨q, hq'⟩) ((capDirection_fst hσ hg ⟨q, hq.1⟩).trans
            (capDirection_fst hσ' hg' ⟨q, hq'⟩).symm) ?_)).trans
          (capProduct_label x hσ' hg' ⟨q, hq'⟩).symm)
      exact (capDirection_snd hσ hg ⟨q, hq.1⟩).trans (capDirection_snd hσ' hg' ⟨q, hq'⟩).symm

end TangleGeneral.Higher
