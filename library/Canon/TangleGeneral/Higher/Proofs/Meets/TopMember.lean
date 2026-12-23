import Canon.TangleGeneral.Higher.Proofs.Meets.EndMember
import Canon.TangleGeneral.Higher.Proofs.Meets.SlotTurn
import Canon.TangleGeneral.Higher.Proofs.Meets.TopData
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkSlot
import Canon.TangleGeneral.Higher.Proofs.Meets.TopSignedReading
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.PlaneLabel
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.TopSaddle

/-!
# The families of a slot over frames and marks of the top index

Paths of frames with smooth starts and marks of the top index fitting the starts give families of
every slot of the top index in the middle of a meet: the saddles over the starts in the selected
standard intervals, labelled by the marks and the planes of the paths pushed onto the tangent
planes.  They are read by the scaled planes of the paths with the signs of the determinants of the
covectors on their starts, and a labelled graph with these data is this family.

## Main definitions

* `TangleGeneral.Higher.topMember`: the labelled saddle.
* `TangleGeneral.Higher.topSlotMember`: **the family of the slot.**
* `TangleGeneral.Higher.slotSignedReading`: the signed reading of a slot.
* `TangleGeneral.Higher.topToSlot`: **the families of a slot of the data of the top index.**

## Main results

* `TangleGeneral.Higher.labelled_eq_topMember`: **graphs with these data are the member.**
* `TangleGeneral.Higher.topSlotMember_map`: naturality.
* `TangleGeneral.Higher.slotSignedReading_topSlotMember`: **its reading.**
* `TangleGeneral.Higher.topToSlot_slotSignedReading`: **the data are read by their turns with
  signs.**
-/

open CategoryTheory Opposite Matrix Set Function Canon.Bordism HigherBord HigherTangle
  CobordismGeneral
open HigherCat (extSimplexTop)
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart baseMap)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary slotPart)
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Member

variable {k n : ℕ} {g : ℕ → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {a : Finset ℕ}
  {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 2)) (k + (n + 2))) K) {L L' : SimplexCategoryᵒᵖ}
  (x : C(ExtSimplex L.unop.len, CapFrames k (n + 1)))
  (hx : ExtSimplex.IsSmooth fun s ↦ startDir (x s))
  (w : C(ExtSimplex L.unop.len, Mark k (n + 1)))
  (hw : ∀ s, IsTopMark (fun i : a ↦ g i) (w s) ((x s).1 0))

/-- The saddle is thin in the intervals of a slot. -/
theorem isThin_topSaddle_slot :
    (topSaddle x hx).IsThin (JetFamily.slotIntervals t.1 L.unop.len) :=
  isThin_topSaddle x hx t.1 fun s ↦ zero_mem_boxFamily_of_not_isOnBoundary t.1 t.2 s

/-- **The saddle over the starts with its labels**, in the selected standard intervals. -/
def topMember : ((markedTangles (baseMap 0 k (n + 2)) (Mark k (n + 1))).obj K).obj L :=
  (topSaddle x hx).toGraph.labelled
    ((isThin_topSaddle_slot t x hx).isPlacedIn_top (Nat.lt_succ_self (n + 1)))
    ((topSaddle x hx).planeLabel w x)
    ((topSaddle x hx).toSubmodule_planeLabel w x fun _ ↦ rfl)

/-- **A labelled graph with these data is the member**: centred at the origin over the starts with
the height of the model, with the marks and the planes of the paths pushed onto the tangent
planes. -/
theorem labelled_eq_topMember {Γ : SaddleGraph k (n + 1) (n + 2) L.unop.len}
    {I : ∀ i, IntSimplex (K.unop i).len L.unop.len}
    (eI : I = JetFamily.slotIntervals t.1 L.unop.len) (hc : ∀ s, Γ.centre s = 0)
    (hf : ∀ s, Γ.frame s = (x s).1 0)
    (hr : ∀ v s, Γ.rest v s = (∑ r, morseWeight k (n + 1) (n + 2) r *
      Γ.frame s v r.castSucc ^ 2) • lastUnit k (n + 1))
    (hI : Γ.toGraph.IsPlacedIn I)
    (lab : C(Γ.toGraph.Points I, PathSpace (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1)))))
    (hlab : ∀ p, (pathStart (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1))) (lab p)).toSubmodule =
      ((euclidVectorL (k + (n + 2))).comp (Γ.toGraph.tangentAt p)).rangeᗮ)
    (hmark : ∀ p, (lab p).1.1.2 = w p.1.2)
    (hpath : ∀ p τ, ∃ h, (lab p).1.2 τ = pushPlane
      (1 + (1 - (τ : ℝ)) • Γ.planeShift (Γ.pointCoord p) p.1.2)
      ((CapFrames.plane (x p.1.2)).1 τ) h) :
    (Γ.toGraph.labelled hI lab hlab :
      ((markedTangles (baseMap 0 k (n + 2)) (Mark k (n + 1))).obj K).obj L) =
        topMember t x hx w := by
  obtain rfl : Γ = topSaddle x hx := SaddleGraph.eq_of_data (funext hc) (funext hf)
    (funext fun v ↦ funext fun s ↦ (hr v s).trans (by rw [hf]; rfl))
  subst eI
  refine Graph.labelled_congr_of_eq rfl _ _ _ _ _ _ fun q hq hq' ↦ ?_
  refine Subtype.ext (Prod.ext (Prod.ext (Subsingleton.elim _ _) (hmark ⟨q, hq⟩))
    (ContinuousMap.ext fun τ ↦ ?_))
  obtain ⟨_, e⟩ := hpath ⟨q, hq⟩ τ
  exact e

include hw

/-- The marks fit the tangent frames at the centres. -/
theorem isTopMark_topSaddle (s : ExtSimplex L.unop.len) :
    IsTopMark (fun i : a ↦ g i) (w s)
      ((topSaddle x hx).frame s + (topSaddle x hx).restSlope 0 s) := by
  rw [restSlope_zero_topSaddle, add_zero]
  exact hw s

/-- It is in the class of one new point in the middle of the meet. -/
theorem topMember_mem :
    (morseChartSub (baseMap 0 k (n + 2)) (middleMeet k (n + 1) g (n + 2) a)
      (filtrationCondition k (n + 1) (n + 2)) (n + 2)).Mem (topMember t x hx w) :=
  SaddleGraph.labelled_mem_morseChartSub_top (K := K) (L := L) _ _ _ _
    ((isThin_topSaddle_slot t x hx).isCentredFamily_top (Nat.lt_succ_self (n + 1)))
    fun p _ ↦ isTopMark_topSaddle x hx w hw p.1.2

/-- Its centres are the origin, and new. -/
theorem isPoint_topMember (s : ExtSimplex L.unop.len) :
    (newMarking (baseMap 0 k (n + 2)) (filtrationCondition k (n + 1) (n + 2))).IsPoint
      (topMember t x hx w) ((topSaddle x hx).centre s) s := by
  have hc := (isThin_topSaddle_slot t x hx).isCentredFamily_top (Nat.lt_succ_self (n + 1))
  have hb := SaddleGraph.isBadAt_centre_of_isTopMark (K := K) (L := L) (topSaddle x hx)
    ((isThin_topSaddle_slot t x hx).isPlacedIn_top (Nat.lt_succ_self (n + 1)))
    ((topSaddle x hx).planeLabel w x) ((topSaddle x hx).toSubmodule_planeLabel w x fun _ ↦ rfl)
    hc (fun p _ ↦ isTopMark_topSaddle x hx w hw p.1.2) s
  exact ⟨(IsCentredFamily.isPoint_iff (z := topMember t x hx w) hc _ s).2 rfl, hb⟩

variable {h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 2)) (filtrationCondition k (n + 1) (n + 2))}
  {hle : ∀ {U e v}, (filtrationCondition k (n + 1) (n + 2)).Good U e v →
    (middleMeet k (n + 1) g (n + 2) a).Good U e v}

variable (h₀ hle) in
/-- **The family of the slot.** -/
def topSlotMember : (morseSlot h₀ hle (n + 2) t).obj L :=
  (isCentredStep_morseChartSub h₀ hle (n + 2)).slotFamily (topMember t x hx w)
    (topMember_mem t x hx w hw)
    ⟨_, ExtSimplex.vertex 0, isPoint_topMember t x hx w hw _,
      (isStandardSide_reindex_iff.1 (JetFamily.isStandardSide_slotIntervals t.1 _)).2⟩

/-- **The families pull back.** -/
theorem topSlotMember_map (f : L ⟶ L') {x' : C(ExtSimplex L'.unop.len, CapFrames k (n + 1))}
    {w' : C(ExtSimplex L'.unop.len, Mark k (n + 1))}
    (ex : ∀ s, x' s = x (ExtSimplex.map f.unop.toOrderHom s))
    (ew : ∀ s, w' s = w (ExtSimplex.map f.unop.toOrderHom s))
    (hx' : ExtSimplex.IsSmooth fun s ↦ startDir (x' s))
    (hw' : ∀ s, IsTopMark (fun i : a ↦ g i) (w' s) ((x' s).1 0)) :
    (morseSlot h₀ hle (n + 2) t).map f (topSlotMember t x hx w hw h₀ hle) =
      topSlotMember t x' hx' w' hw' h₀ hle := by
  obtain rfl : x' = x.comp ⟨ExtSimplex.map f.unop.toOrderHom, ExtSimplex.continuous_map _⟩ :=
    ContinuousMap.ext ex
  obtain rfl : w' = w.comp ⟨ExtSimplex.map f.unop.toOrderHom, ExtSimplex.continuous_map _⟩ :=
    ContinuousMap.ext ew
  let φ := f.unop.toOrderHom
  refine Subtype.ext (Subtype.ext ?_)
  refine Graph.labelled_spatial_of_carrier (topSaddle x hx).toGraph
    ((isThin_topSaddle_slot t x hx).isPlacedIn_top (Nat.lt_succ_self (n + 1)))
    ((topSaddle x hx).planeLabel w x) ((topSaddle x hx).toSubmodule_planeLabel w x fun _ ↦ rfl)
    φ ((topSaddle x hx).spatial φ).toGraph
    ((isThin_topSaddle_slot t _ hx').isPlacedIn_top (Nat.lt_succ_self (n + 1)))
    (((topSaddle x hx).spatial φ).planeLabel _ _)
    (((topSaddle x hx).spatial φ).toSubmodule_planeLabel _ _ fun _ ↦ rfl) (fun u s ↦ ?_)
    fun v s hv hv' ↦ (topSaddle x hx).planeLabel_spatial w x φ v s hv hv'
  exact ((topSaddle x hx).mem_carrier_iff u (ExtSimplex.map φ s)).trans
    (((topSaddle x hx).spatial φ).mem_carrier_iff u s).symm

omit hw

variable (hone : ∃ i : a, g i = 1)

/-- **The signed reading of a slot of the first cells at the top of a meet.** -/
abbrev slotSignedReading :
    (meetSlot (Fin.last (n + 1)) g a t : SSet.{0}) ⟶
      ContinuousMap.yonedaPresheaf extSimplexTop
        ({γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈
          meetFrames (Fin.last (n + 1)) fun i : a ↦ g i} × Bool) :=
  (slotPart (isCentredStep_morseChartSub_meet (p := Fin.last (n + 1)) (g := g)
      (s := a)).mem_of_simplicial
    (isCentredStep_morseChartSub_meet (p := Fin.last (n + 1)) (g := g) (s := a)).slotMap t).ι ≫
    meetSignedReading (G := middleMeet k (n + 1) g
        (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1) a)
      (g := fun i : a ↦ g i) hone id
      (fun h ↦ ⟨h.1, fun i ↦ slopeCondition_of_slopeMeet h.2 i.2⟩)
      (PointMarking.onePointSub_le _)
      (isCentredStep_morseChartSub_meet (p := Fin.last (n + 1)) (g := g) (s := a)) K

include hw

/-- **The member is read by its scaled planes with the signs of the determinants.** -/
theorem slotSignedReading_topSlotMember (r : ExtSimplex L.unop.len)
    (hmem : (normalTurn ((w r).2.2, CapFrames.plane (x r)),
      covectorDet (w r, CapFrames.plane (x r))) ∈ signedTurns fun i : a ↦ g i) :
    (show C(ExtSimplex L.unop.len, {γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈
        meetFrames (Fin.last (n + 1)) fun i : a ↦ g i} × Bool) from
      (slotSignedReading t hone).app L (topSlotMember t x hx w hw
        (isGoodOffHorizontal_classCondition _ _)
        (good_middleMeet_of_filtrationCondition (g := g) (a := a)))) r =
      turnWithSign ⟨_, hmem⟩ := by
  obtain ⟨hmark, hturn⟩ := slotMark_slotTurn_labelled (isGoodOffHorizontal_classCondition _ _)
    (good_middleMeet_of_filtrationCondition (g := g) (a := a)) (j := n + 2) le_rfl t
    (topSlotMember t x hx w hw _ _) r (topSaddle x hx)
    ((isThin_topSaddle_slot t x hx).isPlacedIn_top (Nat.lt_succ_self (n + 1)))
    ((topSaddle x hx).planeLabel w x) ((topSaddle x hx).toSubmodule_planeLabel w x fun _ ↦ rfl)
    rfl ((isThin_topSaddle_slot t x hx).isCentredFamily_top (Nat.lt_succ_self (n + 1)))
    (f := x r) (w := w r) fun q hq he ↦ by
      subst hq
      exact ⟨rfl, fun τ ↦ (topSaddle x hx).path_planeLabel_centre w x q he
        (restSlope_zero_topSaddle x hx _) τ⟩
  refine congrArg turnWithSign (Subtype.ext ?_)
  exact congrArg₂ (fun (v : Mark k (n + 1)) (γ : CapTurn k (n + 1)) ↦
    (normalTurn (v.2.2, γ), covectorDet (v, γ))) hmark hturn

end Member

section DataSet

variable {k n : ℕ} {g : ℕ → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {a : Finset ℕ}
  {L : SimplexCategoryᵒᵖ} (y : (topDataSet (fun i : a ↦ g i) : SSet.{0}).obj L)

/-- The data of a simplex. -/
abbrev topDataOf : C(ExtSimplex L.unop.len, TopData fun i : a ↦ g i) :=
  y.1

/-- Its paths of frames. -/
abbrev topDataFrames : C(ExtSimplex L.unop.len, CapFrames k (n + 1)) :=
  ⟨fun s ↦ (topDataOf y s).1.1,
    continuous_fst.comp (continuous_subtype_val.comp (topDataOf y).continuous)⟩

/-- Its marks. -/
abbrev topDataMark : C(ExtSimplex L.unop.len, Mark k (n + 1)) :=
  ⟨fun s ↦ (topDataOf y s).1.2,
    continuous_snd.comp (continuous_subtype_val.comp (topDataOf y).continuous)⟩

variable {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 2)) (k + (n + 2))) K)
  (hone : ∃ i : a, g i = 1)

variable (g a) in
/-- **The families of a slot of the data of the top index.** -/
def topToSlot : (topDataSet (fun i : a ↦ g i) : SSet.{0}) ⟶ meetSlot (Fin.last (n + 1)) g a t where
  app L := TypeCat.ofHom fun y ↦ topSlotMember t (topDataFrames y) y.2 (topDataMark y)
    (fun s ↦ (topDataOf y s).2) (isGoodOffHorizontal_classCondition _ _)
    (good_middleMeet_of_filtrationCondition (g := g) (a := a))
  naturality L L' f := by
    ext y
    exact (topSlotMember_map (h₀ := isGoodOffHorizontal_classCondition _ _)
      (hle := good_middleMeet_of_filtrationCondition (g := g) (a := a))
      t (topDataFrames y) y.2 (topDataMark y) (fun s ↦ (topDataOf y s).2) f
      (x' := topDataFrames ((topDataSet (fun i : a ↦ g i) : SSet.{0}).map f y))
      (w' := topDataMark ((topDataSet (fun i : a ↦ g i) : SSet.{0}).map f y))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      ((topDataSet (fun i : a ↦ g i) : SSet.{0}).map f y).2
      fun s ↦ (topDataOf ((topDataSet (fun i : a ↦ g i) : SSet.{0}).map f y) s).2).symm

/-- **The data are read by their turns with signs.** -/
theorem topToSlot_slotSignedReading :
    topToSlot g a t ≫ slotSignedReading t hone =
      (topDataSet (fun i : a ↦ g i)).ι ≫
        HigherCat.extSing.map (topRead (fun i : a ↦ g i) hone) := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ContinuousMap.ext fun r ↦ ?_
  have h := slotSignedReading_topSlotMember t (topDataFrames y) y.2 (topDataMark y)
    (fun s ↦ (topDataOf y s).2) hone r (mem_signedTurns_of_isTopMark hone (topDataOf y r))
  exact h.trans rfl

end DataSet

end TangleGeneral.Higher

end
