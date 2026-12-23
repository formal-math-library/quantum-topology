import Canon.TangleGeneral.Higher.Proofs.Meets.JetSaddle
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetSaddleClass
import Canon.TangleGeneral.Higher.Proofs.Morse.MemberCellMap
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.CentreMark
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.EndFrames
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedLabel

/-!
# The families of a slot of jets of a meet

Over paths of frames from the planes of jets the saddle of the jets carries labels: the planes of
the paths pushed onto its tangent planes, less along the paths, and the marks of the jets.  These
are matched in the meet at the centres, so for every slot the selected standard intervals make
them a family of this slot in the middle of the meet, naturally.

## Main definitions

* `TangleGeneral.Higher.JetFamily.label`: the labels.
* `TangleGeneral.Higher.JetFamily.member`: the labelled family over selected standard intervals.
* `TangleGeneral.Higher.JetFamily.slotMember`: **the family of the slot.**

## Main results

* `TangleGeneral.Higher.JetFamily.slotMember_map`: naturality.
-/

open CategoryTheory Opposite Matrix Set Function HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart baseMap)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary slotAt)
open scoped ContDiff unitInterval

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.JetFamily

variable {k n j l m : ℕ} {ι : Type*} [Finite ι] {hj : j ≤ n}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (z : JetFamily hj g l) (hone : ∃ i, g i = 1)

section Marks

/-- The matched data of the jets. -/
def data (s : ExtSimplex l) : matchedData hj g :=
  ⟨z.jet s, (z.isMeetJet s).mem_matchedData⟩

include hone in
/-- **The marks of the jets**, over the coordinates of their saddle. -/
def mark : C(ExtSimplex l, Mark k n) :=
  haveI : Nonempty ι := ⟨hone.choose⟩
  ⟨fun s ↦ jetMark hj g (z.data s) ((z.saddle hone).coordMatrix s),
    continuous_jetMark hj g
      (((z.smooth.continuous : Continuous z.jet)).subtype_mk _)
      (SaddleGraph.continuous_entries (z.saddle hone).contDiff_coordMatrix)⟩

/-- **They are matched in the meet at the centres.** -/
theorem exists_isMeetMark_mark (s : ExtSimplex l) :
    ∃ β, IsMeetMark hj g β ((z.saddle hone).hessianMatrix s)
      ((z.saddle hone).planeMatrix s + (z.saddle hone).tiltMatrix s) (z.mark hone s) := by
  have : Nonempty ι := ⟨hone.choose⟩
  have hP := (z.saddle hone).coordMatrix_mul_tangent s
  rw [z.planeMatrix_add_tiltMatrix_saddle hone] at hP ⊢
  rw [z.hessianMatrix_saddle hone]
  exact ⟨_, isMeetMark_jetMark hj g (z.data s) hP⟩

end Marks

/-- The shear from the plane of a jet onto the tangent plane at a point, less the identity. -/
def shift (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ((z.form s v).smulRight (lastUnit k n)).comp (leftInverse (z.frame s))

omit [Finite ι] in
include hone in
/-- Its square vanishes. -/
theorem shift_shift (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) (w : Fin (k + (n + 1)) → ℝ) :
    z.shift v s (z.shift v s w) = 0 := by
  have h : ∀ u, z.frame s u (Fin.last (k + n)) = 0 := fun u ↦
    (z.isRowPlane_planeOf hone s).rowPlaneProj_last _
  simp [shift, leftInverse_lastUnit_of_last h]

omit [Finite ι] in
include hone in
/-- It takes the plane of the jet to the tangent plane. -/
theorem shift_tangent (v w : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    z.tangent s w + z.shift v s (z.tangent s w) =
      (z.saddle hone).frame s w + (z.saddle hone).restSlope v s w := by
  rw [restSlope_saddle, ← z.frame_add_tilt hone s w]
  simp only [shift, ContinuousLinearMap.comp_apply, map_add, z.leftInverse_tilt hone, map_zero,
    add_zero]
  rw [show leftInverse (z.frame s) ((z.saddle hone).frame s w) = w from
    leftInverse_apply (z.injective_frame hone s) w]
  simp [add_assoc]

/-- The shears fading along the paths. -/
def push (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    C(I, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :=
  ⟨fun t ↦ 1 + (1 - (t : ℝ)) • euclidShift (z.shift v s), by fun_prop⟩

omit [Finite ι] in
include hone in
/-- They are injective. -/
theorem push_injective (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) (t : I)
    (x : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) (hx : z.push v s t x = 0) : x = 0 :=
  injective_shear (euclidShift_mul_self (z.shift_shift hone v s)) _ (hx.trans (map_zero _).symm)

omit [Finite ι] in
/-- They end at the identity. -/
theorem push_one (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) : z.push v s 1 = 1 := by
  simp [push]

variable (x : C(ExtSimplex l, CapFrames k n)) (hx : ∀ s, (x s).1 0 = z.tangent s)

/-- The label at the centre: the mark and the turn. -/
def centreLabel : C(ExtSimplex l, PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n))) :=
  ⟨fun s ↦ ⟨((PUnit.unit, z.mark hone s), (CapFrames.plane (x s)).1),
      (CapFrames.plane (x s)).2.2.trans (TangleGeneral.Labels.eq_basePoint toSubmodule_baseGrass)⟩,
    ((continuous_const.prodMk (z.mark hone).continuous).prodMk
      (continuous_subtype_val.comp (CapFrames.plane.continuous.comp x.continuous))).subtype_mk _⟩

variable {q : Fin (k + (n + 1)) → ℕ} {J : ∀ i, IntSimplex (q i) l}

/-- The coordinates of a point. -/
def pointCoord (p : (z.saddle hone).toGraph.Points J) : Fin (n + 1) → ℝ :=
  (z.saddle hone).coord (fun i ↦ p.1.1 (Sum.inr i)) p.1.2

omit [Finite ι] in
/-- They move continuously. -/
theorem continuous_pointCoord :
    Continuous fun p : (z.saddle hone).toGraph.Points J ↦ z.pointCoord hone p := by
  have hy : Continuous fun p : (z.saddle hone).toGraph.Points J ↦ p.1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  refine ((z.saddle hone).contDiff_coord.continuous.comp
    ((continuous_pi fun i ↦ ((EuclideanSpace.proj (Sum.inr i) :
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ] ℝ).continuous.comp
        (continuous_fst.comp continuous_subtype_val))).prodMk hy)).congr fun p ↦ ?_
  simp [pointCoord, toSimplex_val]

/-- **The labels.** -/
def label : C((z.saddle hone).toGraph.Points J,
    PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n))) where
  toFun p := pushLabel (z.push (z.pointCoord hone p) p.1.2)
    (z.push_injective hone _ _) (z.push_one _ _) (z.centreLabel hone x p.1.2)
  continuous_toFun := by
    have hs : Continuous fun p : (z.saddle hone).toGraph.Points J ↦ p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hy : Continuous fun p : (z.saddle hone).toGraph.Points J ↦ p.1.2.1 :=
      continuous_subtype_val.comp hs
    refine continuous_pushLabel ((z.centreLabel hone x).continuous.comp hs) ?_
      (fun p ↦ z.push_injective hone _ _) fun p ↦ z.push_one _ _
    have hli : Continuous fun p : (z.saddle hone).toGraph.Points J ↦
        leftInverse (z.frame p.1.2) :=
      ((z.saddle hone).contDiff_leftInverse_frame.continuous.comp hy).congr fun p ↦ by
        simp only [Function.comp_apply, toSimplex_val]; rfl
    have hB : Continuous fun p : (z.saddle hone).toGraph.Points J ↦ z.form p.1.2 :=
      (z.contDiff_form.continuous.comp hy).congr fun p ↦ by simp [toSimplex_val]
    have hN : Continuous fun p : (z.saddle hone).toGraph.Points J ↦
        euclidShift (z.shift (z.pointCoord hone p) p.1.2) :=
      continuous_const.clm_comp ((((ContinuousLinearMap.smulRightL ℝ (Fin (n + 1) → ℝ)
        (Fin (k + (n + 1)) → ℝ)).continuous.comp (hB.clm_apply (z.continuous_pointCoord hone))
          ).clm_apply continuous_const).clm_comp hli |>.clm_comp continuous_const)
    exact continuous_const.add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (hN.comp continuous_fst))

include hx in
/-- **They lie over the normal planes of the saddle.** -/
theorem toSubmodule_label (p : (z.saddle hone).toGraph.Points J) :
    (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n))
      (z.label hone x p)).toSubmodule =
      ((euclidVectorL (k + (n + 1))).comp ((z.saddle hone).toGraph.tangentAt p)).rangeᗮ := by
  show (pushPlane (z.push (z.pointCoord hone p) p.1.2 0) (normalPlaneOf ((x p.1.2).2.1 0))
    fun v _ ↦ z.push_injective hone _ _ 0 v).toSubmodule = _
  rw [toSubmodule_pushPlane, toSubmodule_normalPlaneOf, Submodule.orthogonal_orthogonal,
    Graph.tangentAt, show (z.saddle hone).toGraph.tangentMap _ = _ from
      (z.saddle hone).tangentMap_toGraph (fun i ↦ p.1.1 (Sum.inr i)) p.1.2]
  congr 1
  have key : ∀ w, z.push (z.pointCoord hone p) p.1.2 0
      (euclidVectorL _ ((x p.1.2).1 0 w)) = euclidVectorL _
        ((z.saddle hone).frame p.1.2 w +
          (z.saddle hone).restSlope (z.pointCoord hone p) p.1.2 w) := fun w ↦ by
    rw [← z.shift_tangent hone (z.pointCoord hone p) w p.1.2, hx]
    simp [push, euclidShift_euclidVectorL]
  ext y
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (key w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, key w⟩

/-- **Its path** is that of the turn, pushed by the shears. -/
theorem path_label (p : (z.saddle hone).toGraph.Points J) (t : I) :
    (z.label hone x p).1.2 t = pushPlane (z.push (z.pointCoord hone p) p.1.2 t)
      ((CapFrames.plane (x p.1.2)).1 t) fun v _ ↦ z.push_injective hone _ _ t v :=
  rfl

/-- At the centre it is the turn. -/
theorem path_label_centre (p : (z.saddle hone).toGraph.Points J)
    (hp : (fun i ↦ p.1.1 (Sum.inr i)) = 0) :
    (z.label hone x p).1.2 = (CapFrames.plane (x p.1.2)).1 := by
  have e : z.pointCoord hone p = 0 := by
    rw [pointCoord, hp]
    exact SaddleGraph.coord_centre (Γ := z.saddle hone) p.1.2
  refine ContinuousMap.ext fun t ↦ (z.path_label hone x p t).trans ?_
  refine pushPlane_of_fixed _ (fun v _ ↦ z.push_injective hone _ _ t v) fun v _ ↦ ?_
  simp [push, e, shift, euclidShift]

/-- **The labels pull back.** -/
theorem label_spatial (f : Fin (m + 1) → Fin (l + 1)) {J' : ∀ i, IntSimplex (q i) m}
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) (s : ExtSimplex m)
    (hv : v ∈ HigherTangle.fibre ((z.saddle hone).toGraph.carrierIn J) (ExtSimplex.map f s))
    (hv' : v ∈ HigherTangle.fibre (((z.spatial f).saddle hone).toGraph.carrierIn J') s) :
    z.label hone x ⟨(v, ExtSimplex.map f s), hv⟩ =
      (z.spatial f).label hone (x.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩)
        ⟨(v, s), hv'⟩ := by
  have hcoord : z.pointCoord hone (J := J) ⟨(v, ExtSimplex.map f s), hv⟩ =
      (z.spatial f).pointCoord hone (J := J') ⟨(v, s), hv'⟩ := rfl
  have hpush : ∀ u, z.push u (ExtSimplex.map f s) = (z.spatial f).push u s := fun u ↦ rfl
  exact SaddleGraph.pushLabel_congr ((hpush _).trans (by rw [hcoord]))
    (hA := z.push_injective hone _ _) (hA' := (z.spatial f).push_injective hone _ _)
    (h₁ := z.push_one _ _) (h₁' := (z.spatial f).push_one _ _) (Subtype.ext rfl)

end TangleGeneral.Higher.JetFamily

namespace TangleGeneral.Higher.JetFamily

variable {k n j : ℕ} {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {a : Finset ℕ} {hj : j ≤ n}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J)
  {L L' : SimplexCategoryᵒᵖ} (z : JetFamily hj (fun i : a ↦ g i) L.unop.len)
  (hone : ∃ i : a, g i = 1) (x : C(ExtSimplex L.unop.len, CapFrames k n))
  (hx : ∀ s, (x s).1 0 = z.tangent s)

/-- The saddle is thin in the selected intervals of a slot. -/
theorem isThin_saddle_slot :
    (z.saddle hone).IsThin (slotIntervals t.1 L.unop.len) :=
  z.isThin_saddle hone t.1 fun s ↦ zero_mem_boxFamily_of_not_isOnBoundary t.1 t.2 s

/-- **The labelled family over the selected standard intervals.** -/
def member : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj J).obj L :=
  (z.saddle hone).toGraph.labelled ((z.isThin_saddle_slot t hone).isPlacedIn hj)
    (z.label hone x) (z.toSubmodule_label hone x hx)

/-- It is in the class of one new point in the middle of the meet. -/
theorem member_mem :
    (morseChartSub (baseMap 0 k (n + 1)) (middleMeet k n g j a) (filtrationCondition k n j)
      j).Mem (z.member t hone x hx) :=
  SaddleGraph.labelled_mem_morseChartSub_meet (hj := hj) hone (K := J) (L := L) _ _ _ _
    ((z.isThin_saddle_slot t hone).isCentredFamily hj)
    fun p _ ↦ z.exists_isMeetMark_mark hone p.1.2

/-- Its centres are the origin, and new. -/
theorem isPoint_member (s : ExtSimplex L.unop.len) :
    (newMarking (baseMap 0 k (n + 1)) (filtrationCondition k n j)).IsPoint
      (z.member t hone x hx) ((z.saddle hone).centre s) s := by
  have hc := (z.isThin_saddle_slot t hone).isCentredFamily hj
  have hb := SaddleGraph.isBadAt_centre_of_isMeetMark (hj := hj) hone (K := J) (L := L)
    (z.saddle hone) ((z.isThin_saddle_slot t hone).isPlacedIn hj) (z.label hone x)
    (z.toSubmodule_label hone x hx) hc (fun p _ ↦ z.exists_isMeetMark_mark hone p.1.2) s
  exact ⟨(IsCentredFamily.isPoint_iff (z := z.member t hone x hx) hc _ s).2 rfl, hb⟩

variable {h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) (filtrationCondition k n j)}
  {hle : ∀ {U e v}, (filtrationCondition k n j).Good U e v →
    (middleMeet k n g j a).Good U e v}

variable (h₀ hle) in
/-- **The family of the slot.** -/
def slotMember : (morseSlot h₀ hle j t).obj L :=
  (isCentredStep_morseChartSub h₀ hle j).slotFamily (z.member t hone x hx)
    (z.member_mem t hone x hx)
    ⟨_, ExtSimplex.vertex 0, z.isPoint_member t hone x hx _,
      (isStandardSide_reindex_iff.1 (isStandardSide_slotIntervals t.1 _)).2⟩

/-- **The families pull back.** -/
theorem slotMember_map (f : L ⟶ L') {x' : C(ExtSimplex L'.unop.len, CapFrames k n)}
    (ex : ∀ s, x' s = x (ExtSimplex.map f.unop.toOrderHom s))
    (hx' : ∀ s, (x' s).1 0 = (z.spatial f.unop.toOrderHom).tangent s) :
    (morseSlot h₀ hle j t).map f (z.slotMember t hone x hx h₀ hle) =
      (z.spatial f.unop.toOrderHom).slotMember t hone x' hx' h₀ hle := by
  obtain rfl : x' = x.comp ⟨ExtSimplex.map f.unop.toOrderHom, ExtSimplex.continuous_map _⟩ :=
    ContinuousMap.ext ex
  let φ := f.unop.toOrderHom
  have hI' : ((z.spatial φ).saddle hone).toGraph.IsPlacedIn
      fun i ↦ (slotIntervals t.1 L.unop.len i).spatial φ :=
    ((z.spatial φ).isThin_saddle_slot t hone).isPlacedIn hj
  refine Subtype.ext (Subtype.ext ?_)
  refine Graph.labelled_spatial_of_carrier (z.saddle hone).toGraph
    ((z.isThin_saddle_slot t hone).isPlacedIn hj) (z.label hone x)
    (z.toSubmodule_label hone x hx) φ ((z.spatial φ).saddle hone).toGraph hI'
    ((z.spatial φ).label hone _) ((z.spatial φ).toSubmodule_label hone _ hx') (fun w s ↦ ?_)
    fun v s hv hv' ↦ z.label_spatial hone x φ v s hv hv'
  refine ((z.saddle hone).mem_carrier_iff w (ExtSimplex.map φ s)).trans
    (Iff.trans ?_ (((z.spatial φ).saddle hone).mem_carrier_iff w s).symm)
  rw [← z.saddle_spatial hone φ]
  exact Iff.rfl

end TangleGeneral.Higher.JetFamily

end
