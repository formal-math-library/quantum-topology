import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftEdge
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftPath
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The stated tangle of a slid link

The slid curves of a link, lifted by heights which keep the crossings and tell apart the ends at
each marked point, framed vertically, with all signs `+`. Two choices of heights with the same
order of the ends at each marked point give isotopic tangles; so do any two that put the ends in
positive order.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein Skein.Shift

variable {S : MarkedSurface}

/-- The velocity of a curve in the punctured surface is that of the curve in the surface. -/
lemma mfderivWithin_punctured {x : ℝ → S.punctured} {a : Bool} {t : ℝ} (ht : t ∈ paramDomain a)
    (hx : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) x (paramDomain a) t) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) x (paramDomain a) t (1 : ℝ) =
      curveVelocityWithin S a (fun u => (x u : S.carrier)) t := by
  have h : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => (x u : S.carrier)) (paramDomain a) t
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) x (paramDomain a) t) := by
    refine ⟨continuous_subtype_val.continuousAt.comp_continuousWithinAt hx.continuousWithinAt, ?_⟩
    refine hx.hasMFDerivWithinAt.2.congr (fun u _ => ?_) ?_ <;>
      simp [writtenInExtChartAt, Function.comp_def, TopologicalSpace.Opens.chartAt_eq]
  rw [curveVelocityWithin, h.mfderivWithin (uniqueDiffOn_paramDomain a t ht).uniqueMDiffWithinAt]
  rfl

/-- The height in the unit interval of a raw height. -/
def squash (y : ℝ) : ℝ := 1 / 2 + Real.arctan y / 4

lemma squash_mem (y : ℝ) : squash y ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.arctan_mem_Ioo y
  have hp := Real.pi_le_four
  constructor <;> simp only [squash] <;> linarith [h.1, h.2]

lemma squash_strictMono : StrictMono squash := fun _ _ h => by
  simp only [squash]
  linarith [Real.arctan_strictMono h]

lemma contDiff_squash : ContDiff ℝ ∞ squash :=
  contDiff_const.add (Real.contDiff_arctan.div_const 4)

namespace ShiftBoxes

variable (B : ShiftBoxes S) (D : CurveDiagram S)

lemma isArcFamily (B : ShiftBoxes S) {D : CurveDiagram S} {i : Fin D.numCurves}
    (hi : D.isArc i = true) : IsArcFamily S fun q => D.curve i q.2 where
  contMDiffOn := by
    have h := D.isTransverse.contMDiffOn i
    rw [hi] at h
    exact h.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  end_marked _ b := D.isTransverse.end_mem_marked hi b
  notMem_boundary _ t ht := by
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (D.isTransverse.isInteriorPoint (i := i) ?_)
    rw [hi]
    exact ht
  transverse _ b :=
    (D.isTransverse.2.2.2.1 i hi b).2 (B.mem_boundary (D.isTransverse.end_mem_marked hi b))

lemma notMem_boundary_inner {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ innerDomain (D.isArc i)) :
    D.curve i t ∉ S.boundary :=
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (D.isTransverse.isInteriorPoint ht)

/-- A curve of a diagram, slid. -/
def slideCurve (i : Fin D.numCurves) : ℝ → S.carrier :=
  if D.isArc i then B.slidePath (D.curve i) else fun t => B.slide (D.curve i t)

lemma slideCurve_inner {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ innerDomain (D.isArc i)) :
    B.slideCurve D i t = B.slide (D.curve i t) := by
  rcases hi : D.isArc i with _ | _
  · simp [slideCurve, hi]
  · rw [hi] at ht
    simp [slideCurve, hi, B.slidePath_inner _ ht]

lemma slideCurve_end {i : Fin D.numCurves} (hi : D.isArc i = true) (b : Bool) :
    B.slideCurve D i (endParam b) = B.edgePlace ⟨_, D.isTransverse.end_mem_marked hi b⟩
      (endVelocity S (D.curve i) b) := by
  rw [slideCurve, if_pos hi, slidePath_endParam, B.endShift_eq]
  rfl

lemma slideCurve_interior {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ innerDomain (D.isArc i)) :
    (𝓡∂ 2).IsInteriorPoint (B.slideCurve D i t) := by
  rw [B.slideCurve_inner D ht, (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
  exact B.slide_notMem_boundary (notMem_boundary_inner D ht)

lemma slideCurve_notMem_marked (i : Fin D.numCurves) (t : ℝ) :
    B.slideCurve D i t ∉ S.marked := by
  rcases hi : D.isArc i with _ | _
  · rw [B.slideCurve_inner D (by simp [hi, innerDomain])]
    exact B.slide_notMem_marked (notMem_boundary_inner D (by simp [hi, innerDomain]))
  · have he : ∀ b, B.endShift (D.curve i) b ∉ S.marked := fun b =>
      B.slidePath_endParam (D.curve i) b ▸ (B.endShift_mem (B.isArcFamily hi) 0 b).2
    rw [slideCurve, if_pos hi, slidePath]
    split_ifs with h0 h1
    · exact he false
    · exact he true
    · exact B.slide_notMem_marked (notMem_boundary_inner D
        (by rw [hi]; exact ⟨not_le.1 h0, not_le.1 h1⟩))

lemma contMDiffOn_slideCurve (i : Fin D.numCurves) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (B.slideCurve D i) (paramDomain (D.isArc i)) := by
  rcases hi : D.isArc i with _ | _
  · intro t _
    rw [slideCurve, hi]
    refine ((B.contMDiffAt_slide (notMem_boundary_inner D (i := i)
      (by simp [hi, innerDomain]))).comp t ?_).contMDiffWithinAt
    refine (D.isTransverse.contMDiffOn i).contMDiffAt ?_
    simp [hi, paramDomain]
  · rw [slideCurve, if_pos hi]
    exact (B.contMDiffOn_slidePath (B.isArcFamily hi)).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contMDiff.contMDiffOn
      fun t ht => ⟨mem_univ _, ht⟩

lemma velocity_slideCurve_ne_zero {i : Fin D.numCurves} {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i)) :
    curveVelocityWithin S (D.isArc i) (B.slideCurve D i) t ≠ 0 := by
  rcases mem_innerDomain_or_eq_endParam ht with h | ⟨hi, b, rfl⟩
  · have he : B.slideCurve D i =ᶠ[𝓝[paramDomain (D.isArc i)] t]
        fun u => B.slide (D.curve i u) :=
      eventually_of_mem (mem_nhdsWithin_of_mem_nhds ((isOpen_innerDomain _).mem_nhds h))
        fun u hu => B.slideCurve_inner D hu
    rw [B.curveVelocityWithin_slide ht
      ((D.isTransverse.contMDiffOn i t ht).mdifferentiableWithinAt (by simp))
      (notMem_boundary_inner D h) he]
    exact fun h0 => D.isTransverse.2.2.1 i t ht
      (B.injective_differential_slide (notMem_boundary_inner D h) (h0.trans (map_zero _).symm))
  · rw [hi, slideCurve, if_pos hi]
    intro h0
    exact B.slidePath_transverse (B.isArcFamily hi) 0 b (by rw [h0]; rfl)

/-- Slid curves meet where the curves meet inside, and nowhere else. -/
lemma slideCurve_meet {i j : Fin D.numCurves} {s t : ℝ} (hs : s ∈ paramDomain (D.isArc i))
    (ht : t ∈ paramDomain (D.isArc j)) (he : B.slideCurve D i s = B.slideCurve D j t) :
    (i = j ∧ t = s) ∨ (s ∈ innerDomain (D.isArc i) ∧
      t ∈ innerDomain (D.isArc j) ∧ D.curve i s = D.curve j t) := by
  have hside : ∀ {k} (hk : D.isArc k = true) (b : Bool) {l : Fin D.numCurves} {u : ℝ},
      u ∈ innerDomain (D.isArc l) → B.slideCurve D k (endParam b) ≠ B.slideCurve D l u := by
    intro k hk b l u hu e
    refine B.slide_notMem_boundary (notMem_boundary_inner D hu) ?_
    rw [← B.slideCurve_inner D hu, ← e, B.slideCurve_end D hk]
    exact B.edgePlace_mem_boundary _ _
  rcases mem_innerDomain_or_eq_endParam hs with hs' | ⟨hi, a, rfl⟩
  · rcases mem_innerDomain_or_eq_endParam ht with ht' | ⟨hj, b, rfl⟩
    · rw [B.slideCurve_inner D hs', B.slideCurve_inner D ht'] at he
      exact .inr ⟨hs', ht',
        B.injOn_slide (notMem_boundary_inner D hs') (notMem_boundary_inner D ht') he⟩
    · exact absurd he.symm (hside hj b hs')
  · rcases mem_innerDomain_or_eq_endParam ht with ht' | ⟨hj, b, rfl⟩
    · exact absurd he (hside hi a ht')
    · left
      rw [B.slideCurve_end D hi, B.slideCurve_end D hj] at he
      obtain ⟨hpq, r, hr, hrv⟩ := B.edgePlace_inj
        (B.differential_endVelocity_pos (B.isArcFamily hi) 0 a rfl)
        (B.differential_endVelocity_pos (B.isArcFamily hj) 0 b rfl) he
      by_cases h : i = j ∧ a = b
      · exact ⟨h.1, by rw [h.2]⟩
      · exact absurd hrv (D.isTransverse.2.2.2.2.2.2.2 i j hi hj a b (congrArg Subtype.val hpq)
          h r hr)

/-- A slid curve in the punctured surface. -/
def slidePunctured (i : Fin D.numCurves) (t : ℝ) : S.punctured :=
  ⟨B.slideCurve D i t, B.slideCurve_notMem_marked D i t⟩

lemma contMDiffOn_slidePunctured (i : Fin D.numCurves) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (B.slidePunctured D i) (paramDomain (D.isArc i)) :=
  fun t ht => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
    (B.contMDiffOn_slideCurve D i t ht)

/-- The place of an end on the line of the edge, in the box of its marked point. -/
def endCoord (p : S.marked) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  shiftAngle (differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 1 /
    differential (𝓡∂ 2) (𝓡 2) (B.box p).coord p u 0)

/-- Different ends at one marked point have different places on the line of the edge. -/
lemma endCoord_ne {i j : Fin D.numCurves} (hi : D.isArc i = true) (hj : D.isArc j = true)
    {a b : Bool} (hpq : D.curve i (endParam a) = D.curve j (endParam b))
    (hne : ¬(i = j ∧ a = b)) :
    B.endCoord ⟨_, D.isTransverse.end_mem_marked hi a⟩ (endVelocity S (D.curve i) a) ≠
      B.endCoord ⟨_, D.isTransverse.end_mem_marked hj b⟩ (endVelocity S (D.curve j) b) := by
  intro h
  set p : S.marked := ⟨_, D.isTransverse.end_mem_marked hi a⟩
  obtain ⟨-, r, hr, hrv⟩ := B.edgePlace_inj (p := p) (q := p)
    (B.differential_endVelocity_pos (B.isArcFamily hi) 0 a rfl)
    (B.differential_endVelocity_pos (B.isArcFamily hj) 0 b hpq.symm)
    (by
      rw [show (⟨_, D.isTransverse.end_mem_marked hj b⟩ : S.marked) = p from
        Subtype.ext hpq.symm] at h
      show (B.box p).point !₂[0, B.endCoord p _] = (B.box p).point !₂[0, B.endCoord p _]
      rw [h])
  exact D.isTransverse.2.2.2.2.2.2.2 i j hi hj a b hpq hne r hr hrv

end ShiftBoxes

/-- Raw heights for a slid link: they compare like those of the link at its crossings and differ
at different ends at one marked point. -/
structure IsLinkHeight (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) : Prop where
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (h i) (paramDomain (L.isArc i))
  periodic : ∀ i, L.isArc i = false → Function.Periodic (h i) 1
  crossing : ∀ i j, ∀ s ∈ innerDomain (L.isArc i), ∀ t ∈ innerDomain (L.isArc j),
    L.curve i s = L.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
    0 < (h i s - h j t) * (L.height i s - L.height j t)
  end_ne : ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
    L.curve i (endParam a) = L.curve j (endParam b) → ¬(i = j ∧ a = b) →
    h i (endParam a) ≠ h j (endParam b)

/-- Raw heights for a slid link in positive order: at each marked point they decrease along the
line of the edge, so increase along the induced orientation. -/
structure IsShiftHeight (B : ShiftBoxes S) (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) : Prop
    extends IsLinkHeight L h where
  end_order : ∀ i (hi : L.isArc i = true) a j (hj : L.isArc j = true) b,
    L.curve i (endParam a) = L.curve j (endParam b) →
    B.endCoord ⟨_, L.isTransverse.end_mem_marked hi a⟩ (endVelocity S (L.curve i) a) <
      B.endCoord ⟨_, L.isTransverse.end_mem_marked hj b⟩ (endVelocity S (L.curve j) b) →
    h j (endParam b) < h i (endParam a)

/-- At one place of a curve inside there is one height. -/
lemma IsLinkHeight.apply_eq {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} (H : IsLinkHeight L h)
    {i : Fin L.numCurves} {s t : ℝ} (hs : s ∈ innerDomain (L.isArc i))
    (ht : t ∈ paramDomain (L.isArc i)) {k : ℤ} (e : t = s + k) : h i t = h i s := by
  subst e
  rcases hi : L.isArc i with _ | _
  · simpa using (H.periodic i hi).int_mul k s
  · rw [hi] at hs ht
    have h1 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
    have h2 : (-1 : ℝ) < k := by linarith [hs.2, ht.1]
    obtain rfl : k = 0 := by
      have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      omega
    simp

/-- The order along the edges tells apart the ends at each marked point. -/
lemma ShiftBoxes.end_ne_of_order (B : ShiftBoxes S) {L : Link S} {h : Fin L.numCurves → ℝ → ℝ}
    (ho : ∀ i (hi : L.isArc i = true) a j (hj : L.isArc j = true) b,
      L.curve i (endParam a) = L.curve j (endParam b) →
      B.endCoord ⟨_, L.isTransverse.end_mem_marked hi a⟩ (endVelocity S (L.curve i) a) <
        B.endCoord ⟨_, L.isTransverse.end_mem_marked hj b⟩ (endVelocity S (L.curve j) b) →
      h j (endParam b) < h i (endParam a))
    (i : Fin L.numCurves) (hi : L.isArc i = true) (a : Bool) (j : Fin L.numCurves)
    (hj : L.isArc j = true) (b : Bool) (e : L.curve i (endParam a) = L.curve j (endParam b))
    (hne : ¬(i = j ∧ a = b)) : h i (endParam a) ≠ h j (endParam b) := by
  rcases (B.endCoord_ne L.toCurveDiagram hi hj e hne).lt_or_gt with h1 | h1
  · exact (ho i hi a j hj b e h1).ne'
  · exact (ho j hj b i hi a e.symm h1).ne

/-- Heights in positive order give the ends at one marked point one order. -/
lemma IsShiftHeight.end_lt_iff {B : ShiftBoxes S} {L : Link S} {h h' : Fin L.numCurves → ℝ → ℝ}
    (H : IsShiftHeight B L h) (H' : IsShiftHeight B L h') (i : Fin L.numCurves)
    (hi : L.isArc i = true) (a : Bool) (j : Fin L.numCurves) (hj : L.isArc j = true) (b : Bool)
    (e : L.curve i (endParam a) = L.curve j (endParam b)) :
    h i (endParam a) < h j (endParam b) ↔ h' i (endParam a) < h' j (endParam b) := by
  by_cases hne : i = j ∧ a = b
  · obtain ⟨rfl, rfl⟩ := hne
    simp
  rcases (B.endCoord_ne L.toCurveDiagram hi hj e hne).lt_or_gt with h1 | h1
  · exact iff_of_false (H.end_order i hi a j hj b e h1).not_gt
      (H'.end_order i hi a j hj b e h1).not_gt
  · exact iff_of_true (H.end_order j hj b i hi a e.symm h1) (H'.end_order j hj b i hi a e.symm h1)

namespace ShiftBoxes

variable (B : ShiftBoxes S) {L : Link S} {h : Fin L.numCurves → ℝ → ℝ}

/-- The loops of a link. -/
abbrev LoopIndex (L : Link S) : Type := {i : Fin L.numCurves // L.isArc i = false}

/-- The arcs of a link. -/
abbrev ArcIndex (L : Link S) : Type := {i : Fin L.numCurves // L.isArc i = true}

/-- A slid curve at its height, framed vertically. -/
def shiftBand (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (i : Fin L.numCurves) (t : ℝ) :
    FramedPoint S.punctured :=
  vertPoint (B.slidePunctured L.toCurveDiagram i t) (squash (h i t)) (1 / 4)

lemma _root_.Canon.MarkedSurface.IsLinkHeight.contDiff_loopHeight (H : IsLinkHeight L h)
    {i : Fin L.numCurves}
    (hi : L.isArc i = false) : ContDiff ℝ ∞ fun t => squash (h i t) := by
  have h' := H.contDiffOn i
  rw [hi] at h'
  exact contDiff_squash.comp (contDiffOn_univ.1 h')

lemma _root_.Canon.MarkedSurface.IsLinkHeight.contDiffOn_arcHeight (H : IsLinkHeight L h)
    {i : Fin L.numCurves}
    (hi : L.isArc i = true) : ContDiffOn ℝ ∞ (fun t => squash (h i t)) (Icc 0 1) := by
  have h' := H.contDiffOn i
  rw [hi] at h'
  exact contDiff_squash.comp_contDiffOn h'

lemma shiftBand_proj_inj (H : IsLinkHeight L h) {i j : Fin L.numCurves} {s t : ℝ}
    (hs : s ∈ paramDomain (L.isArc i)) (ht : t ∈ paramDomain (L.isArc j))
    (e : (B.shiftBand L h i s).proj = (B.shiftBand L h j t).proj) :
    i = j ∧ ∃ k : ℤ, t = s + k := by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  by_contra hne
  rcases B.slideCurve_meet _ hs ht (congrArg Subtype.val e1) with h' | ⟨hs', ht', hc⟩
  · exact hne ⟨h'.1, 0, by simp [h'.2]⟩
  · have := H.crossing i j s hs' t ht' hc hne
    rw [squash_strictMono.injective e2, sub_self, zero_mul] at this
    exact lt_irrefl _ this

lemma arcTime_eq (b : Bool) : endTime b = endParam b := by cases b <;> rfl

lemma isBoundaryPoint_slide_end (L : Link S) {i : Fin L.numCurves} (hi : L.isArc i = true)
    (b : Bool) :
    (𝓡∂ 2).IsBoundaryPoint (B.slidePunctured L.toCurveDiagram i (endTime b)) := by
  refine ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val).2 ?_
  show B.slideCurve L.toCurveDiagram i (endTime b) ∈ S.boundary
  rw [arcTime_eq, B.slideCurve_end _ hi]
  exact B.edgePlace_mem_boundary _ _

/-- Slid ends on one boundary edge come from one marked point. -/
lemma end_eq_of_sameBoundaryEdge (L : Link S) {i j : Fin L.numCurves} (hi : L.isArc i = true)
    (hj : L.isArc j = true) {a b : Bool}
    (h : SameBoundaryEdge (B.slidePunctured L.toCurveDiagram i (endParam a))
      (B.slidePunctured L.toCurveDiagram j (endParam b))) :
    L.curve i (endParam a) = L.curve j (endParam b) :=
  congrArg Subtype.val (B.eq_of_sameBoundaryEdge (B.slideCurve_end L.toCurveDiagram hi a)
    (B.slideCurve_end L.toCurveDiagram hj b) h)

/-- The index of a curve from the number of a loop. -/
abbrev loopOf (L : Link S) (i : Fin (Fintype.card (LoopIndex L))) : Fin L.numCurves :=
  ((Fintype.equivFin (LoopIndex L)).symm i).1

/-- The index of a curve from the number of an arc. -/
abbrev arcOf (L : Link S) (i : Fin (Fintype.card (ArcIndex L))) : Fin L.numCurves :=
  ((Fintype.equivFin (ArcIndex L)).symm i).1

lemma loopOf_isArc (L : Link S) (i : Fin (Fintype.card (LoopIndex L))) :
    L.isArc (loopOf L i) = false := ((Fintype.equivFin (LoopIndex L)).symm i).2

lemma arcOf_isArc (L : Link S) (i : Fin (Fintype.card (ArcIndex L))) :
    L.isArc (arcOf L i) = true := ((Fintype.equivFin (ArcIndex L)).symm i).2

lemma isTangleBand_shift (H : IsLinkHeight L h) :
    IsTangleBand (fun i => B.shiftBand L h (loopOf L i))
      (fun i => B.shiftBand L h (arcOf L i)) := by
  have hl : ∀ i, ∀ t : ℝ, t ∈ paramDomain (L.isArc (loopOf L i)) := fun i t => by
    rw [loopOf_isArc]; exact mem_univ t
  have ha : ∀ i, paramDomain (L.isArc (arcOf L i)) = Icc (0 : ℝ) 1 := fun i => by
    rw [arcOf_isArc]; rfl
  have hxl : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (B.slidePunctured L.toCurveDiagram (loopOf L i)) :=
    fun i => contMDiffOn_univ.1 ((B.contMDiffOn_slidePunctured L.toCurveDiagram _).mono
      fun t _ => hl i t)
  have hxa : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞
      (B.slidePunctured L.toCurveDiagram (arcOf L i)) (Icc 0 1) :=
    fun i => ha i ▸ B.contMDiffOn_slidePunctured L.toCurveDiagram _
  have hhl : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t => squash (h (loopOf L i) t) := fun i =>
    (H.contDiff_loopHeight (loopOf_isArc L i)).contMDiff
  have hha : ∀ i, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => squash (h (arcOf L i) t)) (Icc 0 1) :=
    fun i => (H.contDiffOn_arcHeight (arcOf_isArc L i)).contMDiffOn
  have hva : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      shadowVelocity (B.slidePunctured L.toCurveDiagram (arcOf L i)) t =
        curveVelocityWithin S true (B.slideCurve L.toCurveDiagram (arcOf L i)) t := fun i t ht =>
    mfderivWithin_punctured (a := true) ht ((hxa i t ht).mdifferentiableWithinAt (by simp))
  refine ⟨⟨fun i => ?_, fun i t => ?_, fun i j s t e => ?_, fun i t => ?_⟩, fun i => ?_,
    fun i j s hs t ht e => ?_, fun i j s t ht e => ?_, fun i t => squash_mem _,
    fun i t _ => squash_mem _, fun i t => ?_, fun i t ht => ?_, fun i b => ?_, fun i b => ?_,
    fun i t ht => ?_, fun i b => ⟨1 / 4, by norm_num, rfl⟩, fun p q hpq hedge e => ?_⟩
  · exact contMDiff_vertPoint (hxl i) (hhl i) contMDiff_const
  · simp only [shiftBand, H.periodic _ (loopOf_isArc L i) t]
    congr 1
    refine Subtype.ext ?_
    show B.slideCurve L.toCurveDiagram _ (t + 1) = B.slideCurve L.toCurveDiagram _ t
    simp [slideCurve, loopOf_isArc, L.isTransverse.periodic (loopOf_isArc L i) t]
  · obtain ⟨he, hk⟩ := B.shiftBand_proj_inj H (hl i s) (hl j t) e
    exact ⟨(Fintype.equivFin _).symm.injective (Subtype.ext he), hk⟩
  · refine linearIndependent_vertical ?_ (by norm_num)
    erw [curveVelocity_prodMk_fst ((hxl i).mdifferentiableAt (by simp))
      ((hhl i).mdifferentiableAt (by simp))]
    have h1 := mfderivWithin_punctured (a := false) (mem_univ t)
      ((hxl i t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    simp only [paramDomain, Bool.cond_false, mfderivWithin_univ] at h1
    have h2 := B.velocity_slideCurve_ne_zero L.toCurveDiagram (hl i t)
    rw [loopOf_isArc] at h2
    exact fun h0 => h2 (h1.symm.trans h0)
  · exact contMDiffOn_vertPoint (hxa i) (hha i) contMDiffOn_const
  · obtain ⟨he, k, rfl⟩ := B.shiftBand_proj_inj H ((ha i).symm ▸ hs) ((ha j).symm ▸ ht) e
    obtain rfl : i = j := (Fintype.equivFin _).symm.injective (Subtype.ext he)
    refine ⟨rfl, ?_⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exfalso
      have hends : ∀ b, (B.shiftBand L h (arcOf L i) (endTime b)).proj =
          (B.shiftBand L h (arcOf L i) (endTime (!b))).proj → False := fun b e' => by
        refine H.end_ne _ (arcOf_isArc L i) b _ (arcOf_isArc L i) (!b)
          (B.end_eq_of_sameBoundaryEdge L (arcOf_isArc L i) (arcOf_isArc L i) ?_) (by simp) ?_
        · rw [← arcTime_eq, ← arcTime_eq]
          rw [show B.slidePunctured L.toCurveDiagram (arcOf L i) (endTime !b) =
            B.slidePunctured L.toCurveDiagram (arcOf L i) (endTime b) from
              (congrArg Prod.fst e').symm]
          exact mem_connectedComponentIn (B.isBoundaryPoint_slide_end L (arcOf_isArc L i) b)
        · rw [← arcTime_eq, ← arcTime_eq]
          exact squash_strictMono.injective (congrArg Prod.snd e')
      have h1 : (k : ℝ) = 1 ∨ (k : ℝ) = -1 := by
        have hk1 : -1 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 :=
          ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
        have : -1 ≤ k ∧ k ≤ 1 := ⟨by exact_mod_cast hk1.1, by exact_mod_cast hk1.2⟩
        rcases (show k = 1 ∨ k = -1 by omega) with rfl | rfl <;> simp
      rcases h1 with h1 | h1
      · refine hends false ?_
        rw [show endTime false = s by simp [endTime]; linarith [hs.1, ht.2],
          show endTime (!false) = s + k by simp [endTime]; linarith [hs.1, ht.2]]
        exact e
      · refine hends true ?_
        rw [show endTime true = s by simp [endTime]; linarith [hs.2, ht.1],
          show endTime (!true) = s + k by simp [endTime]; linarith [hs.2, ht.1]]
        exact e
  · have := (B.shiftBand_proj_inj H (hl i s) ((ha j).symm ▸ ht) e).1
    exact Bool.false_ne_true ((loopOf_isArc L i).symm.trans ((congrArg L.isArc this).trans
      (arcOf_isArc L j)))
  · exact ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val).2
      (B.slideCurve_interior _ (by rw [loopOf_isArc]; exact mem_univ t))
  · exact ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val).2
      (B.slideCurve_interior _ (by rw [arcOf_isArc]; exact ht))
  · exact B.isBoundaryPoint_slide_end L (arcOf_isArc L i) b
  · erw [arcVelocity_prodMk_fst (endTime_mem b)
      ((hxa i _ (endTime_mem b)).mdifferentiableWithinAt (by simp))
      ((hha i _ (endTime_mem b)).mdifferentiableWithinAt (by simp))]
    rw [hva i _ (endTime_mem b), arcTime_eq, slideCurve, if_pos (arcOf_isArc L i)]
    exact B.slidePath_transverse (B.isArcFamily (arcOf_isArc L i)) 0 b
  · refine linearIndependent_vertical ?_ (by norm_num)
    erw [arcVelocity_prodMk_fst ht ((hxa i t ht).mdifferentiableWithinAt (by simp))
      ((hha i t ht).mdifferentiableWithinAt (by simp))]
    rw [hva i t ht]
    have h2 := B.velocity_slideCurve_ne_zero L.toCurveDiagram ((ha i).symm ▸ ht)
    rw [arcOf_isArc] at h2
    exact h2
  · refine H.end_ne _ (arcOf_isArc L p.1) p.2 _ (arcOf_isArc L q.1) q.2
      (B.end_eq_of_sameBoundaryEdge L (arcOf_isArc L p.1) (arcOf_isArc L q.1) ?_)
      (fun hh => hpq (Prod.ext ((Fintype.equivFin _).symm.injective (Subtype.ext hh.1)) hh.2)) ?_
    · rw [← arcTime_eq, ← arcTime_eq]
      exact hedge
    · rw [← arcTime_eq, ← arcTime_eq]
      exact squash_strictMono.injective e

/-- The slid link at the given heights, with vertical framing and all signs `+`. -/
def shiftTangle (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (H : IsLinkHeight L h) :
    StatedTangle S.punctured where
  numLoops := Fintype.card (LoopIndex L)
  numArcs := Fintype.card (ArcIndex L)
  loop i := B.shiftBand L h (loopOf L i)
  arc i := B.shiftBand L h (arcOf L i)
  isTangleBand := B.isTangleBand_shift H
  state _ := 1

lemma isPlus_shiftTangle (H : IsLinkHeight L h) : (B.shiftTangle L h H).IsPlus := fun _ => rfl

lemma isVertical_shiftTangle (H : IsLinkHeight L h) :
    (B.shiftTangle L h H).toTangle.IsVertical :=
  ⟨fun _ _ => ⟨1 / 4, by norm_num, rfl⟩, fun _ _ _ => ⟨1 / 4, by norm_num, rfl⟩⟩

/-- The framed points of the slid link. -/
lemma support_shiftTangle (H : IsLinkHeight L h) :
    (B.shiftTangle L h H).support =
      ⋃ i, B.shiftBand L h i '' paramDomain (L.isArc i) := by
  ext z
  simp only [Tangle.support, shiftTangle, mem_union, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨i, t, ht, rfl⟩)
    · exact ⟨_, t, by rw [loopOf_isArc]; exact mem_univ t, rfl⟩
    · exact ⟨_, t, by rw [arcOf_isArc]; exact ht, rfl⟩
  · rintro ⟨i, t, ht, rfl⟩
    rcases hi : L.isArc i with _ | _
    · exact .inl ⟨Fintype.equivFin (LoopIndex L) ⟨i, hi⟩, t, by simp [loopOf]⟩
    · rw [hi] at ht
      exact .inr ⟨Fintype.equivFin (ArcIndex L) ⟨i, hi⟩, t, ht, by simp [arcOf]⟩

/-- Two heights compare alike two points of the slid link with one shadow or over one edge, when
they compare alike the two ends these points may be. -/
lemma shiftBand_mul_pos (H : IsLinkHeight L h) {h' : Fin L.numCurves → ℝ → ℝ}
    (H' : IsLinkHeight L h') {i j : Fin L.numCurves} {s t : ℝ}
    (hs : s ∈ paramDomain (L.isArc i)) (ht : t ∈ paramDomain (L.isArc j))
    (hne : (B.slidePunctured L.toCurveDiagram i s, squash (h i s)) ≠
      (B.slidePunctured L.toCurveDiagram j t, squash (h j t)))
    (hor : B.slidePunctured L.toCurveDiagram i s = B.slidePunctured L.toCurveDiagram j t ∨
      SameBoundaryEdge (B.slidePunctured L.toCurveDiagram i s)
        (B.slidePunctured L.toCurveDiagram j t))
    (hord : L.isArc i = true → ∀ a, s = endParam a → L.isArc j = true → ∀ b, t = endParam b →
      L.curve i (endParam a) = L.curve j (endParam b) → ¬(i = j ∧ a = b) →
      0 < (h i s - h j t) * (h' i s - h' j t)) :
    0 < (squash (h i s) - squash (h j t)) * (squash (h' i s) - squash (h' j t)) := by
  have key : 0 < (h i s - h j t) * (h' i s - h' j t) := by
    have hend : ∀ k u, u ∈ paramDomain (L.isArc k) →
        B.slideCurve L.toCurveDiagram k u ∈ S.boundary →
        L.isArc k = true ∧ ∃ b, u = endParam b := fun k u hu hb =>
      (mem_innerDomain_or_eq_endParam hu).resolve_left fun hin =>
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (B.slideCurve_interior L.toCurveDiagram hin) hb
    have hedge : SameBoundaryEdge (B.slidePunctured L.toCurveDiagram i s)
        (B.slidePunctured L.toCurveDiagram j t) → 0 < (h i s - h j t) * (h' i s - h' j t) := by
      intro he
      have hbd : ∀ k u, (𝓡∂ 2).IsBoundaryPoint (B.slidePunctured L.toCurveDiagram k u) →
          B.slideCurve L.toCurveDiagram k u ∈ S.boundary := fun k u hu => by
        have h2 := ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val).1 hu
        exact h2
      obtain ⟨hi, a, ha⟩ := hend i s hs (hbd i s (by
        by_contra hn
        rw [SameBoundaryEdge, connectedComponentIn_eq_empty
          (F := (𝓡∂ 2).boundary S.punctured) hn] at he
        exact he))
      obtain ⟨hj, b, hb⟩ := hend j t ht
        (hbd j t (connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) _ he))
      refine hord hi a ha hj b hb
        (B.end_eq_of_sameBoundaryEdge L hi hj (by rw [← ha, ← hb]; exact he))
        fun hh => hne (by rw [ha, hb, hh.1, hh.2])
    rcases hor with heq | he
    · have heq' : B.slideCurve L.toCurveDiagram i s = B.slideCurve L.toCurveDiagram j t :=
        congrArg Subtype.val heq
      rcases B.slideCurve_meet _ hs ht heq' with ⟨rfl, rfl⟩ | ⟨hs', ht', hc⟩
      · exact absurd rfl hne
      · by_cases hd : i = j ∧ ∃ k : ℤ, t = s + k
        · obtain ⟨rfl, k, hk⟩ := hd
          exact absurd (Prod.ext heq (congrArg squash (H.apply_eq hs' ht hk).symm)) hne
        · rcases pos_and_pos_or_neg_and_neg_of_mul_pos (H.crossing i j s hs' t ht' hc hd) with
            ⟨a, b⟩ | ⟨a, b⟩
          · exact mul_pos a (pos_of_mul_pos_left (H'.crossing i j s hs' t ht' hc hd) b.le)
          · exact mul_pos_of_neg_of_neg a
              (neg_of_mul_pos_left (H'.crossing i j s hs' t ht' hc hd) b.le)
    · exact hedge he
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos key with ⟨u, v⟩ | ⟨u, v⟩
  · exact mul_pos (sub_pos.2 (squash_strictMono (sub_pos.1 u)))
      (sub_pos.2 (squash_strictMono (sub_pos.1 v)))
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (squash_strictMono (sub_neg.1 u)))
      (sub_neg.2 (squash_strictMono (sub_neg.1 v)))

/-- Heights with the same order of the ends at each marked point give isotopic tangles. -/
theorem shiftTangle_isIsotopic_of_lt_iff (H : IsLinkHeight L h) {h' : Fin L.numCurves → ℝ → ℝ}
    (H' : IsLinkHeight L h')
    (hord : ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
      L.curve i (endParam a) = L.curve j (endParam b) →
      (h i (endParam a) < h j (endParam b) ↔ h' i (endParam a) < h' j (endParam b))) :
    (B.shiftTangle L h H).IsIsotopic (B.shiftTangle L h' H') := by
  set α := B.shiftTangle L h H
  let idx : α.toTangle.Param → Fin L.numCurves × ℝ :=
    Sum.elim (fun a => (loopOf L a.1, a.2)) fun a => (arcOf L a.1, (a.2 : ℝ))
  have hpt : ∀ p, α.toTangle.pointAt p = B.shiftBand L h (idx p).1 (idx p).2 := fun p => by
    rcases p with a | a <;> rfl
  have hdom : ∀ p, (idx p).2 ∈ paramDomain (L.isArc (idx p).1) := fun p => by
    rcases p with a | a
    · show a.2 ∈ paramDomain (L.isArc (loopOf L a.1))
      exact (congrArg paramDomain (loopOf_isArc L a.1)).ge (mem_univ a.2)
    · show (a.2 : ℝ) ∈ paramDomain (L.isArc (arcOf L a.1))
      exact (congrArg paramDomain (arcOf_isArc L a.1)).ge a.2.2
  let K : α.toTangle.Heights :=
    { loopHeight := fun i t => squash (h' (loopOf L i) t)
      loopLength := fun _ _ => 1 / 4
      arcHeight := fun i t => squash (h' (arcOf L i) t)
      arcLength := fun _ _ => 1 / 4
      contDiff_loopHeight := fun i => H'.contDiff_loopHeight (loopOf_isArc L i)
      contDiff_loopLength := fun _ => contDiff_const
      contDiffOn_arcHeight := fun i => H'.contDiffOn_arcHeight (arcOf_isArc L i)
      contDiffOn_arcLength := fun _ => contDiffOn_const
      periodic_loopHeight := fun i t => by simp only [H'.periodic _ (loopOf_isArc L i) t]
      periodic_loopLength := fun _ _ => rfl
      loopHeight_mem := fun _ _ => squash_mem _
      arcHeight_mem := fun _ _ _ => squash_mem _
      loopLength_pos := fun _ _ => by norm_num
      arcLength_pos := fun _ _ _ => by norm_num
      mul_pos := fun p q hne hor => by
        rw [hpt, hpt] at hne hor ⊢
        have key := B.shiftBand_mul_pos H H' (hdom p) (hdom q) hne hor
          fun hi a ha hj b hb hc hne' => by
            have hiff := hord _ hi a _ hj b hc
            rw [ha, hb]
            rcases (H.end_ne _ hi a _ hj b hc hne').lt_or_gt with h1 | h1
            · exact mul_pos_of_neg_of_neg (sub_neg.2 h1) (sub_neg.2 (hiff.1 h1))
            · exact mul_pos (sub_pos.2 h1) (sub_pos.2 (lt_of_le_of_ne
                (not_lt.1 fun h2 => h1.not_gt (hiff.2 h2)) (H'.end_ne _ hi a _ hj b hc hne').symm))
        rcases p with a | a <;> rcases q with b | b <;> exact key }
  have hl : K.loopStage 1 = fun i => B.shiftBand L h' (loopOf L i) := by
    funext i t
    simp [Tangle.Heights.loopStage, shiftBand, shiftTangle, α, K]
  have har : K.arcStage 1 = fun i => B.shiftBand L h' (arcOf L i) := by
    funext i t
    simp [Tangle.Heights.arcStage, shiftBand, shiftTangle, α, K]
  have e : (⟨K.tangle (B.isVertical_shiftTangle H), α.state⟩ : StatedTangle S.punctured) =
      B.shiftTangle L h' H' := by
    simp only [Tangle.Heights.tangle, shiftTangle, α]
    congr
  exact e ▸ Tangle.Heights.isIsotopic α K (B.isVertical_shiftTangle H)

/-- Other heights in positive order give an isotopic tangle. -/
theorem shiftTangle_isIsotopic (H : IsShiftHeight B L h) {h' : Fin L.numCurves → ℝ → ℝ}
    (H' : IsShiftHeight B L h') :
    (B.shiftTangle L h H.toIsLinkHeight).IsIsotopic (B.shiftTangle L h' H'.toIsLinkHeight) :=
  B.shiftTangle_isIsotopic_of_lt_iff _ _ (H.end_lt_iff H')

end ShiftBoxes

end Canon.MarkedSurface
