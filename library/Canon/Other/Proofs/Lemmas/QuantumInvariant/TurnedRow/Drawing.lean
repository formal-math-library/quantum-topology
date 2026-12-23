import Canon.Other.Proofs.Lemmas.QuantumInvariant.TurnedRow
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Assembly
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Existence
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedLinesClass
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CollaredPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Drawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ReglueStep

/-!
# Drawings of turned lines in a closed graph

The lines over the places of a row are a drawing of the identity. A closed graph that shows in the
cube these lines turned once about the height axis is isotopic to one that is unchanged outside the
cube and shows a drawing of a diagram with the word of a full turn inside.

## Main results

* `Canon.Skein.Encircled.isDrawing_linesPicture`
* `Canon.Skein.Encircled.exists_drawing_of_turned`
-/

noncomputable section

open CategoryTheory Set Real Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Encircled

open RibbonExamples RibbonGraphCategory RibbonLevel PlaneGraphs SlicedTangle
open RibbonTangle hiding Space
open SlabDiagram hiding Plane

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s : List (TangleEnd κ)}

lemma turnAbout_zero : turnAbout (fun _ => 0) = _root_.id := by
  funext z
  ext i
  fin_cases i <;> simp [turnAbout]

/-- The unturned lines. -/
lemma map_turnAbout_zero (s : List (TangleEnd κ)) :
    ((linesPicture s : SpacePicture κ Coupon).map (turnAbout fun _ => 0) : SpacePicture κ Coupon) =
      linesPicture s := by
  rw [turnAbout_zero]
  simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, tangentMap_id]

/-- The ribbon points of the lines. -/
lemma mem_linesPicture_iff {d : RibbonPoint κ (𝓡 3) Space} :
    d ∈ (linesPicture s : SpacePicture κ Coupon).ribbons ↔ ∃ (j : Fin s.length) (y r : ℝ),
      |y| ≤ 1 ∧ 0 < r ∧ d = (framedPoint !₂[lane s.length j, y, 0] !₂[-side (s.get j).2, 0, 0],
        ⟨!₂[lane s.length j, y, 0], r • !₂[0, side (s.get j).2, 0]⟩, (s.get j).1) := by
  have h : ∀ (j : Fin s.length) (y r : ℝ), turnedRibbon (fun _ => 0) j y r =
      ((framedPoint !₂[lane s.length j, y, 0] !₂[-side (s.get j).2, 0, 0],
        ⟨!₂[lane s.length j, y, 0], r • !₂[0, side (s.get j).2, 0]⟩, (s.get j).1) :
        RibbonPoint κ (𝓡 3) Space) := fun j y r =>
    turnedRibbon_of_eq_id (by rw [turnAbout_zero])
  have h' := mem_map_linesPicture_iff (Coupon := Coupon) (φ := fun _ => 0) (d := d) (s := s)
  rw [map_turnAbout_zero] at h'
  simp only [h] at h'
  exact h'

/-- The lines are a drawing of the identity. -/
theorem isDrawing_linesPicture (s : List (TangleEnd κ)) :
    IsDrawing (linesPicture s : SpacePicture κ Coupon) (SlicedTangle.id s) := by
  refine ⟨?_, ⟨by simp [RibbonPicture.restrict, RibbonPicture.coupons, linesPicture],
    fun j y => !₂[lane s.length j, y, 0], ⟨fun j => ?_, fun j y _ => by simp, ?_, ?_⟩,
    fun i j hij y _ => ?_⟩, ?_⟩
  · rintro z (⟨d, hd, rfl⟩ | hz)
    · obtain ⟨j, y, r, hy, hr, rfl⟩ := mem_linesPicture_iff.1 hd
      have := abs_lane_lt j
      refine ⟨?_, by simpa [RibbonPoint.framed, framedPoint] using hy,
        by simp [RibbonPoint.framed, framedPoint]⟩
      show |lane s.length j| < 1
      linarith
    · simp [linesPicture, RibbonPicture.coupons] at hz
  · exact ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => by fin_cases k <;> simp <;> fun_prop)).continuousOn
  · ext z
    constructor
    · rintro ⟨d, ⟨hd, -⟩, rfl⟩
      obtain ⟨j, y, r, hy, hr, rfl⟩ := mem_linesPicture_iff.1 hd
      exact mem_iUnion.2 ⟨j, y, abs_le.1 hy, rfl⟩
    · intro hz
      obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hz
      exact ⟨_, ⟨mem_linesPicture_iff.2 ⟨j, y, 1, abs_le.2 hy, one_pos, rfl⟩,
        by show (!₂[lane s.length j, y, 0] : Space) 1 ∈ Icc (-1 : ℝ) 1; simpa using hy⟩, rfl⟩
  · rintro d ⟨hd, -⟩
    obtain ⟨j, y, r, -, hr, rfl⟩ := mem_linesPicture_iff.1 hd
    refine ⟨⟨by simp [coord, RibbonPoint.framed, framedPoint], ?_⟩, fun i y' _ e => ?_⟩
    · simp [coord, RibbonPoint.framed, framedPoint]
      rw [mul_assoc, side_mul_self, mul_one]
      exact hr
    · obtain rfl : j = i := lane_injective _ (by
        simpa [RibbonPoint.framed, framedPoint] using congrArg (fun p : Space => p 0) e)
      refine ⟨rfl, ?_⟩
      simp [coord]
      cases (s.get j).2 <;> simp [side, hr]
  · show lane s.length i < lane s.length j
    rw [lane_eq, lane_eq]
    linarith [gap_lt_gap (n := s.length) (show (i : ℕ) < j from hij)]
  · refine RibbonPicture.isOfArcs_of_finite (b := laneBand s fun _ => 1)
      (x := fun j => (s.get j).1) (fun j => (contMDiff_framedPoint
        (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
        contDiff_const).contMDiffOn) (fun i j t _ t' _ e => ?_) rfl
    obtain rfl : i = j := lane_injective _ (by
      simpa [laneBand] using congrArg (fun p : Space => p 0) e)
    exact congrArg (fun p : Space => framedPoint p !₂[-(side (s.get i).2 * 1), 0, 0]) e

/-- A row with the colours and directions of `s` at the places of the lines. -/
def laneObject (s : List (TangleEnd κ)) : SkeinObject κ (𝓡 2) Plane where
  size := s.length
  point j := ⟨!₂[lane s.length j, 0],
    (if (s.get j).2 then -EuclideanSpace.single 0 1 else EuclideanSpace.single 0 1 : Plane)⟩
  injective_proj i j h :=
    lane_injective _ (by simpa using congrArg (fun p : Plane => p 0) h)
  framing_ne_zero j := by
    have h : (EuclideanSpace.single 0 1 : Plane) ≠ 0 := fun h => by
      simpa using congrArg (fun v : Plane => v 0) h
    show (if _ then _ else _ : Plane) ≠ 0
    split_ifs
    exacts [neg_ne_zero.2 h, h]
  colour j := (s.get j).1
  upward j := (s.get j).2

lemma rowEnds_laneObject (s : List (TangleEnd κ)) : rowEnds (laneObject s) = s :=
  List.ofFn_get s

lemma isRow_laneObject (s : List (TangleEnd κ)) : RibbonGraphCategory.IsRow (laneObject s) := by
  refine ⟨fun i j h => ?_, fun j => ⟨?_, by simp [laneObject], ?_⟩⟩
  · change Fin s.length at i j
    show lane s.length i < lane s.length j
    rw [lane_eq, lane_eq]
    linarith [gap_lt_gap (n := s.length) (show (i : ℕ) < j from h)]
  · show |lane s.length j| < 1
    linarith [abs_lane_lt (n := s.length) j]
  · rfl

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The column over the row is the lines. -/
lemma map_cubePoint_column (s : List (TangleEnd V)) :
    (((laneObject s).column (CouponColour V) (Icc 0 1)).map cubePoint :
      SpacePicture V (CouponColour V)) = linesPicture s := by
  have hp : ∀ (j : Fin s.length) (h : ℝ) (v : Plane) (w : ℝ),
      tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint
        ⟨((!₂[lane s.length j, 0] : Plane), h), (v, w)⟩ =
      framedPoint !₂[lane s.length j, 2 * h - 1, 0] !₂[v 0, 2 * w, -(v 1)] := fun j h v w => by
    refine Bundle.TotalSpace.ext (by simp [tangentMap, cubePoint]) (heq_of_eq ?_)
    show mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint _ (v, w) = _
    rw [mfderiv_cubePoint]
    rfl
  have key : ∀ (j : Fin s.length) (h r : ℝ),
      ((tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint
          ⟨(((laneObject s).point j).proj, h), (((laneObject s).point j).2, (0 : ℝ))⟩,
        tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) cubePoint
          ⟨(((laneObject s).point j).proj, h), ((0 : Plane),
            if (laneObject s).upward j then r else -r)⟩, (laneObject s).colour j) :
        RibbonPoint V (𝓡 3) Space) =
      (framedPoint !₂[lane s.length j, 2 * h - 1, 0] !₂[-side (s.get j).2, 0, 0],
        ⟨!₂[lane s.length j, 2 * h - 1, 0], (2 * r) • !₂[0, side (s.get j).2, 0]⟩,
        (s.get j).1) := fun j h r => by
    refine Prod.ext ((hp j h _ 0).trans (congrArg (framedPoint _) ?_))
      (Prod.ext ((hp j h _ _).trans (congrArg (framedPoint _) ?_)) rfl)
    · ext i
      simp only [laneObject]
      cases (s.get j).2 <;> fin_cases i <;> simp [side]
    · ext i
      simp only [laneObject]
      rcases Bool.eq_false_or_eq_true (s.get j).2 with e | e <;> rw [List.get_eq_getElem] at e <;>
        fin_cases i <;> simp [e, side]
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (by simp [linesPicture, RibbonPicture.map,
    RibbonPicture.coupons, SkeinObject.column])
  · rintro ⟨_, ⟨j, h, hh, r, hr, rfl⟩, rfl⟩
    exact mem_linesPicture_iff.2 ⟨j, 2 * h - 1, 2 * r,
      abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩, by positivity, key j h r⟩
  · intro hd
    obtain ⟨j, y, r, hy, hr, rfl⟩ := mem_linesPicture_iff.1 hd
    refine ⟨_, ⟨j, (y + 1) / 2, ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩,
      r / 2, half_pos hr, rfl⟩, (key j ((y + 1) / 2) (r / 2)).trans ?_⟩
    rw [show 2 * ((y + 1) / 2) - 1 = y by ring, show 2 * (r / 2) = r by ring]

/-- A graph with the tangle cut out of it replaced shows in the closed cube just the new tangle and
outside the open cube what it showed before, if the old tangle is all that it shows in the cube. -/
lemma restrict_compl_union_eq {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    {G G' : Tangle κ Coupon} {δ δ' : ℝ} (hG : IsBoxed G δ) (hG' : IsBoxed G' δ')
    (hrel : RelIsotopic G G') (hc : G'.numCoupons = 0)
    (h : (RibbonPicture.ofGraph T.1).restrict closedBox = RibbonPicture.ofGraph G) :
    let Q := ((RibbonPicture.ofGraph T.1).restrict modelBoxᶜ).union
      ((RibbonPicture.ofGraph G').restrict modelBox)
    Q.restrict closedBox = RibbonPicture.ofGraph G' ∧
      Q.restrict modelBoxᶜ = (RibbonPicture.ofGraph T.1).restrict modelBoxᶜ := by
  have hempty : IsEmpty (Fin G'.numCoupons) := hc ▸ Fin.isEmpty
  have hGc : IsEmpty (Fin G.numCoupons) := hrel.numCoupons_eq.trans hc ▸ Fin.isEmpty
  have hnc : ∀ c, ∀ p : Icc (0 : ℝ × ℝ) 1, c ∈ (RibbonPicture.ofGraph T.1).coupons →
      c.1 p ∉ closedBox := fun c p hm hp => by
    have hmem : c ∈ (RibbonPicture.ofGraph G).coupons := h ▸ ⟨hm, p, hp⟩
    obtain ⟨i, -⟩ := hmem
    exact hGc.elim i
  have hin : ∀ d ∈ (RibbonPicture.ofGraph G').ribbons, d.framed.proj ∈ closedBox := by
    rintro _ ⟨e, t, ht, r, -, rfl⟩ j
    obtain ⟨h0, h1, h1', h2⟩ := hG'.curve_mem e ht
    fin_cases j
    exacts [h0.le, abs_le.2 ⟨h1, h1'⟩, h2.le]
  refine ⟨Prod.ext (Set.ext fun d => ⟨?_, fun hd => ⟨?_, hin d hd⟩⟩) (Set.ext fun c => ⟨?_, ?_⟩),
    Prod.ext (Set.ext fun d => ⟨?_, fun hd => ⟨.inl hd, hd.2⟩⟩) (Set.ext fun c => ⟨?_, ?_⟩)⟩
  · rintro ⟨⟨hd, hn⟩ | hd, hK⟩
    · exact (hG.ribbons_notMem_iff hG' hrel d hn).2 (h ▸ ⟨hd, hK⟩)
    · exact hd.1
  · by_cases hm : d.framed.proj ∈ modelBox
    · exact .inr ⟨hd, hm⟩
    · have hdG := (hG.ribbons_notMem_iff hG' hrel d hm).1 hd
      rw [← h] at hdG
      exact .inl ⟨hdG.1, hm⟩
  · rintro ⟨hc' | hc', p, hp⟩
    · exact absurd hp (hnc c p hc'.1)
    · exact hc'.1
  · rintro ⟨i, -⟩
    exact hempty.elim i
  · rintro ⟨⟨hd, -⟩ | ⟨hd, hm⟩, hK⟩
    · exact ⟨hd, hK⟩
    · exact absurd hm hK
  · rintro ⟨hc' | ⟨⟨i, -⟩, -⟩, p, hp⟩
    · exact ⟨hc'.1, p, hp⟩
    · exact hempty.elim i
  · rintro ⟨hc', p, hp⟩
    exact ⟨.inl ⟨hc', p, hp⟩, p, hp⟩

/-- A graph that shows in the cube the lines turned once along a monotone path is isotopic to one
that is the same outside the open cube and shows inside a drawing of a diagram with the word of a full
turn. -/
theorem exists_drawing_of_turned {s : List (TangleEnd V)} (o : Bool)
    {S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space} {τ : ℝ → ℝ}
    (hτ : IsHeightPath τ 0 1) (hmono : Monotone τ)
    (hS : (RibbonPicture.ofGraph S.1).restrict closedBox = (linesPicture s).map
      (turnAbout fun y => (bif o then 2 * π else -(2 * π)) * τ ((y + 1) / 2))) :
    ∃ (S' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space)
      (d : SlicedTangle V (CouponColour V) s s), S.IsIsotopic S' ∧
      (RibbonPicture.ofGraph S'.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph S'.1).restrict closedBox) d ∧
      WordIsotopic s s d.slices (fullTurnWord o s) := by
  set q : ℝ := bif o then 2 * π else -(2 * π)
  set φ : ℝ → ℝ := fun y => q * τ ((y + 1) / 2) with hφdef
  set X := laneObject s
  obtain ⟨ε, hε, hlo, hhi⟩ := hτ.ends
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul (hτ.smooth.comp (by fun_prop))
  have hq : cos q = 1 ∧ sin q = 0 := by
    cases o <;> simp [q]
  have hend : ∀ z : Space, 1 - ε ≤ |z 1| → turnAbout φ =ᶠ[𝓝 z] _root_.id := fun z hz => by
    have hO : IsOpen {w : Space | 1 - 2 * ε < |w 1|} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hO.mem_nhds (show 1 - 2 * ε < |z 1| by linarith)] with w hw
    rcases lt_abs.1 (show 1 - 2 * ε < |w 1| from hw) with h | h
    · have h1 : φ (w 1) = q := by simp [φ, hhi ((w 1 + 1) / 2) (by linarith)]
      ext i; fin_cases i <;> simp [turnAbout, h1, hq]
    · have h1 : φ (w 1) = 0 := by simp [φ, hlo ((w 1 + 1) / 2) (by linarith)]
      ext i; fin_cases i <;> simp [turnAbout, h1]
  obtain ⟨G, δ, hG, hcut, hpicG⟩ := exists_isCutOut_of_turned hφ hε hend hS
  obtain ⟨G', δ', sl, sr, d, hrel, hG', hd, hs, ht⟩ := hG.exists_drawing
  obtain ⟨S', hiso, -, hpic'⟩ := hcut.exists_glued hrel
  have hc : G'.numCoupons = 0 := by
    have : IsEmpty (Fin G.numCoupons) := range_eq_empty_iff.1
      ((congrArg Prod.snd hpicG).trans (by simp [linesPicture, RibbonPicture.map,
        RibbonPicture.coupons]))
    rw [← hrel.numCoupons_eq]
    by_contra h
    exact this.elim ⟨0, Nat.pos_of_ne_zero h⟩
  obtain ⟨hinS', houtS'⟩ := restrict_compl_union_eq hG hG' hrel hc (hS.trans hpicG.symm)
  have hid : ∀ P : SpacePicture V (CouponColour V),
      (P.map _root_.id : SpacePicture V (CouponColour V)) = P := fun P => by
    simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, tangentMap_id]
  rw [image_id, hid] at hpic'
  -- the tangle as a diagram over the row
  have hcol : (SkeinDiagram.lines X).picture = X.column (CouponColour V) (Icc 0 1) :=
    SkeinDiagram.isVerticalLines_lines X
  have hlines : ((SkeinDiagram.lines X).picture.map cubePoint : SpacePicture V (CouponColour V)) =
      linesPicture s := by
    rw [hcol]
    exact map_cubePoint_column s
  have hA : AgreesAtEnds ((SkeinDiagram.lines X).picture.map cubePoint) G := by
    refine ⟨fun i b hb => (hG.free_mem i b hb).2.1, ε, hε, ?_⟩
    rw [hlines, hpicG]
    refine Prod.ext (Set.ext fun x => ⟨?_, ?_⟩) (by simp [linesPicture, RibbonPicture.map,
      RibbonPicture.restrict, RibbonPicture.coupons])
    · rintro ⟨hx, hm⟩
      obtain ⟨j, y, r, hy, hr, rfl⟩ := mem_map_linesPicture_iff.1 hx
      have h1 : 1 - ε ≤ |(!₂[lane s.length j, y, 0] : Space) 1| := by
        have h : 1 - ε < |turnAbout φ !₂[lane s.length j, y, 0] 1| := hm
        simpa using h.le
      rw [turnedRibbon_of_eq_id (hend _ h1)] at hm ⊢
      exact ⟨mem_linesPicture_iff.2 ⟨j, y, r, hy, hr, rfl⟩, hm⟩
    · rintro ⟨hx, hm⟩
      obtain ⟨j, y, r, hy, hr, rfl⟩ := mem_linesPicture_iff.1 hx
      refine ⟨mem_map_linesPicture_iff.2 ⟨j, y, r, hy, hr,
        (turnedRibbon_of_eq_id (hend _ ?_)).symm⟩, hm⟩
      have h : 1 - ε < |(!₂[lane s.length j, y, 0] : Space) 1| := hm
      exact h.le
  obtain ⟨hiff, hiso'⟩ := exists_isIsotopic_of_relIsotopic (T₀ := SkeinDiagram.lines X) hrel
  set U := toDiagram (SkeinDiagram.lines X) G' (hiff.1 hA)
  set T := toDiagram (SkeinDiagram.lines X) G hA
  have hback : ∀ (A : Tangle V (CouponColour V))
      (h : AgreesAtEnds ((SkeinDiagram.lines X).picture.map cubePoint) A),
      ((toDiagram (SkeinDiagram.lines X) A h).picture.map cubePoint :
        SpacePicture V (CouponColour V)) = RibbonPicture.ofGraph A := fun A h =>
    (congrArg (fun P => RibbonPicture.map cubePoint P)
      (A.ofGraph_map contMDiff_slabPoint (Function.LeftInverse.injective cubePoint_slabPoint)
        injective_mfderiv_slabPoint)).trans (picture_map_cubePoint _)
  have hT : T.picture = (X.column (CouponColour V) (Icc 0 1)).map fun z =>
      (rotatePlane (q * τ z.2) z.1, z.2) := by
    have hg : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
        fun z : Plane × ℝ => (rotatePlane (q * τ z.2) z.1, z.2) := by
      have h : (fun z : Plane × ℝ => (rotatePlane (q * τ z.2) z.1, z.2)) =
          slabPoint ∘ turnAbout φ ∘ cubePoint := funext fun z => by
        refine Prod.ext ?_ (by simp [slabPoint, turnAbout, cubePoint])
        ext i
        fin_cases i <;> simp [slabPoint, turnAbout, cubePoint, rotatePlane, φ] <;> ring
      rw [h]
      exact contMDiff_slabPoint.comp
        ((contDiff_turnAbout hφ).contMDiff.comp contMDiff_cubePoint)
    have h : cubePoint ∘ (fun z : Plane × ℝ => (rotatePlane (q * τ z.2) z.1, z.2)) =
        turnAbout φ ∘ cubePoint := funext fun z => by
      ext i
      fin_cases i <;> simp [turnAbout, cubePoint, rotatePlane, φ] <;> ring
    rw [← picture_map_slabPoint T.picture, hback G hA, hpicG, ← map_cubePoint_column s,
      RibbonPicture.map_map _ (contMDiff_cubePoint.mdifferentiable (by simp))
        ((contDiff_turnAbout hφ).contMDiff.mdifferentiable (by simp)), ← h,
      ← RibbonPicture.map_map _ (hg.mdifferentiable (by simp))
        (contMDiff_cubePoint.mdifferentiable (by simp)), picture_map_slabPoint]
  have hU : U.picture.map cubePoint = RibbonPicture.ofGraph G' := hback G' _
  obtain ⟨hX, hY⟩ := hasEnds_cubeTangle (isRow_laneObject s) (isRow_laneObject s) U
  simp only [levelSet, ofGraph_cubeTangle, hU] at hX hY
  obtain rfl := hs.unique hX
  obtain rfl := ht.unique hY
  have hword := wordIsotopic_fullTurnWord_of_turned o (isRow_laneObject s)
    (fun L η _ => sameWord_of_isNear L η) hτ hmono hT (hiso' hA _)
    (hU ▸ hd : IsDrawing (U.picture.map cubePoint) d)
  have he := rowEnds_laneObject s
  refine ⟨S', d.copy he he, hiso, by rw [hpic']; exact houtS', ?_, ?_⟩
  · rw [hpic', hinS']
    obtain ⟨h1, h2, h3⟩ := hd
    exact ⟨h1, (congrArg (fun l => IsWordPicture _ d.slices l (-1) 1) he).mp h2, h3⟩
  · exact (congrArg (fun l => WordIsotopic s s d.slices (fullTurnWord o l)) he).mp
      (hword.cast he he)

end Canon.Skein.Encircled

end
