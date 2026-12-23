import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.EncircledSlabs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelNetwork

/-!
# The drawing of the model graph with the circle round the last points

The circle of the box is isotopic, off the graph, to the leaning circle, and the graph with the
leaning circle shows the word of the model with a circle round the bundle of the last points.

## Main results

* `Canon.JohnsonModel.exists_isDrawing_boxKnot`
-/

noncomputable section

open Real Set
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open StandardSurface (Space)
open Skein (RibbonPicture IsBranched IsWordPicture IsDrawing)
open SlicedTangle UnrolledWeightModule
open SphereHandle (boxKnot)
open Layout (bottom)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {l : Layout} {C : Colouring l κ} {mid w : ℝ} {u : κ}

lemma height_mem_of_mem_circlePicture (hw : 0 < w) {z : Space}
    (hz : z ∈ (circlePicture (mid := mid) (Coupon := Coupon) hw u).points) :
    z 1 ∈ Icc (7 / 25 : ℝ) (8 / 25) := by
  rcases hz with hz | hz
  · obtain ⟨b, y, hy, rfl⟩ := (isBranched_circlePicture hw).exists_of_mem_ribbonSet hz
    show armPoint mid w b y 1 ∈ _
    rw [armPoint_one]
    exact hy
  · rw [coupons_circlePicture] at hz
    simp at hz

/-- Away from the heights of the circle the picture with the circle is that of the graph. -/
lemma restrict_circlePicture_union (hw : 0 < w) (Q : RibbonPicture κ Coupon (𝓡 3) Space) {a b : ℝ}
    (h : b < 7 / 25 ∨ 8 / 25 < a) :
    Q.restrict {z | z 1 ∈ Icc a b} =
      ((circlePicture (mid := mid) hw u).union Q).restrict {z | z 1 ∈ Icc a b} := by
  rw [RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty
    (P := circlePicture (mid := mid) hw u)]
  · exact (RibbonPicture.union_empty _).2.symm
  refine disjoint_left.2 fun z hz hz' => ?_
  have := height_mem_of_mem_circlePicture hw hz
  rcases h with h | h <;> linarith [this.1, this.2, hz'.1, hz'.2]

variable (B : Boxes C Coupon)

/-- The picture of the graph with the leaning circle shows the word with the circle put in. -/
theorem isWordPicture_word_encircled (hw : 0 < w) {m : ℕ} (hm : m ≤ l.points)
    (hbox : IsBundleBox l m mid w) (hlo : -(1 / 2) ≤ mid - 3 / 2 * w)
    (hhi : mid + 3 / 2 * w ≤ 1)
    (hd : Disjoint (circlePicture (mid := mid) (Coupon := Coupon) hw u).ribbonSet
      (RibbonPicture.ofGraph (graph C B).1).ribbonSet) :
    IsWordPicture ((circlePicture (mid := mid) hw u).union (RibbonPicture.ofGraph (graph C B).1))
      (word C B ((encirclingWord true ((List.ofFn C.point).drop m) u).map
        (Slice.whisker · (C.pointRow m) (Colouring.mirrorEnds C.lowerEnds))))
      [] (-2) (bottom l.genus + 1) := by
  have hP := isValid_pieces C B
  have hbr := isBranched_union (isBranched_circlePicture (mid := mid) (u := u) hw)
    (isBranched hP) hd
  have hcap := l.capLevel_mem (le_refl l.points)
  refine isWordPicture_word hP (a₀ := 1 / 5) (by norm_num) (by linarith [hcap.1])
    (restrict_circlePicture_union hw _ (.inl (by norm_num)))
    (restrict_circlePicture_union hw _ (.inr (by linarith [hcap.1])))
    (fun hrest => isWordPicture_encircled hw hbox hbr (fun c hc p hp => ?_) hlo hhi hm hrest)
  rcases hc with hc | hc
  · rw [coupons_circlePicture] at hc
    exact hc
  · rcases coupon_height hP hc p with h | h
    · linarith [h.2, hp.1]
    · linarith [h.1, hp.2, hcap.2, (l.upperBottom_mem false).1,
        Layout.three_le_holeAbscissa l.pair]

variable {r : ℕ} [r.AtLeastTwo]

/-- The graph with the circle of the box round the last points is isotopic to a drawing of the word
with a circle round them. -/
theorem exists_isDrawing_boxKnot {C : Colouring l (UnrolledWeightModule r)}
    (B : Boxes C (CouponColour (UnrolledWeightModule r))) (hw : 0 < w)
    {P g : List (TangleEnd (UnrolledWeightModule r))} (hpts : List.ofFn C.point = P ++ g)
    (hout : ∀ j : Fin l.points, j.1 < P.length → l.pointTrack j ≤ mid - 3 / 2 * w)
    (hin : ∀ j : Fin l.points, P.length ≤ j.1 → |l.pointTrack j - mid| ≤ w)
    (hlo : -(1 / 2) ≤ mid - 3 / 2 * w) (hhi : mid + 3 / 2 * w ≤ 1)
    (hd : Disjoint (boxKnot (boxMap_chart (mid := mid) hw).1
      (injective_boxMap hw)).toFramedLink.image (graph C B).1.image)
    (u : Fin (boxKnot (boxMap_chart (mid := mid) hw).1
      (injective_boxMap hw)).toFramedLink.numComponents → UnrolledWeightModule r)
    (i : Fin (boxKnot (boxMap_chart (mid := mid) hw).1
      (injective_boxMap hw)).toFramedLink.numComponents) :
    ∃ G' : SpaceRibbonGraph r,
      (SpaceRibbonGraph.withLoops (graph C B)
        (boxKnot (boxMap_chart (mid := mid) hw).1 (injective_boxMap hw)).toFramedLink u
          hd).IsIsotopic G' ∧
      IsDrawing (RibbonPicture.ofGraph G'.1)
        (⟨word C B (pointsWord C ((encircling true g (u i)).whiskerLeft P :
            WeightDiagram _ _).slices),
          isPath_word C B (isPath_pointsWord C hpts
            ((encircling true g (u i)).whiskerLeft P : WeightDiagram _ _).isPath)⟩ :
          ClosedRibbonGraphDiagram (UnrolledWeightModule r)) := by
  set m := P.length
  have hm : m ≤ l.points := by
    have := congrArg List.length hpts
    simp at this
    omega
  have hbox : IsBundleBox l m mid w := fun j => ⟨hout j, hin j⟩
  obtain ⟨x, rfl⟩ : ∃ x, u = fun _ => x :=
    ⟨u i, funext fun j => congrArg u (Subsingleton.elim (α := Fin 1) j i)⟩
  obtain ⟨hd', hiso⟩ := exists_tiltedLink_isIsotopic (C := C) (B := B) hw hbox hd fun _ => x
  set G := SpaceRibbonGraph.withLoops (graph C B) (tiltedLink (mid := mid) hw).toFramedLink
    (fun _ => x) hd'
  set S := (circlePicture (mid := mid) hw x).union (RibbonPicture.ofGraph (graph C B).1)
  have hG : RibbonPicture.ofGraph G.1 = S := by
    exact RibbonPicture.ofGraph_union _ _
      (hd'.mono_left (FramedLink.image_toRibbonGraph _ _).le)
  have hdS : Disjoint (circlePicture (mid := mid) (Coupon := CouponColour (UnrolledWeightModule r))
      hw x).ribbonSet
      (RibbonPicture.ofGraph (graph C B).1).ribbonSet := by
    refine hd'.mono (fun z hz => ?_) fun z hz => ?_
    · rw [← FramedLink.image_toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
        (tiltedLink (mid := mid) hw).toFramedLink fun _ => x, ← RibbonPicture.points_ofGraph]
      exact .inl hz
    · rw [← RibbonPicture.points_ofGraph]
      exact .inl hz
  obtain ⟨R, hR⟩ := G.1.isCompact_image.exists_bound_of_continuousOn
    (f := fun z : EuclideanSpace ℝ (Fin 3) => z) continuousOn_id
  have hw' : word C B (pointsWord C ((encircling true g x).whiskerLeft P :
      WeightDiagram _ _).slices) = word C B ((encirclingWord true ((List.ofFn C.point).drop m)
        x).map (Slice.whisker · (C.pointRow m) (Colouring.mirrorEnds C.lowerEnds))) := by
    congr 1
    rw [pointsWord, slices_whiskerLeft, List.map_map, hpts, List.drop_left]
    refine List.map_congr_left fun x _ => ?_
    rw [Function.comp_apply, Slice.whisker_whisker, List.nil_append, C.pointRow_zero,
      Colouring.pointRow, hpts, List.take_left]
  have hheight : ∀ z ∈ (RibbonPicture.ofGraph G.1).points,
      z 1 ∈ Icc (-2) (bottom l.genus + 1) := fun z hz => by
    rw [hG, RibbonPicture.points_union] at hz
    rcases hz with hz | hz
    · have := height_mem_of_mem_circlePicture hw hz
      constructor <;> linarith [this.1, this.2, Layout.bottom_le_bottom (Nat.zero_le l.genus),
        l.capLevel_zero, show l.capLevel 0 = 8 / 5 from rfl]
    · exact points_height C B hz
  have hbound : ∀ z ∈ (RibbonPicture.ofGraph G.1).points,
      |z 0| ≤ |R| + 1 ∧ |z 2| ≤ |R| + 1 := fun z hz => by
    rw [RibbonPicture.points_ofGraph] at hz
    have h := fun k => ((PiLp.norm_apply_le z k).trans (hR z hz)).trans
      (show R ≤ |R| + 1 by linarith [le_abs_self R])
    exact ⟨h 0, h 2⟩
  obtain ⟨G', hG', hdraw⟩ := Skein.exists_drawn_in_cube G (R := |R| + 1) (by positivity)
    (lo := -2) (hi := bottom l.genus + 1)
    (by linarith [Layout.bottom_le_bottom (Nat.zero_le l.genus), l.capLevel_zero,
      show l.capLevel 0 = 8 / 5 from rfl])
    (fun z hz => ⟨hheight z hz, hbound z hz⟩)
    (⟨word C B (pointsWord C ((encircling true g x).whiskerLeft P :
        WeightDiagram _ _).slices),
      isPath_word C B (isPath_pointsWord C hpts
        ((encircling true g x).whiskerLeft P : WeightDiagram _ _).isPath)⟩ :
      ClosedRibbonGraphDiagram (UnrolledWeightModule r))
    (by
      show IsWordPicture _ (word C B _) [] _ _
      rw [hw', hG]
      exact isWordPicture_word_encircled B hw hm hbox hlo hhi hdS)
  exact ⟨G', Relation.EqvGen.trans _ _ _ hiso hG', hdraw⟩

end Canon.JohnsonModel

end
