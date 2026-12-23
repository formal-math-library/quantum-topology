/-
Tests for the elementary moves.
-/
import Canon.Surface.LegoGraph
import Canon.Surface.LegoGraph.Witnesses.DistinguishedEdges
import Canon.Surface.LegoGraph.Witnesses.FusionKeep
import Canon.Surface.LegoGraph.Witnesses.FusionMove
import Canon.Surface.LegoGraph.Witnesses.FusionNot
import Canon.Surface.LegoGraph.Witnesses.MirrorMarking
import Canon.Surface.LegoGraph.Witnesses.NotAdjacent
import Canon.Surface.LegoGraph.Witnesses.PartlyStandard
import Canon.Surface.LegoGraph.Witnesses.SMove
import Canon.Surface.LegoGraph.Witnesses.SMoveClasses
import Canon.Surface.LegoGraph.Witnesses.SMoveEdge
import Canon.Surface.LegoGraph.Witnesses.TwistCut
import Canon.Surface.LegoGraph.Witnesses.TwistMove
import Canon.Surface.Marking.Sanity
import Canon.BordismPresentation.GenusZero.Witnesses.FusionBack
import Canon.BordismPresentation.GenusZero.Witnesses.FusionEdge
import Canon.Lemmas.BordismPresentation.GenusZero.Equivariance
import Canon.Lemmas.BordismPresentation.GenusZero.HalfTwistChart
import Canon.Lemmas.BordismPresentation.GenusZero.TwistShift
import Canon.Lemmas.BordismPresentation.LegoTests.TwistNot
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.FurtherTheory.LegoGraph.PantsTwists
import Canon.Lemmas.FurtherNotions.LegoGraph.InverseHalfTwist
import Canon.Lemmas.FurtherNotions.LegoGraph.SeamTurn
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Witnesses.Maximal

/-!
# Tests for the elementary moves

* Example: on the standard pair of pants the half twist gives a braiding move between standard
  markings of different classes, so the graph has an edge, in both directions.
* Examples: the twist about a circle parallel to the outer circle gives a twist move; on the
  standard four-holed sphere the two mirror-image markings differ by a fusion.
* The hand of the twist: the twist move about the circle parallel to the outer circle turns the
  inside of it clockwise, so that the seams turn left; counterclockwise it is no twist move.
* Example: a twist move about a cut of a marking of the one-holed torus gives a loop in the seams
  a turn which no seam had, as no twist along the boundary does.
* Non-examples: no marking is the braiding image of itself; a surface without curves has no
  fusion and no S-move; a marking with seams around both holes has no standard class.
* The hand of the braiding: on the pair of pants it takes one turn from the seam between the holes
  or none, and some braiding takes one.
* A braiding exchanges two boundary circles, so it joins no two images of the standard seams under
  homeomorphisms which fix the boundary; without curves it starts and ends at standard seams.
* Example: a one-holed torus with a standard marking and an S-move; in the torus it turns the
  class `(1, 0)` of the closed seam into the class `(0, -1)`, whichever chart, twists and
  homeomorphism give it, and some move sends the curve to `(1, 0)`.
* Example: a fusion gives an edge between vertices whose curves do not match.
* Non-example: the graph is not complete, as two standard markings of the four-holed sphere with
  one curve are not adjacent.
* In an S-move the closed seam crosses the curve in exactly one point.
* The relations of the S-move on classes: its matrix, `S² = -1` and `(ST)³ = S²`.
* The relation of the braiding and the twists on the pair of pants: `B²` and the twists about two
  boundary circles give the twist about the third.
* Non-examples: a twist about the closed seam and twice the twist about the curve are no twist
  moves; some marking of the four-holed sphere starts no fusion.
* A second fusion leads back to the class of the start.
* A fusion keeps a seam outside its piece; the standard one has mirror images as seams.
* The half twist translates the holes onto each other and fixes the outer circle; a fusion
  produces a new curve.
* The pictures of a fusion and of an S-move in numbers.
* The distinguished edges which seams do not record: every piece of a standard marking has exactly
  three choices, each from one parametrisation of the piece up to what it does to seams; every
  family of parametrisations has a seam form; the choices of one marking are one orbit of Z-moves;
  and joining with these edges, Z-moves added, is joining in the graph.
* The vertices are the source's maximal markings up to isotopy and the choice of the distinguished
  edges.
* All four moves keep the number of cuts, so the graph has no fusion in the sense of cut removal.
* The four moves are carried to moves of the same kind by every homeomorphism which fixes the
  boundary; a twist move read backwards is the inverse twist about a curve of its end; a fusion
  move read on the surface with the opposite orientation is the fusion move back.
* The braiding moves from a marking are the clockwise half twists in its standard charts.
-/

namespace Surface.LegoGraphSanity

open scoped Manifold ContDiff
open Metric Set

open PantsModel Planar MarkingSanity
open FurtherNotions.LegoGraph (IsSeamTurn chart_of_curves_eq_empty eq_or_eq_add_one isSeamTurn_seam
  isSeamTurn_halfTwist)

/-- Values of the half twist. -/
theorem halfTwist_values : halfTwist leftPoint = rightPoint ∧ halfTwist rightPoint = leftPoint ∧
    halfTwist outerPoint = outerPoint ∧ halfTwist (-3 / 2) = 1 / 2 ∧ halfTwist 3 = 3 := by
  refine ⟨halfTwist_leftPoint, halfTwist_rightPoint, halfTwist_outerPoint, ?_, ?_⟩
  · rw [halfTwist_left (by norm_num)]; norm_num
  · exact halfTwist_outer (by norm_num)

/-- The middle of the seam between the holes goes above the real axis. -/
theorem halfTwist_middle : halfTwist (-Complex.I / 2) = Complex.I / 2 := by
  have h1 : (3 / 5 : ℝ) ≤ ‖-Complex.I / 2 - 1‖ := by
    have h := Complex.abs_re_le_norm (-Complex.I / 2 - 1)
    norm_num at h
    linarith
  have h2 : (3 / 5 : ℝ) ≤ ‖-Complex.I / 2 - -1‖ := by
    have h := Complex.abs_re_le_norm (-Complex.I / 2 - -1)
    norm_num at h
    rw [sub_neg_eq_add]
    linarith
  rw [halfTwist, Function.comp_apply, Function.comp_apply, turn_of_ge (by norm_num) h1,
    turn_of_ge (by norm_num) h2, turn_pi_of_le (by simp; norm_num)]
  ring

/-- The mirror fixes the hole in the middle, exchanges the other two and keeps lowest points
lowest. -/
theorem mirror_values : mirror (-2 - Complex.I / 2) = 2 - Complex.I / 2 ∧
    mirror (-Complex.I / 2) = -Complex.I / 2 ∧ mirror fusionPoint = 1 - 2 * Complex.I ∧
    mirror (-4 * Complex.I) = -4 * Complex.I := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;>
    simp [mirror, fusionPoint, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> norm_num

/-- The standard curve of the four-holed sphere avoids the holes and the outer circle. -/
theorem fusionCurve_subset : fusionCurve ⊆ openHoledDisc 4 fourHoles := by
  intro z hz
  rw [fusionCurve, mem_sphere, dist_eq_norm, sub_neg_eq_add] at hz
  have h0 := norm_sub_le (z + 1) (1 : ℂ)
  have h1 := norm_sub_norm_le (z + 1) (-1 : ℂ)
  have h2 := norm_sub_norm_le (z + 1) (1 : ℂ)
  have h3 := norm_sub_norm_le (3 : ℂ) (z + 1)
  simp [sub_neg_eq_add] at h0 h1 h2 h3
  simp [openHoledDisc, fourHoles, dist_eq_norm]
  ring_nf at *
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [show -2 + z = -(2 - z) by ring, norm_neg]
  linarith

/-- The standard curve of the four-holed sphere goes around the holes about `-2` and `0`: it
crosses the real axis at `-3` and `1`. -/
theorem fusionCurve_values : (-3 : ℂ) ∈ fusionCurve ∧ (1 : ℂ) ∈ fusionCurve := by
  constructor <;> norm_num [fusionCurve, dist_eq_norm]

/-- The distinguished point is on the curve. -/
theorem fusionPoint_mem : fusionPoint ∈ fusionCurve := by
  rw [fusionCurve, mem_sphere, dist_eq_norm,
    show fusionPoint - -1 = -(2 * Complex.I) by rw [fusionPoint]; ring]
  simp

/-- A seam joins the lowest points of the two holes inside the curve. -/
theorem exists_seam_between : ∃ s ∈ fusionSeams, (-1 - Complex.I / 2 : ℂ) ∈ s := by
  refine ⟨segment ℝ (-2 - Complex.I / 2) (-Complex.I / 2), by simp [fusionSeams], ?_⟩
  rw [segment_eq_image_lineMap]
  exact ⟨1 / 2, by norm_num, by
    apply Complex.ext <;> simp [AffineMap.lineMap_apply_module] <;> norm_num⟩

/-- The circles of the holes pass through the lowest points which are glued. -/
theorem holeCircle_values : leftPoint ∈ holeCircle (-1) ∧ rightPoint ∈ holeCircle 1 ∧
    pantsHoles = {-1, 1} := by
  refine ⟨?_, ?_, rfl⟩ <;> rw [holeCircle, mem_sphere, dist_eq_norm]
  · rw [show leftPoint - -1 = -(Complex.I / 2) by rw [leftPoint]; ring]
    simp
  · rw [show rightPoint - 1 = -(Complex.I / 2) by rw [rightPoint]; ring]
    simp

/-- The longitude runs from the left hole to the right one, below the origin. -/
theorem longitude_values :
    leftPoint ∈ longitude ∧ rightPoint ∈ longitude ∧ (-Complex.I / 2 : ℂ) ∈ longitude := by
  refine ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _, ?_⟩
  rw [longitude, segment_eq_image_lineMap]
  exact ⟨1 / 2, by norm_num, by
    apply Complex.ext <;>
      simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint] <;> norm_num⟩

/-- A braiding move leads from the braided marking back to the standard one. -/
theorem isBraidingMove_braided : braidedMarking.IsBraidingMove standardMarking := by
  have hs := seamsIn_lift Planar.isPantsSeams_standardSeams
  refine ⟨lift, ⟨isPieceChart_lift, hs⟩, rfl, rfl, ?_⟩
  rw [show standardMarking.seams = (fun s => lift '' s) '' Planar.standardSeams from rfl, hs,
    sdiff_self, empty_union, show braidedMarking.seams = (fun s => lift '' s) ''
      ((fun s => Planar.halfTwist '' s) '' Planar.standardSeams) from rfl, image_image]

/-- Example. A braiding move between two standard markings of different classes. -/
theorem exists_braidingMove : standardMarking.IsStandard ∧ braidedMarking.IsStandard ∧
    braidedMarking.IsBraidingMove standardMarking ∧
      standardMarking.toClass ≠ braidedMarking.toClass :=
  ⟨isStandard_standardMarking, isStandard_braidedMarking, isBraidingMove_braided,
    toClass_braidedMarking_ne⟩

/-- Example. The graph of the pair of pants has an edge, in both directions. -/
theorem legoGraph_adj :
    (legoGraph eSurface).Adj ⟨_, standardMarking, rfl, isStandard_standardMarking⟩
        ⟨_, braidedMarking, rfl, isStandard_braidedMarking⟩ ∧
      (legoGraph eSurface).Adj ⟨_, braidedMarking, rfl, isStandard_braidedMarking⟩
        ⟨_, standardMarking, rfl, isStandard_standardMarking⟩ := by
  have h := (SimpleGraph.fromRel_adj
    (fun a b : StandardMarkingClass eSurface => ∃ M M' : Marking eSurface,
      M.toClass = a.1 ∧ M'.toClass = b.1 ∧
        (M.IsTwistMove M' ∨ M.IsBraidingMove M' ∨ M.IsFusionMove M' ∨ M.IsSMove M'))
    ⟨_, standardMarking, rfl, isStandard_standardMarking⟩
    ⟨_, braidedMarking, rfl, isStandard_braidedMarking⟩).2
    ⟨fun e => toClass_braidedMarking_ne (congrArg Subtype.val e),
      Or.inr ⟨_, _, rfl, rfl, Or.inr (Or.inl isBraidingMove_braided)⟩⟩
  exact ⟨h, h.symm⟩

/-- Example. Some twist move, about a circle parallel to a boundary circle, starts at a marking
of the pair of pants without curves. -/
theorem exists_twistMove :
    ∃ M M' : Marking eSurface, M.curves = ∅ ∧ M'.curves = ∅ ∧ M.IsTwistMove M' := by
  obtain ⟨M', h⟩ := TwistMoveWitness.exists_isTwistMove
  refine ⟨standardMarking, M', rfl, ?_, h⟩
  obtain ⟨_, _, -, -, hc, -⟩ := h
  rw [hc]
  exact image_empty _

/-- Example. The hand of the twist move: it may turn the part of the pair of pants inside a circle
parallel to the outer circle clockwise by one turn, smoothly cut off between the radii `9/5` and
`19/10`, so that a seam crossing the circle turns left. -/
theorem exists_twistMove_turn : ∃ (M M' : Marking eSurface) (g : Pants ≃ₜ Pants),
    M.seams = (fun s => lift '' s) '' standardSeams ∧ M.IsTwistMove M' ∧
      Marking.IsImage g M M' ∧ ∀ x : Pants, (g x : ℂ) = Circle.exp (-(2 * Real.pi *
        AnnulusTwist.profile (19 - 10 * ‖(x : ℂ)‖))) * (x : ℂ) := by
  obtain ⟨g, hg, hform⟩ := TwistMoveWitness.exists_twist_turn
  have hi := BordismPresentation.isImage_imageMarking g standardMarking
  exact ⟨standardMarking, BordismPresentation.imageMarking g standardMarking, g, rfl,
    ⟨_, g, Or.inr ⟨lift '' sphere 0 2, isBoundaryCircle_lift (mem_insert _ _),
      TwistMoveWitness.coboundAnnulus_core⟩, hg, hi⟩, hi, hform⟩

/-- Non-example. No twist move leads from the standard seams to their image under the turn of the
inside counterclockwise: of the two twists about a curve the move takes one alone. -/
theorem not_isTwistMove_turn : ∀ (M M' : Marking eSurface) (g : Pants ≃ₜ Pants),
    M.seams = (fun s => lift '' s) '' standardSeams → Marking.IsImage g M M' →
      (∀ x : Pants, (g x : ℂ) = Circle.exp (2 * Real.pi *
        AnnulusTwist.profile (19 - 10 * ‖(x : ℂ)‖)) * (x : ℂ)) → ¬ M.IsTwistMove M' := by
  rintro M M' g hM hg hform ⟨c, h, -, ht, hh⟩
  open BordismPresentation.TwistShift in
    obtain ⟨hf, hv⟩ := isShift_of_turn (g := g⁻¹) fun x => by
      have e := hform (g.symm x)
      rw [Homeomorph.apply_symm_apply] at e
      have hn := congrArg norm e
      rw [norm_mul, Circle.norm_coe, one_mul] at hn
      change ((g.symm x : Pants) : ℂ) = _
      rw [hn, e, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, hn.symm]
      simp [hn]
    obtain ⟨v, hv'⟩ := exists_isShift h.2.2.1
    have hgf : g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) := inv_inv g ▸ inv_mem hf
    have hgv : IsShift g (2 * Real.pi) := by
      have := hv.inv hf
      rwa [inv_inv, neg_neg] at this
    have e := shift_eq_of_images hgf h.2.2.1 (by rw [← hM, ← hg.2.2, hh.2.2]) hgv hv'
    linarith [nonpos_of_isLeftDehnTwist ht hv', Real.pi_pos]

/-- Example. The twist may be about a cut: on the one-holed torus some twist move gives a loop in
the seams a turn along the first circle, from a marking none of whose seams has one. -/
theorem exists_twistMove_cut :
    ∃ M M' : Marking BordismPresentation.OneHoledTorus.eSurface, M.IsTwistMove M' ∧
      (∀ A ∈ M.seams, ∀ δ : C(Circle, BordismPresentation.OneHoledTorus.Body), range δ ⊆ A →
        BordismPresentation.OneHoledTorus.turns δ = 0) ∧
      ∃ A ∈ M'.seams, ∃ δ : C(Circle, BordismPresentation.OneHoledTorus.Body), range δ ⊆ A ∧
        BordismPresentation.OneHoledTorus.turns δ ≠ 0 :=
  TwistCutWitness.exists_isTwistMove

/-- Example. A braiding of the pair of pants changes the isotopy class. -/
theorem exists_braiding_changes_class :
    ∃ M M' : Marking eSurface, M.IsBraidingMove M' ∧ M.toClass ≠ M'.toClass :=
  ⟨_, _, isBraidingMove_braided, toClass_braidedMarking_ne.symm⟩

/-- Example. Markings without curves are joined in the graph: fusions and S-moves, which need a
curve, are not its only edges. -/
theorem exists_adj_of_no_curves : ∃ (a b : StandardMarkingClass eSurface) (M N : Marking eSurface),
    M.toClass = a.1 ∧ M.curves = ∅ ∧ N.toClass = b.1 ∧ N.curves = ∅ ∧
      (legoGraph eSurface).Adj a b :=
  ⟨_, _, standardMarking, braidedMarking, rfl, rfl, rfl, rfl, legoGraph_adj.1⟩

/-- Non-example. The class of some marking of the pair of pants is no standard class: the seams
of that marking go around both holes. -/
theorem exists_marking_notMem_standardMarkingClass :
    ∃ M : Marking eSurface, ∀ a : StandardMarkingClass eSurface, a.toMarkingClass ≠ M.toClass := by
  refine ⟨marking _ Planar.isPantsSeams_encirclingSeams, fun a e => ?_⟩
  obtain ⟨N, hN, hstd⟩ := a.2
  exact encircling_ne_isStandard (hN.trans e) hstd

/-- Example. On the standard four-holed sphere a fusion leads from the marking with curve
`|z + 1| = 2` to its mirror image, with curve `|z - 1| = 2`. -/
theorem exists_fusionMove : ∃ M M' : Marking FusionWitness.eSurface, M.IsFusionMove M' ∧
    M.curves = {FusionWitness.lift '' fusionCurve} ∧
      M'.curves = {FusionWitness.lift '' (mirror '' fusionCurve)} :=
  ⟨_, _, FusionWitness.isFusionMove, rfl, rfl⟩

/-- Non-example. The graph is not complete, and an edge is no arbitrary change of seams: two
different vertices of some surface have the same curves and are not adjacent. -/
theorem exists_not_adjacent : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S)
    (X : ESurface (𝓡∂ 2) S) (a b : StandardMarkingClass X) (M N : Marking X),
    M.toClass = a.toMarkingClass ∧ N.toClass = b.toMarkingClass ∧ M.curves = N.curves ∧
      a ≠ b ∧ ¬ (legoGraph X).Adj a b := by
  obtain ⟨a, b, h⟩ := NotAdjacentWitness.exists_not_adj
  exact ⟨_, _, _, _, inferInstance, _, a, b, h⟩

/-- Example. A fusion exchanges one curve for another: some fusion of a surface keeps the number
of curves. -/
theorem exists_fusion_keeps_count : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (X : ESurface (𝓡∂ 2) S) (M M' : Marking X),
    M.IsFusionMove M' ∧ M'.curves.ncard = M.curves.ncard := by
  obtain ⟨M, M', h, hM, hM'⟩ := exists_fusionMove
  exact ⟨_, _, _, _, _, M, M', h, by rw [hM, hM', ncard_singleton, ncard_singleton]⟩

/-- Example. A fusion gives an edge: on some surface two adjacent vertices have curves which no
homeomorphism fixing the boundary matches, so no twist, braiding or S-move gives this edge. -/
theorem exists_adj_changing_curves : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S)
    (X : ESurface (𝓡∂ 2) S) (a b : StandardMarkingClass X) (M N : Marking X),
    M.toClass = a.toMarkingClass ∧ N.toClass = b.toMarkingClass ∧
      (∀ k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary S), (fun c => k '' c) '' M.curves ≠ N.curves) ∧
        (legoGraph X).Adj a b := by
  obtain ⟨M, N, hM, hN, h, hne, hk⟩ := BordismPresentation.FusionEdge.exists_fusion_changing_curves
  exact ⟨_, _, _, _, inferInstance, _, ⟨_, M, rfl, hM⟩, ⟨_, N, rfl, hN⟩, M, N, rfl, rfl, hk,
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hne (congrArg Subtype.val e),
      Or.inl ⟨M, N, rfl, rfl, Or.inr (Or.inr (Or.inl h))⟩⟩⟩

/-- Example. The standard marking of the one-holed torus in the torus, with the curve `u = -1`,
has an S-move, by a homeomorphism which takes the class `(0, 1)` of the curve to `(1, 0)`. -/
theorem exists_sMove :
    ∃ (M' : Marking BordismPresentation.OneHoledTorus.eSurface)
      (g : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation
        (∅ : Set BordismPresentation.OneHoledTorus.Body)),
      BordismPresentation.OneHoledTorus.marking.IsStandard ∧
        BordismPresentation.OneHoledTorus.marking.IsSMove M' ∧
        Marking.IsImage
          (g : BordismPresentation.OneHoledTorus.Body ≃ₜ BordismPresentation.OneHoledTorus.Body)
          BordismPresentation.OneHoledTorus.marking M' ∧
        BordismPresentation.OneHoledTorus.torusClass
          (((g : BordismPresentation.OneHoledTorus.Body ≃ₜ BordismPresentation.OneHoledTorus.Body) :
            C(BordismPresentation.OneHoledTorus.Body, BordismPresentation.OneHoledTorus.Body)).comp
            ⟨BordismPresentation.OneHoledTorus.curveLoop,
              BordismPresentation.OneHoledTorus.isEmbedding_curveLoop.continuous⟩) = ![1, 0] := by
  obtain ⟨M', g, h, hi, -, hc⟩ := SMoveWitness.exists_isSMove
  exact ⟨M', g, SMoveWitness.isStandard_oneHoledTorus.1, h, hi, hc⟩

/-- The direction of an S-move. Every homeomorphism carrying the standard marking of the
one-holed torus to the end of an S-move takes the class `(1, 0)` of the seam between the two
sides of the curve to minus the class `(0, 1)` of the curve, and the curve to a class `(a, 0)`.  The
first circle, crossing the curve, and the second, along it, are a positive basis. -/
theorem sMove_classes :
    ∀ M' : Marking BordismPresentation.OneHoledTorus.eSurface,
      BordismPresentation.OneHoledTorus.marking.IsSMove M' →
      ∀ g : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation
        (∅ : Set BordismPresentation.OneHoledTorus.Body),
      Marking.IsImage
          (g : BordismPresentation.OneHoledTorus.Body ≃ₜ BordismPresentation.OneHoledTorus.Body)
          BordismPresentation.OneHoledTorus.marking M' →
        BordismPresentation.OneHoledTorus.torusClass
          (((g : BordismPresentation.OneHoledTorus.Body ≃ₜ BordismPresentation.OneHoledTorus.Body) :
            C(BordismPresentation.OneHoledTorus.Body, BordismPresentation.OneHoledTorus.Body)).comp
            ⟨BordismPresentation.OneHoledTorus.seamLoop,
              BordismPresentation.OneHoledTorus.isEmbedding_seamLoop.continuous⟩) = ![0, -1] ∧
        BordismPresentation.OneHoledTorus.torusClass
          (((g : BordismPresentation.OneHoledTorus.Body ≃ₜ BordismPresentation.OneHoledTorus.Body) :
            C(BordismPresentation.OneHoledTorus.Body, BordismPresentation.OneHoledTorus.Body)).comp
            ⟨BordismPresentation.OneHoledTorus.curveLoop,
              BordismPresentation.OneHoledTorus.isEmbedding_curveLoop.continuous⟩) 1 = 0 :=
  fun _ hM g hg => ⟨by
    rw [SMoveWitness.torusClass_of_isSMove hM g hg,
      BordismPresentation.OneHoledTorus.torusClass_seamLoop]
    simp, by
    rw [SMoveWitness.torusClass_of_isSMove hM g hg,
      BordismPresentation.OneHoledTorus.torusClass_curveLoop]
    simp⟩

/-- The matrix of an S-move: every homeomorphism giving it turns the class `(a, b)` to `(b, -a)`,
the matrix `(0 1; -1 0)`. -/
theorem sMove_matrix {M : Marking BordismPresentation.OneHoledTorus.eSurface}
    (h : BordismPresentation.OneHoledTorus.marking.IsSMove M)
    {g : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation
      (∅ : Set BordismPresentation.OneHoledTorus.Body)}
    (hg : Marking.IsImage
      (g : BordismPresentation.OneHoledTorus.Body ≃ₜ BordismPresentation.OneHoledTorus.Body)
      BordismPresentation.OneHoledTorus.marking M)
    (γ : C(Circle, BordismPresentation.OneHoledTorus.Body)) :
    BordismPresentation.OneHoledTorus.torusClass
        (((g : BordismPresentation.OneHoledTorus.Body ≃ₜ BordismPresentation.OneHoledTorus.Body) :
          C(BordismPresentation.OneHoledTorus.Body,
            BordismPresentation.OneHoledTorus.Body)).comp γ) =
      ![BordismPresentation.OneHoledTorus.torusClass γ 1,
        -BordismPresentation.OneHoledTorus.torusClass γ 0] :=
  SMoveWitness.torusClass_of_isSMove h g hg γ

section Relations

open BordismPresentation BordismPresentation.OneHoledTorus

variable {M M' : Marking OneHoledTorus.eSurface}
  {g k t : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)}

/-- The relation `(ST)³ = S²` on classes, `T` the twist of the twist move about the curve: with
the twists of an S-move of the other hand it fails. -/
theorem sMove_twist_cube (h : OneHoledTorus.marking.IsSMove M)
    (hg : Marking.IsImage (X := OneHoledTorus.eSurface) (g : Body ≃ₜ Body) OneHoledTorus.marking M)
    (ht : IsLeftDehnTwist OneHoledTorus.eSurface.orientation OneHoledTorus.curve (HomeoMod.mk t))
    (γ : C(Circle, Body)) :
    torusClass (((((g * t) ^ 3 : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) :
        Body ≃ₜ Body) : C(Body, Body)).comp γ) =
      torusClass ((((g * g : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) :
        Body ≃ₜ Body) : C(Body, Body)).comp γ) :=
  torusClass_quarterTurn_twist_cube (sMove_matrix h hg) ht γ

/-- Two S-moves in succession act on classes as `-1`, as `S² = Z⁻¹B` does. -/
theorem sMove_twice (h : OneHoledTorus.marking.IsSMove M) (h' : M.IsSMove M')
    (hg : Marking.IsImage (X := OneHoledTorus.eSurface) (g : Body ≃ₜ Body) OneHoledTorus.marking M)
    (hk : Marking.IsImage (X := OneHoledTorus.eSurface) (k : Body ≃ₜ Body) OneHoledTorus.marking M')
    (γ : C(Circle, Body)) :
    torusClass (((k : Body ≃ₜ Body) : C(Body, Body)).comp γ) = -torusClass γ := by
  have h₂ : OneHoledTorus.marking.IsSMove (imageMarking (X := OneHoledTorus.eSurface) g⁻¹ M') := by
    have := Markings.isSMove_imageMarking g⁻¹ h'
    rwa [eq_imageMarking (X := OneHoledTorus.eSurface) g hg, ← imageMarking_mul, inv_mul_cancel,
      imageMarking_one] at this
  have hk₂ : Marking.IsImage (X := OneHoledTorus.eSurface)
      ((g⁻¹ * k : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body)
      OneHoledTorus.marking (imageMarking (X := OneHoledTorus.eSurface) g⁻¹ M') := by
    simpa using hk.trans (isImage_imageMarking (X := OneHoledTorus.eSurface) g⁻¹ M')
  rw [show ((k : Body ≃ₜ Body) : C(Body, Body)).comp γ = ((g : Body ≃ₜ Body) : C(Body, Body)).comp
      ((((g⁻¹ * k : homeoGroup OneHoledTorus.eSurface.orientation (∅ : Set Body)) : Body ≃ₜ Body) :
        C(Body, Body)).comp γ) from ContinuousMap.ext fun z =>
      ((g : Body ≃ₜ Body).apply_symm_apply ((k : Body ≃ₜ Body) (γ z))).symm,
    sMove_matrix h hg, sMove_matrix h₂ hk₂]
  ext i
  fin_cases i <;> simp

end Relations

/-- Non-example. The twist about the closed seam, which crosses the curve of the marking, is no
twist move. -/
theorem not_isTwistMove_seam :
    ∀ (t : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation
        (∅ : Set BordismPresentation.OneHoledTorus.Body))
      (M' : Marking BordismPresentation.OneHoledTorus.eSurface),
      IsLeftDehnTwist BordismPresentation.OneHoledTorus.eSurface.orientation
          BordismPresentation.OneHoledTorus.seam (HomeoMod.mk t) →
        Marking.IsImage
          (t : BordismPresentation.OneHoledTorus.Body ≃ₜ BordismPresentation.OneHoledTorus.Body)
          BordismPresentation.OneHoledTorus.marking M' →
        ¬ BordismPresentation.OneHoledTorus.marking.IsTwistMove M' :=
  fun _ _ ht hi => TwistNotWitness.not_isTwistMove_seam ht hi

/-- Non-example. Twice the twist about the curve of the marking is no twist move. -/
theorem not_isTwistMove_twice :
    ∀ (t : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation
        (∅ : Set BordismPresentation.OneHoledTorus.Body))
      (M' : Marking BordismPresentation.OneHoledTorus.eSurface),
      IsLeftDehnTwist BordismPresentation.OneHoledTorus.eSurface.orientation
          BordismPresentation.OneHoledTorus.curve (HomeoMod.mk t) →
        Marking.IsImage ((t * t : homeoGroup BordismPresentation.OneHoledTorus.eSurface.orientation
            (∅ : Set BordismPresentation.OneHoledTorus.Body)) :
          BordismPresentation.OneHoledTorus.Body ≃ₜ BordismPresentation.OneHoledTorus.Body)
          BordismPresentation.OneHoledTorus.marking M' →
        ¬ BordismPresentation.OneHoledTorus.marking.IsTwistMove M' :=
  fun _ _ ht hi => TwistNotWitness.not_isTwistMove_twice ht hi

/-- Non-example. A fusion needs the standard seams in its four-holed sphere: from some marking
with the standard curve and point none starts. -/
theorem exists_not_isFusionMove : ∃ M : Marking FusionWitness.eSurface,
    M.curves = FusionWitness.fusionMarking.curves ∧ M.points = FusionWitness.fusionMarking.points ∧
      ∀ M' : Marking FusionWitness.eSurface, ¬ M.IsFusionMove M' :=
  FusionNotWitness.exists_not_isFusionMove

/-- Example. The seams of the standard fusion: those of the end are the mirror images of those of
the start, as are the curve and its point. -/
theorem fusionMove_pictures : ∃ M M' : Marking FusionWitness.eSurface, M.IsFusionMove M' ∧
    M.points = {FusionWitness.lift fusionPoint} ∧
    M'.points = {FusionWitness.lift (mirror fusionPoint)} ∧
    M.seams = (fun s => FusionWitness.lift '' s) '' fusionSeams ∧
      M'.seams = (fun s => FusionWitness.lift '' (mirror '' s)) '' fusionSeams :=
  ⟨_, _, FusionWitness.isFusionMove, rfl, rfl, FusionWitness.fusionMarking_seams,
    FusionWitness.mirrorMarking_seams⟩

/-- Example. The picture of a fusion in numbers. The curve of the start crosses the real axis at
`-3` and `1`, so it goes around the holes about `-2` and `0`; it holds its distinguished point, and
one seam joins the lowest points of these holes. -/
theorem exists_fusion_values : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (X : ESurface (𝓡∂ 2) S) (M M' : Marking X) (φ : ℂ → S), M.IsFusionMove M' ∧
      M.curves = {φ '' fusionCurve} ∧ M.seams = (fun s => φ '' s) '' fusionSeams ∧
        {-3, 1, fusionPoint} ⊆ fusionCurve ∧ ∃ s ∈ fusionSeams, (-1 - Complex.I / 2 : ℂ) ∈ s :=
  ⟨_, _, _, _, _, _, _, _, FusionWitness.isFusionMove, rfl, FusionWitness.fusionMarking_seams,
    by rintro _ (rfl | rfl | rfl)
       exacts [fusionCurve_values.1, fusionCurve_values.2, fusionPoint_mem], exists_seam_between⟩

/-- Example. A fusion inside a larger surface keeps what lies outside: on some surface with more
curves a seam stays, off the two exchanged curves. -/
theorem exists_fusion_keeps_seam : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (X : ESurface (𝓡∂ 2) S) (M M' : Marking X), M.IsFusionMove M' ∧ 1 < M.curves.ncard ∧
      ∃ A ∈ M.seams, A ∈ M'.seams ∧
        ∀ C, (C ∈ M.curves ∧ C ∉ M'.curves ∨ C ∈ M'.curves ∧ C ∉ M.curves) → Disjoint A C := by
  obtain ⟨M, M', h⟩ := FusionKeepWitness.exists_isFusionMove_keeps_seam
  exact ⟨_, _, _, _, _, M, M', h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S}

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- In a chart, a point of the interior and another point of the model with the same image are
equal. -/
theorem eq_of_image_eq {D : Set (Set S)} {V : Set S} {φ : ℂ → S}
    (hφ : IsPieceChart X D V 2 pantsHoles φ) {z w : ℂ}
    (hz : z ∈ openHoledDisc 2 pantsHoles) (hw : w ∈ pants.carrier) (h : φ z = φ w) : z = w := by
  obtain ⟨-, hinj, ⟨x, -, hU⟩, -, hcirc, -⟩ := hφ
  by_cases hwi : w ∈ pants.inner
  · exact hinj hz (inner_eq ▸ hwi) h
  · exfalso
    obtain ⟨k, hk⟩ := pants.mem_sdiff_inner.1 ⟨hw, hwi⟩
    have hC : sphere (pants.centre k) (pants.radius k) ∈ circles 2 pantsHoles :=
      circles_eq ▸ mem_range_self k
    have hmem : φ z ∈ (I.boundary S ∪ ⋃₀ D)ᶜ :=
      connectedComponentIn_subset _ _ (hU ▸ mem_image_of_mem φ hz)
    refine hmem ?_
    rw [h]
    rcases (hcirc _ hC).2 with hD | ⟨y, -, hy⟩
    · exact Or.inr (mem_sUnion_of_mem (mem_image_of_mem φ hk) hD)
    · exact Or.inl (connectedComponentIn_subset _ _ (hy ▸ mem_image_of_mem φ hk))

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Non-example. No marking is the braiding image of itself: the new seam between the two
exchanged circles passes on the other side. -/
theorem not_isBraidingMove_self (M : Marking X) : ¬ M.IsBraidingMove M := by
  rintro ⟨φ, ⟨hφ, hs⟩, -, -, hseams⟩
  set z : ℂ := Complex.I / 2 with hzdef
  have hz : z ∈ openHoledDisc 2 pantsHoles := by
    rw [hzdef, mem_openHoledDisc_pants]
    refine ⟨by simp; norm_num, ?_, ?_⟩
    · have h := Complex.abs_re_le_norm (Complex.I / 2 + 1)
      norm_num at h
      linarith
    · have h := Complex.abs_re_le_norm (Complex.I / 2 - 1)
      norm_num at h
      linarith
  have hseg : segment ℝ leftPoint rightPoint ∈ standardSeams := by simp [standardSeams]
  have hmid : -Complex.I / 2 ∈ segment ℝ leftPoint rightPoint := by
    rw [segment_eq_image_lineMap]
    refine ⟨1 / 2, by norm_num, ?_⟩
    apply Complex.ext <;>
      simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint] <;> norm_num
  have hmem : φ '' (halfTwist '' segment ℝ leftPoint rightPoint) ∈
      seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles) := by
    refine ⟨?_, φ z, mem_image_of_mem _ ⟨_, hmid, halfTwist_middle⟩, mem_image_of_mem _ hz⟩
    rw [hseams]
    exact Or.inr (mem_image_of_mem (fun s => φ '' (halfTwist '' s)) hseg)
  rw [hs] at hmem
  obtain ⟨s, hs', he⟩ := hmem
  obtain ⟨w, hw, hwe⟩ : φ z ∈ φ '' s := by
    beta_reduce at he
    rw [he]
    exact mem_image_of_mem _ ⟨_, hmid, halfTwist_middle⟩
  have hzw := eq_of_image_eq hφ hz ((seams_subset isPantsSeams_standardSeams hs').1 hw) hwe.symm
  subst hzw
  simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs'
  rcases hs' with rfl | rfl | rfl <;>
  · rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, ⟨h0, h1⟩, ht⟩ := hw
    have := congrArg Complex.im ht
    simp [hzdef, AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at this
    nlinarith

/-- Non-example. Without curves there is neither fusion nor S-move. -/
theorem no_move_of_curves_empty {M M' : Marking X} (h : M.curves = ∅) :
    ¬ M.IsFusionMove M' ∧ ¬ M.IsSMove M' := by
  constructor <;> rintro ⟨c, hc, -⟩ <;> simp [h] at hc

/-- A twist move and an S-move carry the marking by a homeomorphism, so they keep the number of
curves. -/
theorem ncard_curves_of_twist_or_sMove {M M' : Marking X}
    (h : M.IsTwistMove M' ∨ M.IsSMove M') : M'.curves.ncard = M.curves.ncard := by
  have key : ∀ (g : S ≃ₜ S), Marking.IsImage g M M' → M'.curves.ncard = M.curves.ncard :=
    fun g hg => by
      rw [hg.1, Set.ncard_image_of_injective _ (Set.image_injective.2 g.injective)]
  rcases h with ⟨_, g, -, -, hg⟩ | ⟨_, -, _, -, -, _, _, g, -, -, -, hg⟩
  · exact key _ hg
  · exact key _ hg.symm

/-- Non-example. A marking is no twist image of one with more curves. -/
theorem not_isTwistMove_of_ncard_ne {M M' : Marking X} (h : M'.curves.ncard ≠ M.curves.ncard) :
    ¬ M.IsTwistMove M' :=
  fun hm => h (ncard_curves_of_twist_or_sMove (Or.inl hm))

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- In the data of an S-move the seam between the two holes closes up at the point of the curve
`c` and crosses it only there: the two twists are about curves which meet once. -/
theorem sMove_crosses_once {M : Marking X} {c : Set S} (hc : c ∈ M.curves) {φ : ℂ → S}
    (hφ : M.IsStandardChart φ) (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = c) :
    φ leftPoint = φ rightPoint ∧ φ '' longitude ∩ c = {φ leftPoint} := by
  obtain ⟨⟨-, -, ⟨x, -, hU⟩, -, -, hv⟩, -⟩ := hφ
  have hlr : φ leftPoint ∈ c ∧ φ rightPoint ∈ c :=
    ⟨(hh (-1) (by simp [pantsHoles])).subset (mem_image_of_mem _ holeCircle_values.1),
      (hh 1 (by simp [pantsHoles])).subset (mem_image_of_mem _ holeCircle_values.2.1)⟩
  have hpt : ∀ z ∈ vertices 2 pantsHoles, φ z ∈ c → φ z ∈ M.points := fun z hz hzc =>
    (hv hz).resolve_right fun hm =>
      disjoint_left.1 (M.disjoint_boundary c hc) hzc (X.markedPoints_subset hm)
  obtain ⟨p, -, huniq⟩ := M.existsUnique_point c hc
  have he : φ leftPoint = φ rightPoint :=
    (huniq _ ⟨hpt _ (by simp [vertices_eq]) hlr.1, hlr.1⟩).trans
      (huniq _ ⟨hpt _ (by simp [vertices_eq]) hlr.2, hlr.2⟩).symm
  refine ⟨he, subset_antisymm ?_ (singleton_subset_iff.2
    ⟨mem_image_of_mem _ (left_mem_segment ℝ _ _), hlr.1⟩)⟩
  rintro _ ⟨⟨z, hz, rfl⟩, hzc⟩
  obtain ⟨γ, -, hr, h0, h1, hi⟩ := isPantsArc_leftRight
  obtain ⟨t, rfl⟩ : z ∈ range γ := hr.symm ▸ hz
  by_cases ht0 : t = 0
  · rw [mem_singleton_iff, ht0, h0]
  by_cases ht1 : t = 1
  · rw [mem_singleton_iff, ht1, h1, he]
  · exact absurd (Or.inr (mem_sUnion_of_mem hzc hc))
      (connectedComponentIn_subset _ _ (hU ▸ mem_image_of_mem φ (hi t ht0 ht1)))

/-- Example. The picture of an S-move. The circles of both holes lie over one curve of the start,
the seam between the holes meets each of them in its lowest point alone, and the two are glued. -/
theorem exists_sMove_values : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S)
    (X : ESurface (𝓡∂ 2) S) (M M' : Marking X) (φ : ℂ → S), M.IsSMove M' ∧ M.IsStandardChart φ ∧
      φ '' holeCircle (-1) ∈ M.curves ∧ φ '' holeCircle 1 = φ '' holeCircle (-1) ∧
        longitude ∩ holeCircle (-1) = {leftPoint} ∧ longitude ∩ holeCircle 1 = {rightPoint} ∧
          φ leftPoint = φ rightPoint := by
  obtain ⟨M', -, -, h, -⟩ := exists_sMove
  have h' := h
  obtain ⟨c, hc, φ, hφ, hh, -⟩ := h'
  have hl := hh (-1) (by simp [pantsHoles])
  have key : ∀ z ∈ longitude, ∃ t : ℝ, z = t - Complex.I / 2 := fun z hz => by
    rw [longitude, segment_eq_image_lineMap] at hz
    obtain ⟨t, -, rfl⟩ := hz
    refine ⟨2 * t - 1, ?_⟩
    apply Complex.ext <;> simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint] <;> ring
  have hit : ∀ a t : ℝ, (t - Complex.I / 2 : ℂ) ∈ holeCircle a → t = a := fun a t ht => by
    rw [holeCircle, mem_sphere, dist_eq_norm] at ht
    have := congrArg (· ^ 2) ht
    simp [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  refine ⟨_, _, _, _, inferInstance, _, _, M', φ, h, hφ, hl ▸ hc,
    (hh 1 (by simp [pantsHoles])).trans hl.symm, ?_, ?_, (sMove_crosses_once hc hφ hh).1⟩
  · refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨longitude_values.1, holeCircle_values.1⟩)
    rintro z ⟨hz, hz'⟩
    obtain ⟨t, rfl⟩ := key z hz
    have := hit (-1) t (by simpa using hz')
    simp [this, leftPoint]
  · refine subset_antisymm ?_ (singleton_subset_iff.2
      ⟨longitude_values.2.1, holeCircle_values.2.1⟩)
    rintro z ⟨hz, hz'⟩
    obtain ⟨t, rfl⟩ := key z hz
    have := hit 1 t (by simpa using hz')
    simp [this, rightPoint]

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A fusion produces a curve which the marking did not have. -/
theorem exists_new_curve_of_isFusionMove {M M' : Marking X} (h : M.IsFusionMove M') :
    ∃ c' ∈ M'.curves, c' ∉ M.curves := by
  obtain ⟨c, hc, φ, ⟨-, hinj, ⟨x, -, hU⟩, -, -, -⟩, himg, -, -, hM', -, -⟩ := h
  refine ⟨φ '' (mirror '' fusionCurve), hM' ▸ mem_insert _ _, fun hmem => ?_⟩
  have hp : mirror fusionPoint ∈ openHoledDisc 4 fourHoles := by
    have e : ∀ (w : ℂ) (r : ℝ), r ^ 2 < w.re * w.re + w.im * w.im → r < ‖w‖ := fun w r hw => by
      rw [← Complex.normSq_apply, ← Complex.sq_norm] at hw
      nlinarith [norm_nonneg w]
    have e' : ‖(1 : ℂ) - 2 * Complex.I‖ < 4 := by
      have h := Complex.norm_le_abs_re_add_abs_im (1 - 2 * Complex.I)
      norm_num at h
      linarith
    rw [mirror_values.2.2.1]
    simp [openHoledDisc, fourHoles, dist_eq_norm]
    refine ⟨e', ?_, ?_, ?_⟩ <;> apply e <;> norm_num
  have hq : φ (mirror fusionPoint) ∈ φ '' (mirror '' fusionCurve) :=
    mem_image_of_mem _ (mem_image_of_mem _ (by simp [fusionCurve, fusionPoint, sub_eq_add_neg]))
  by_cases hcc : φ '' (mirror '' fusionCurve) = c
  · rw [hcc, ← himg] at hq
    obtain ⟨w, hw, hwe⟩ := hq
    have := hinj (fusionCurve_subset hw) hp hwe
    rw [this, fusionCurve, mem_sphere, dist_eq_norm, mirror_values.2.2.1] at hw
    have e := congrArg (· ^ 2) hw
    norm_num [Complex.sq_norm, Complex.normSq_apply] at e
  · have hin : φ (mirror fusionPoint) ∈ (I.boundary S ∪ ⋃₀ (M.curves \ {c}))ᶜ :=
      connectedComponentIn_subset _ _ (hU ▸ mem_image_of_mem φ hp)
    exact hin (Or.inr (mem_sUnion_of_mem hq ⟨hmem, hcc⟩))

omit [T2Space S] in
/-- Invariance. A homeomorphism fixing the boundary carries a braiding move to a braiding move
and a fusion move to a fusion move. -/
theorem braiding_fusion_invariant (g : homeoGroup X.orientation (∅ : Set S))
    {M M' N N' : Marking X} (hM : Marking.IsImage (g : S ≃ₜ S) M N)
    (hM' : Marking.IsImage (g : S ≃ₜ S) M' N') :
    (M.IsBraidingMove M' → N.IsBraidingMove N') ∧ (M.IsFusionMove M' → N.IsFusionMove N') := by
  rw [BordismPresentation.eq_imageMarking g hM, BordismPresentation.eq_imageMarking g hM']
  exact ⟨BordismPresentation.isBraidingMove_imageMarking g,
    BordismPresentation.isFusionMove_imageMarking g⟩

/-- Invariance. A homeomorphism fixing the boundary carries a twist move to a twist move. -/
theorem twist_invariant (g : homeoGroup X.orientation (∅ : Set S)) {M M' N N' : Marking X}
    (hM : Marking.IsImage (g : S ≃ₜ S) M N) (hM' : Marking.IsImage (g : S ≃ₜ S) M' N')
    (h : M.IsTwistMove M') : N.IsTwistMove N' := by
  rw [BordismPresentation.eq_imageMarking g hM, BordismPresentation.eq_imageMarking g hM']
  exact BordismPresentation.isTwistMove_imageMarking g h

/-- Invariance. A homeomorphism fixing the boundary carries an S-move to an S-move. -/
theorem sMove_invariant (g : homeoGroup X.orientation (∅ : Set S)) {M M' N N' : Marking X}
    (hM : Marking.IsImage (g : S ≃ₜ S) M N) (hM' : Marking.IsImage (g : S ≃ₜ S) M' N')
    (h : M.IsSMove M') : N.IsSMove N' := by
  have conj : ∀ {c : Set S} {t : homeoGroup X.orientation (∅ : Set S)},
      IsLeftDehnTwist X.orientation c (HomeoMod.mk t) →
        IsLeftDehnTwist X.orientation ((g : S ≃ₜ S) '' c) (HomeoMod.mk (g * t * g⁻¹)) := by
    rintro c t ⟨k, f, f', c₀, he, hf, hc₀, ht⟩
    refine ⟨g * k, f, f', c₀, he, hf, ?_, ?_⟩
    · rw [← hc₀, image_image]
      rfl
    · simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_rev, mul_assoc]
      rw [show (QuotientGroup.mk t : HomeoMod X.orientation (∅ : Set S)) = HomeoMod.mk t from rfl,
        ← ht]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_assoc]
  obtain ⟨c, hc, φ, hφ, hhole, tc, tb, t, htc, htb, ht, hi⟩ := h
  rw [BordismPresentation.eq_imageMarking g hM]
  refine ⟨(g : S ≃ₜ S) '' c, mem_image_of_mem _ hc, (g : S ≃ₜ S) ∘ φ,
    BordismPresentation.isStandardChart_comp g hφ, fun a ha => by rw [image_comp, hhole a ha],
    g * tc * g⁻¹, g * tb * g⁻¹, g * t * g⁻¹, conj htc, ?_, ?_, ?_⟩
  · rw [image_comp]
    exact conj htb
  · simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at ht ⊢
    rw [ht]
    group
  · have h2 := (hM'.symm.trans hi).trans (BordismPresentation.isImage_imageMarking g M)
    simpa [mul_assoc] using h2

/-- An S-move turns by right-handed twists: `M'` is the image of `M` under `R_c ∘ R_b ∘ R_c`, the
inverse of the product of the left-handed twists. -/
theorem isSMove_rightTwists {M M' : Marking X} (h : M.IsSMove M') :
    ∃ c ∈ M.curves, ∃ φ, M.IsStandardChart φ ∧
      (∀ a ∈ Planar.pantsHoles, φ '' Planar.holeCircle a = c) ∧
        ∃ rc rb g : homeoGroup X.orientation (∅ : Set S),
          IsLeftDehnTwist X.orientation c (HomeoMod.mk rc⁻¹) ∧
          IsLeftDehnTwist X.orientation (φ '' Planar.longitude) (HomeoMod.mk rb⁻¹) ∧
          HomeoMod.mk g = HomeoMod.mk (rc * rb * rc) ∧ Marking.IsImage (g : S ≃ₜ S) M M' := by
  obtain ⟨c, hc, φ, hφ, hh, tc, tb, t, htc, htb, ht, hi⟩ := h
  refine ⟨c, hc, φ, hφ, hh, tc⁻¹, tb⁻¹, t⁻¹, by rwa [inv_inv], by rwa [inv_inv], ?_,
    by simpa using hi.symm⟩
  simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at ht ⊢
  rw [ht]
  group

/-- A second fusion leads back: after a fusion some fusion ends in the class of the start, as the
relation `A² = 1` says. -/
theorem fusionMove_back {M M' : Marking X} (h : M.IsFusionMove M') :
    ∃ N : Marking X, M'.IsFusionMove N ∧ N.toClass = M.toClass :=
  BordismPresentation.Markings.exists_isFusionMove_back h

/-- A twist about a curve of a marking is the twist about the image curve, which is a curve of
the image. -/
theorem exists_twist_at_image {c : Set S} {t g : homeoGroup X.orientation (∅ : Set S)}
    (hgt : Commute g t) {M M' : Marking X} (hM : Marking.IsImage (g : S ≃ₜ S) M M')
    (hc : c ∈ M.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d)
    (ht : IsLeftDehnTwist X.orientation c (HomeoMod.mk t)) :
    ∃ c', (c' ∈ M'.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c' d) ∧
      IsLeftDehnTwist X.orientation c' (HomeoMod.mk t) := by
  refine ⟨(g : S ≃ₜ S) '' c, ?_, ?_⟩
  · rcases hc with hc | ⟨d, hd, hcd⟩
    · exact Or.inl (hM.1 ▸ mem_image_of_mem _ hc)
    · refine Or.inr ⟨d, hd, ?_⟩
      have h1 := CoboundAnnulus.image hcd (e := (g : S ≃ₜ S)) (g : S ≃ₜ S).isEmbedding
      rwa [BordismPresentation.image_eq_of_subset_boundary g
        (BordismPresentation.subset_boundary_of_isBoundaryCircle hd)] at h1
  · obtain ⟨k, f, f', c₀, he, hf, hc₀, htc⟩ := ht
    refine ⟨g * k, f, f', c₀, he, hf, by rw [← hc₀, image_image]; rfl, ?_⟩
    have e : (HomeoMod.mk g : HomeoMod X.orientation (∅ : Set S)) * HomeoMod.mk t =
        HomeoMod.mk t * HomeoMod.mk g := congrArg HomeoMod.mk hgt.eq
    simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_rev] at htc e ⊢
    rw [← mul_inv_eq_iff_eq_mul.2 e, ← htc]
    group

/-- The source writes the move from `m` to `t⁻¹(m)`: read from its end, a twist move is the
inverse of a left-handed twist about a curve of the end.  So both orientations of the relation
give the same undirected graph. -/
theorem isTwistMove_iff_inverse {M M' : Marking X} :
    M.IsTwistMove M' ↔ ∃ (c : Set S) (h : homeoGroup X.orientation (∅ : Set S)),
      (c ∈ M'.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d) ∧
        IsLeftDehnTwist X.orientation c (HomeoMod.mk h) ∧
          Marking.IsImage (h : S ≃ₜ S)⁻¹ M' M := by
  constructor
  · rintro ⟨c, h, hc, ht, hi⟩
    obtain ⟨c', hc', ht'⟩ := exists_twist_at_image (Commute.refl h) hi hc ht
    exact ⟨c', h, hc', ht', hi.symm⟩
  · rintro ⟨c, h, hc, ht, hi⟩
    obtain ⟨c', hc', ht'⟩ := exists_twist_at_image (g := h⁻¹) (Commute.refl h).inv_left hi hc ht
    exact ⟨c', h, hc', ht', by simpa using hi.symm⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Seams glued into a pair of pants through a symmetry of it are, seen from the other marking,
glued through the inverse symmetry. -/
theorem isStandardChart_comp_of_glued {M M' : Marking X} {b : ℂ ≃ₜ ℂ} {φ : ℂ → S}
    (hφ : M'.IsStandardChart φ)
    (hb : IsPieceChart X M'.curves (M'.points ∪ X.markedPoints) 2 pantsHoles (φ ∘ b))
    (hU : b '' openHoledDisc 2 pantsHoles = openHoledDisc 2 pantsHoles)
    (hc : M.curves = M'.curves) (hp : M.points = M'.points)
    (hs : M.seams = (M'.seams \ seamsIn M'.seams (φ '' openHoledDisc 2 pantsHoles)) ∪
      (fun s => φ '' (b '' s)) '' standardSeams) :
    M.IsStandardChart (φ ∘ b) ∧
      M'.seams = (M.seams \ seamsIn M.seams ((φ ∘ b) '' openHoledDisc 2 pantsHoles)) ∪
        (fun s => (φ ∘ b) '' (b.symm '' s)) '' standardSeams := by
  have hψU : (φ ∘ b) '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles := by
    rw [image_comp, hU]
  have hin : seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles) =
      (fun s => φ '' (b '' s)) '' standardSeams := by
    rw [hs]
    refine subset_antisymm ?_ ?_
    · rintro A ⟨hA | hA, hne⟩
      · exact absurd ⟨hA.1, hne⟩ hA.2
      · exact hA
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨Or.inr (mem_image_of_mem _ hs), ?_⟩
      obtain ⟨z, hz, hzi⟩ := (seams_subset isPantsSeams_standardSeams hs).2
      exact ⟨φ (b z), mem_image_of_mem _ (mem_image_of_mem _ hz),
        mem_image_of_mem _ (hU ▸ mem_image_of_mem b (inner_eq ▸ hzi))⟩
  have e : (fun s => (φ ∘ b) '' (b.symm '' s)) '' standardSeams =
      seamsIn M'.seams (φ '' openHoledDisc 2 pantsHoles) := by
    rw [hφ.2]
    refine image_congr fun s _ => ?_
    rw [image_comp, Homeomorph.image_symm, Homeomorph.image_preimage]
  refine ⟨⟨hc ▸ hp ▸ hb, by simp only [hψU, hin, image_comp]⟩, ?_⟩
  rw [e, hψU]
  ext A
  by_cases hA : A ∈ seamsIn M'.seams (φ '' openHoledDisc 2 pantsHoles)
  · exact ⟨fun _ => Or.inr hA, fun _ => hA.1⟩
  · refine ⟨fun h => Or.inl ⟨hs ▸ Or.inl ⟨h, hA⟩, fun hm => hA ⟨h, hm.2⟩⟩, ?_⟩
    rintro (⟨h1, h2⟩ | h)
    · rw [hin] at h2
      rw [hs] at h1
      exact (h1.resolve_right h2).1
    · exact absurd h hA

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Link. The move as the source has it, from the standard marking `φ⁻¹(m₀)` to `φ⁻¹(B(m₀))`: in a
standard chart of the start `M` the seams of one pair of pants are replaced by their image under
the inverse of the half twist, which turns the holes clockwise. -/
theorem isBraidingMove_iff {M M' : Marking X} : M.IsBraidingMove M' ↔
    ∃ ψ, M.IsStandardChart ψ ∧ M'.curves = M.curves ∧ M'.points = M.points ∧
      M'.seams = (M.seams \ seamsIn M.seams (ψ '' openHoledDisc 2 pantsHoles)) ∪
        (fun s => ψ '' (halfTwistHomeo.symm '' s)) '' standardSeams := by
  constructor
  · rintro ⟨φ, hφ, hc, hp, hs⟩
    obtain ⟨h1, h2⟩ := isStandardChart_comp_of_glued (b := halfTwistHomeo) hφ
      (BordismPresentation.ArbitrarySeams.isPieceChart_comp_halfTwist hφ.1) halfTwist_image_open
      hc hp hs
    exact ⟨_, h1, hc.symm, hp.symm, h2⟩
  · rintro ⟨ψ, hψ, hc, hp, hs⟩
    obtain ⟨h1, h2⟩ := isStandardChart_comp_of_glued (b := halfTwistHomeo.symm) hψ
      (FurtherNotions.LegoGraph.isPieceChart_comp_halfTwist_symm hψ.1)
      ((halfTwistHomeo.toEquiv.eq_image_iff_symm_image_eq _ _).1 halfTwist_image_open.symm) hc hp hs
    exact ⟨_, h1, hc.symm, hp.symm, h2⟩

/-- Property. The hand of the braiding: on the pair of pants a braiding move takes one turn from the
seam between the holes or none, and adds none.  A turn is one of the angle under which the centres
of the holes are seen along the seam, counterclockwise from the right one to the left one. -/
theorem turn_of_isBraidingMove : ∀ M M' : Marking eSurface, M.curves = ∅ → M.IsBraidingMove M' →
    ∀ A ∈ M.seams, ∀ A' ∈ M'.seams, ∀ n n' : ℤ, IsSeamTurn A n → IsSeamTurn A' n' →
      n = n' ∨ n = n' + 1 := by
  rintro M M' hM ⟨φ, hφ, hc, -, hs⟩ A hA A' hA' n n' hn hn'
  obtain ⟨hφ', e⟩ := chart_of_curves_eq_empty (hc.symm.trans hM) hφ.1
  rw [e, sdiff_self, empty_union] at hs
  obtain ⟨s, h, rfl⟩ := hs.subset hA
  obtain ⟨s', h', rfl⟩ := (e.symm.trans hφ.2).subset hA'
  exact eq_or_eq_add_one hφ' h' h hn' hn

/-- Example. Some braiding move takes one turn from the seam between the holes. -/
theorem exists_braiding_turn : ∃ M M' : Marking eSurface, M.curves = ∅ ∧ M.IsBraidingMove M' ∧
    (∃ A ∈ M.seams, IsSeamTurn A 1) ∧ ∃ A ∈ M'.seams, IsSeamTurn A 0 :=
  ⟨braidedMarking, standardMarking, rfl, isBraidingMove_braided,
    ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (.inl rfl)), isSeamTurn_halfTwist⟩,
    _, mem_image_of_mem _ (.inl rfl), isSeamTurn_seam⟩

/-- Non-example. A braiding exchanges two boundary circles, so on the pair of pants it never joins
two images of the standard seams under homeomorphisms which fix the boundary: the full turn of two
holes about each other is no braiding. -/
theorem not_isBraidingMove_of_isImage : ∀ (M₀ M M' : Marking eSurface) (k k' : Pants ≃ₜ Pants),
    M₀.curves = ∅ → M₀.seams = (fun s => lift '' s) '' standardSeams →
      k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) →
      k' ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants) →
      Marking.IsImage k M₀ M → Marking.IsImage k' M₀ M' → ¬ M.IsBraidingMove M' :=
  fun _ _ _ _ _ hc hs hk hk' h h' hb =>
    BordismPresentation.PantsMoves.not_braiding_or_fusion hc hs hk hk' h h' (Or.inl hb)

/-- Property. Without curves a braiding of the pair of pants starts and ends at standard seams, so
none starts or ends at seams which go around both holes. -/
theorem isStandard_of_isBraidingMove : ∀ M M' : Marking eSurface, M.curves = ∅ →
    M.IsBraidingMove M' → M.IsStandard ∧ M'.IsStandard := by
  intro M M' hc h
  have key : ∀ {N : Marking eSurface} {φ : ℂ → Pants}, N.curves = ∅ → N.IsStandardChart φ →
      N.IsStandard := by
    intro N φ hN hφ x hx
    refine ⟨φ, hφ, ?_⟩
    have hU := hφ.1.2.2.1
    rw [hN] at hU hx
    rw [sdiff_boundary] at hx
    rw [eq_of_isCutComponent hU]
    exact ⟨x, hx, lift_val x⟩
  obtain ⟨ψ, hψ, -⟩ := isBraidingMove_iff.1 h
  obtain ⟨φ, hφ, hc', -⟩ := h
  exact ⟨key hc hψ, key (hc'.symm.trans hc) hφ⟩

/-- Relation. The hands of the braiding and of the twist fit together: on the pair of pants two
braidings and then two twists about circles parallel to the boundary lead where one such twist
leads, as the full turn of two holes about each other is the twist about the outer circle after the
inverse twists about the two holes. -/
theorem exists_braiding_twists : ∃ M₀ M₁ M₂ N₁ N : Marking eSurface, M₀.curves = ∅ ∧
    M₀.IsBraidingMove M₁ ∧ M₁.IsBraidingMove M₂ ∧ M₂.IsTwistMove N₁ ∧ N₁.IsTwistMove N ∧
      M₀.IsTwistMove N := by
  obtain ⟨f, g, h, ⟨a, a', ha, ha', ht⟩, ⟨b, b', hb, hb', ht'⟩, ⟨c, c', hc, hc', ht''⟩, e⟩ :=
    FurtherTheory.PantsTwists.exists_twists
  have hin : seamsIn braidedMarking.seams ((lift ∘ halfTwist) '' openHoledDisc 2 pantsHoles) =
      (fun s => (lift ∘ halfTwist) '' s) '' standardSeams := by
    rw [image_comp, halfTwist_image_open]
    refine (seamsIn_lift isPantsSeams_standardSeams.halfTwist).trans ?_
    simp only [image_image, image_comp]
  have h₁ := BordismPresentation.isImage_imageMarking h standardMarking
  have h₂ := BordismPresentation.isImage_imageMarking g
    (BordismPresentation.imageMarking h standardMarking)
  refine ⟨marking _ isPantsSeams_standardSeams.halfTwist.halfTwist, braidedMarking,
    standardMarking, _, _, rfl,
    ⟨lift ∘ halfTwist, ⟨isPieceChart_lift_halfTwist, hin⟩, rfl, rfl, ?_⟩, isBraidingMove_braided,
    ⟨_, h, Or.inr ⟨_, hc, hc'⟩, ht'', h₁⟩, ⟨_, g, Or.inr ⟨_, hb, hb'⟩, ht', h₂⟩,
    ⟨_, f, Or.inr ⟨_, ha, ha'⟩, ht, ?_, ?_, ?_⟩⟩
  · rw [hin, show braidedMarking.seams =
      (fun s => (lift ∘ halfTwist) '' s) '' standardSeams from ?_, sdiff_self, empty_union]
    · simp only [marking, image_image, Function.comp_apply]
    · simp only [braidedMarking, marking, image_image, image_comp]
  · rw [h₂.1, h₁.1]
    simp [standardMarking, marking]
  · rw [h₂.2.1, h₁.2.1]
    simp [standardMarking, marking]
  · rw [h₂.2.2, h₁.2.2]
    simp only [standardMarking, marking, image_image]
    refine image_congr fun s hs => image_congr fun z hz => (e z ?_).symm
    exact (seams_subset isPantsSeams_standardSeams hs).1 hz
omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Self-duality. On the surface with the opposite orientation a fusion move is the fusion move
back: the mirror exchanges the two pictures of the move and is its own inverse. -/
theorem isFusionMove_mirror {X' : ESurface I S} (ho : X'.orientation = -X.orientation)
    (hp : X'.markedPoints = X.markedPoints) {M M' : Marking X} (h : M.IsFusionMove M') :
    ∃ N N' : Marking X', N.curves = M'.curves ∧ N.points = M'.points ∧ N.seams = M'.seams ∧
      N'.curves = M.curves ∧ N'.points = M.points ∧ N'.seams = M.seams ∧ N.IsFusionMove N' := by
  obtain ⟨N, hNc, hNp, hNs⟩ := MirrorWitness.exists_marking ho hp M'
  obtain ⟨N', hN'c, hN'p, hN's⟩ := MirrorWitness.exists_marking ho hp M
  refine ⟨N, N', hNc, hNp, hNs, hN'c, hN'p, hN's, ?_⟩
  obtain ⟨e₀, he₀, hne₀⟩ := exists_new_curve_of_isFusionMove h
  obtain ⟨c, hc, φ, hφ, himg, hpt, hin, hc', hp', hs'⟩ := h
  set U : Set ℂ := openHoledDisc 4 fourHoles with hU
  set c' : Set S := φ '' (mirror '' fusionCurve) with hc'_def
  have hmU : mirror '' U = U := MirrorWitness.mirror_image_open MirrorWitness.mirror_mem_fourHoles
  have hne : c' ∉ M.curves \ {c} := by
    rw [hc'] at he₀
    rcases he₀ with rfl | he₀
    · exact fun h => hne₀ h.1
    · exact absurd he₀.1 hne₀
  have hmem' : c' ∈ M'.curves := hc' ▸ mem_insert _ _
  have hcut : N.curves \ {c'} = M.curves \ {c} := by
    rw [hNc, hc', insert_sdiff_of_mem _ (mem_singleton _), sdiff_singleton_eq_self hne]
  have hq : φ (mirror fusionPoint) ∈ c' := mem_image_of_mem _ (mem_image_of_mem _ fusionPoint_mem)
  have hoff : ∀ p ∈ M.points \ c, p ∉ c' := by
    rintro p ⟨hp₁, hp₂⟩ hpc
    obtain ⟨e, he, hpe⟩ := M.points_subset hp₁
    have he' : e ∈ M.curves \ {c} := ⟨he, fun h => hp₂ (mem_singleton_iff.1 h ▸ hpe)⟩
    exact disjoint_left.1 (M'.pairwise_disjoint (hc' ▸ mem_insert_of_mem _ he') hmem'
      fun h => hne (h ▸ he')) hpe hpc
  have hψ : IsPieceChart X (M.curves \ {c}) (M'.points ∪ X.markedPoints) 4 fourHoles φ := by
    obtain ⟨h1, h2, h3, h4, h5, hv⟩ := hφ
    refine ⟨h1, h2, h3, h4, h5, fun z hz => ?_⟩
    rcases hv hz with hm | hm
    · refine Or.inl (hp' ▸ mem_insert_of_mem _ ⟨hm, fun hzc => ?_⟩)
      obtain ⟨C, hC, hzC⟩ : ∃ C ∈ circles 4 fourHoles, z ∈ C := by
        rcases hz with rfl | ⟨w, hw, rfl⟩
        · exact ⟨_, mem_insert _ _, by simp⟩
        · exact ⟨_, mem_insert_of_mem _ ⟨w, hw, rfl⟩, by simp⟩
      rcases (h5 C hC).2 with hD | ⟨y, -, hy⟩
      · exact disjoint_left.1 (M.pairwise_disjoint hc hD.1 fun e => hD.2 e.symm) hzc
          (mem_image_of_mem _ hzC)
      · exact disjoint_left.1 (M.disjoint_boundary c hc) hzc
          (connectedComponentIn_subset _ _ (hy ▸ mem_image_of_mem φ hzC))
    · exact Or.inr hm
  have hin' : seamsIn M'.seams (φ '' U) = (fun s => φ '' (mirror '' s)) '' fusionSeams := by
    rw [hs']
    refine subset_antisymm ?_ ?_
    · rintro A ⟨hA | hA, hne'⟩
      · exact absurd ⟨hA.1, hne'⟩ hA.2
      · exact hA
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨Or.inr (mem_image_of_mem _ hs), ?_⟩
      obtain ⟨z, hz, hzU⟩ := MirrorWitness.fusionSeams_meet hs
      exact ⟨φ (mirror z), mem_image_of_mem _ (mem_image_of_mem _ hz),
        mem_image_of_mem _ (hmU ▸ mem_image_of_mem _ hzU)⟩
  have hcompU : (φ ∘ mirror) '' U = φ '' U := by rw [image_comp, hmU]
  refine ⟨c', hNc ▸ hmem', φ ∘ mirror, ?_, image_comp φ mirror fusionCurve, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcut, hNp, hp]
    exact MirrorWitness.isPieceChart_mirror ho MirrorWitness.mirror_mem_fourHoles hψ
  · rw [hNp, hp']
    exact mem_insert _ _
  · rw [hcompU, hNs, hin']
    simp only [image_comp]
  · rw [hcut, hN'c, image_comp, FusionWitness.mirror_image_mirror, himg, insert_sdiff_singleton,
      insert_eq_of_mem hc]
  · rw [hN'p, hNp, hp', Function.comp_apply, FusionWitness.mirror_mirror]
    ext p
    constructor
    · intro hpM
      by_cases hpc : p ∈ c
      · obtain ⟨p₀, -, hu⟩ := M.existsUnique_point c hc
        exact Or.inl ((hu p ⟨hpM, hpc⟩).trans
          (hu _ ⟨hpt, himg ▸ mem_image_of_mem φ fusionPoint_mem⟩).symm)
      · exact Or.inr ⟨mem_insert_of_mem _ ⟨hpM, hpc⟩, hoff p ⟨hpM, hpc⟩⟩
    · rintro (rfl | ⟨rfl | hp₁, hp₂⟩)
      · exact hpt
      · exact absurd hq hp₂
      · exact hp₁.1
  · rw [hN's, hNs, hcompU, hin', hs']
    have e : (fun s => (φ ∘ mirror) '' (mirror '' s)) '' fusionSeams =
        seamsIn M.seams (φ '' U) := by
      rw [hin]
      simp only [image_comp, FusionWitness.mirror_image_mirror]
    rw [e, union_sdiff_right]
    ext A
    by_cases hA : A ∈ seamsIn M.seams (φ '' U)
    · exact ⟨fun _ => Or.inr hA, fun _ => hA.1⟩
    · refine ⟨fun h => Or.inl ⟨⟨h, hA⟩, fun hm => ?_⟩, ?_⟩
      · rw [← hin'] at hm
        exact hA ⟨h, hm.2⟩
      · rintro (h | h)
        · exact h.1.1
        · exact absurd h hA

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Distinguished edges. A piece of a standard marking has exactly three seams, so exactly three
choices of the edge which the seam form forgets. -/
theorem three_edge_choices {M : Marking X} {φ : ℂ → S} (hφ : M.IsStandardChart φ) :
    (seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles)).ncard = 3 := by
  rw [hφ.2, (FurtherTheory.LegoGraph.injOn_seam_image hφ.1).ncard_image, ncard_standardSeams]

omit [T2Space S] in
/-- Distinguished edges. For each seam of a piece some standard chart has its distinguished edge
opposite to it, and this fixes the images of all seams: the three parametrisations are the ones
which a Z-move permutes. -/
theorem chart_of_edge_choice {M : Marking X} {φ : ℂ → S} (hφ : M.IsStandardChart φ) {A : Set S}
    (hA : A ∈ seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles)) :
    ∃ ψ, M.IsStandardChart ψ ∧ ψ '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles ∧
      ψ '' segment ℝ rightPoint outerPoint = A ∧
      ∀ χ, M.IsStandardChart χ → χ '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles →
        χ '' segment ℝ rightPoint outerPoint = A → ∀ s ∈ standardSeams, χ '' s = ψ '' s := by
  obtain ⟨ψ, hψ, hψU, hψA⟩ := FurtherTheory.LegoGraph.exists_chart_opposite hφ hA
  exact ⟨ψ, hψ, hψU, hψA, fun χ hχ hχU hχA _ hs =>
    FurtherTheory.LegoGraph.image_seam_eq_of_opposite hψ hχ (hψU.trans hχU.symm)
      (hψA.trans hχA.symm) hs⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- From parametrisations to vertices. A cut system into trinions, with a parametrisation of each
piece by the standard trinion, gives a vertex: the class of the images of the standard seams. -/
theorem vertex_of_parametrisations {C : Set (Set S)} {V : Set S} (hfin : C.Finite)
    (hcurve : ∀ c ∈ C, IsSimpleClosedCurve c) (hdisj : C.Pairwise Disjoint)
    (hbd : ∀ c ∈ C, Disjoint c (I.boundary S)) (hV : V ⊆ ⋃₀ C)
    (huniq : ∀ c ∈ C, ∃! p, p ∈ V ∧ p ∈ c) (φ : Set S → ℂ → S)
    (hφ : ∀ P, IsCutComponent I C P → IsPieceChart X C (V ∪ X.markedPoints) 2 pantsHoles (φ P) ∧
      φ P '' openHoledDisc 2 pantsHoles = P) :
    ∃ (a : StandardMarkingClass X) (M : Marking X), M.toClass = a.toMarkingClass ∧ M.curves = C ∧
      ∀ P, IsCutComponent I C P → M.IsStandardChart (φ P) := by
  obtain ⟨M, hc, -, hM, hch⟩ :=
    FurtherTheory.LegoGraph.exists_seamForm hfin hcurve hdisj hbd hV huniq φ hφ
  exact ⟨⟨_, M, rfl, hM⟩, M, rfl, hc, hch⟩

omit [T2Space S] in
/-- From vertices to parametrisations. A standard marking with distinguished edges gives on each
piece a parametrisation, unique in what it does to the seams. -/
theorem parametrisations_of_vertex {M : Marking X} (hM : M.IsStandard) :
    ∃ F, FurtherTheory.LegoGraph.IsEdgeChoice M F ∧ ∀ P, IsCutComponent I M.curves P →
      ∃ φ, M.IsStandardChart φ ∧ φ '' openHoledDisc 2 pantsHoles = P ∧
        φ '' segment ℝ rightPoint outerPoint ∈ F ∧
        ∀ ψ, M.IsStandardChart ψ → ψ '' openHoledDisc 2 pantsHoles = P →
          ψ '' segment ℝ rightPoint outerPoint ∈ F → ∀ s ∈ standardSeams, ψ '' s = φ '' s := by
  obtain ⟨F, hF⟩ := FurtherTheory.LegoGraph.exists_edgeChoice M
  exact ⟨F, hF, fun P hP => FurtherTheory.LegoGraph.exists_charts_of_edgeChoice hM hF hP⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Z-orbits. The markings with distinguished edges over one seam marking are joined by changes of
the edge in one piece at a time. -/
theorem edge_choices_one_orbit {g n : ℕ} (hS : IsOfType S g n 0) {M : Marking X}
    {F F' : Set (Set S)} (hF : FurtherTheory.LegoGraph.IsEdgeChoice M F)
    (hF' : FurtherTheory.LegoGraph.IsEdgeChoice M F') :
    Relation.ReflTransGen (FurtherTheory.LegoGraph.IsEdgeRotation M) F F' :=
  FurtherTheory.LegoGraph.edgeChoices_joined hS hF hF'

/-- The graph and distinguished edges. Markings with distinguished edges are joined by Z-moves
and the four moves exactly when their vertices are joined in the graph. -/
theorem reachable_iff_with_edges {M M' : Marking X} (hM : M.IsStandard) (hM' : M'.IsStandard)
    {F F' : Set (Set S)} (hF : FurtherTheory.LegoGraph.IsEdgeChoice M F)
    (hF' : FurtherTheory.LegoGraph.IsEdgeChoice M' F') :
    (legoGraph X).Reachable ⟨M.toClass, M, rfl, hM⟩ ⟨M'.toClass, M', rfl, hM'⟩ ↔
      Relation.ReflTransGen FurtherTheory.LegoGraph.IsEdgedStep (M, F) (M', F') :=
  FurtherTheory.LegoGraph.reachable_iff_edged hM hM' hF hF'

omit [FiniteDimensional ℝ E] [T2Space S] in
variable (X) in
/-- The source's maximal markings: markings by graphs whose pieces are all trinions. -/
abbrev MaximalMarking : Type _ :=
  {N : FurtherTheory.Marking X // ∀ P, IsCutComponent I N.curves P → IsOfType P 0 0 3}

omit [T2Space S] in
/-- The source's maximal markings have a map onto the vertices. It sends a marking whose graphs are
the tripods of a standard marking to the class of the latter, and two of them have one image exactly
when an isotopy that fixes the boundary carries the cuts, the points and the graphs of one to those
of the other, whatever edges are distinguished. -/
theorem exists_map_of_maximal_markings :
    ∃ f : MaximalMarking X → StandardMarkingClass X, Function.Surjective f ∧
      (∀ (M : Marking X) N, FurtherNotions.LegoGraph.IsTripodForm M N.1 →
        (f N).toMarkingClass = M.toClass) ∧
      ∀ N N', f N = f N' ↔ ∃ k : Homeomorph.fixing (I.boundary S),
        k ∈ Homeomorph.isotopicToOne (Homeomorph.fixing (I.boundary S)) ∧
          N'.1.curves = (fun c => (k : S ≃ₜ S) '' c) '' N.1.curves ∧
          N'.1.points = (k : S ≃ₜ S) '' N.1.points ∧
          N'.1.edges = (fun A => (k : S ≃ₜ S) '' A) '' N.1.edges :=
  FurtherNotions.LegoGraph.exists_standardMarkingClass

/-- No cut removal. Adjacent vertices have equally many cuts. -/
theorem ncard_curves_eq_of_adj {a b : StandardMarkingClass X} (h : (legoGraph X).Adj a b)
    {M N : Marking X} (hM : M.toClass = a.toMarkingClass) (hN : N.toClass = b.toMarkingClass) :
    M.curves.ncard = N.curves.ncard := by
  have key : ∀ {A B : Marking X},
      A.IsTwistMove B ∨ A.IsBraidingMove B ∨ A.IsFusionMove B ∨ A.IsSMove B →
        A.curves.ncard = B.curves.ncard := by
    rintro A B (h | h | h | h)
    · exact (ncard_curves_of_twist_or_sMove (Or.inl h)).symm
    · obtain ⟨_, -, hc, -, -⟩ := h
      rw [hc]
    · obtain ⟨e, he, hne⟩ := exists_new_curve_of_isFusionMove h
      obtain ⟨c, hc, φ, -, -, -, -, hc', -, -⟩ := h
      rw [hc'] at he ⊢
      have hnew : φ '' (mirror '' fusionCurve) ∉ A.curves \ {c} := by
        rcases he with rfl | he
        · exact fun h => hne h.1
        · exact absurd he.1 hne
      rw [ncard_insert_of_notMem hnew (A.finite_curves.subset sdiff_subset),
        ncard_sdiff_singleton_add_one hc A.finite_curves]
    · exact (ncard_curves_of_twist_or_sMove (Or.inr h)).symm
  obtain ⟨-, ⟨A, B, hA, hB, h⟩ | ⟨A, B, hA, hB, h⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
  · rw [ncard_curves_eq_of_toClass_eq (hM.trans hA.symm), key h,
      ncard_curves_eq_of_toClass_eq (hN.trans hB.symm)]
  · rw [ncard_curves_eq_of_toClass_eq (hM.trans hB.symm), ← key h,
      ncard_curves_eq_of_toClass_eq (hN.trans hA.symm)]

/-- Every pair of pants must be parametrised. A marking of the four-holed sphere with standard seams
in one pair of pants only is no vertex. -/
theorem exists_partlyStandard_notMem : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (X : ESurface (𝓡∂ 2) S) (M : Marking X), (∃ φ, M.IsStandardChart φ) ∧
      ∀ a : StandardMarkingClass X, a.toMarkingClass ≠ M.toClass := by
  obtain ⟨M, h, hM⟩ := PartlyStandardWitness.exists_partlyStandard
  exact ⟨_, _, _, _, _, M, h, hM⟩

/-- Example. An S-move gives an edge which no other move gives: on the one-holed torus two vertices
are adjacent although neither twist, braiding nor fusion joins them. -/
theorem exists_adj_by_sMove : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S)
    (X : ESurface (𝓡∂ 2) S) (a b : StandardMarkingClass X), (legoGraph X).Adj a b ∧
      ∀ M N : Marking X,
        M.toClass = a.toMarkingClass ∧ N.toClass = b.toMarkingClass ∨
            M.toClass = b.toMarkingClass ∧ N.toClass = a.toMarkingClass →
          ¬ (M.IsTwistMove N ∨ M.IsBraidingMove N ∨ M.IsFusionMove N) := by
  obtain ⟨a, b, h⟩ := SMoveEdgeWitness.exists_adj_by_sMove
  exact ⟨_, _, _, _, inferInstance, _, a, b, h⟩

end Surface.LegoGraphSanity
