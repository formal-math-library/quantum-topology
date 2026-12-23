/-
Tests for markings.
-/
import Canon.Surface.Marking
import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.Lemmas.FurtherTheory.Markings.DistinguishedCircle
import Canon.Lemmas.Surface.AnnulusModel
import Canon.Lemmas.Surface.PantsMarkingClasses
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Surface.EncirclingSeams
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.BordismPresentation.GenusZero.PantsTwist
import Canon.Lemmas.BordismPresentation.GenusZero.TwistShift
import Canon.Lemmas.BordismPresentation.Markings.InteriorTurn
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Chart
import Canon.Lemmas.BordismPresentation.Markings.Transport

/-!
# Tests for markings

* Examples: the standard pair of pants with no curve and its three standard seams, and with
  their images under the half twist; both are standard and their classes differ; the one-holed
  torus with one curve, onto which two circles of its pair of pants go, and one point on it.
* Non-examples: two seams do not suffice, nor do seams joining only two of the circles; seams
  one of which goes around both holes make a marking which is not standard.
* Properties: the lowest point of each circle of a chart goes to the point on its image;
  markings isotopic by an isotopy fixing the boundary have one class, and two different
  markings may; the seams of
  a standard pair of pants lie in the closed lower half plane and join the lowest points;
  being standard is a property of the class; on the pair of pants the standard markings without
  curves are the images of the standard one under the homeomorphisms onto the standard sphere;
  a marking has as many points as curves; a full twist along a boundary circle changes the class,
  as an isotopy keeps the boundary fixed pointwise, so the pair of pants has infinitely many
  classes.
* The links to marked graphs: the classes are those of the markings by graphs with a triangle in
  each pair of pants; a standard chart gives the three-legged graph with its first edge;
  each circle of a pair of pants can be first, the first one gives the cyclic order of the others,
  and seams and first circle give the graph back up to homotopy with its ends held fast.
-/

namespace Surface.MarkingSanity

open scoped Manifold ContDiff Topology
open Metric Set

open PantsModel Planar

/-- The marking of the pair of pants without curves by given seams. -/
noncomputable def marking (T : Set (Set ℂ)) (hT : Planar.IsPantsSeams T) : Marking eSurface where
  curves := ∅
  points := ∅
  seams := (fun s => lift '' s) '' T
  finite_curves := finite_empty
  isSimpleClosedCurve := by simp
  pairwise_disjoint := pairwise_empty _
  disjoint_boundary := by simp
  points_subset := empty_subset _
  existsUnique_point := by simp
  exists_pants x hx := by
    refine ⟨lift, T, isPieceChart_lift, ?_, hT, seamsIn_lift hT⟩
    rw [sdiff_boundary] at hx
    exact ⟨x, inner_eq ▸ hx, lift_val x⟩
  seam_meets := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨z, hzA, hz⟩ := (seams_subset hT hA).2
    refine ⟨lift z, mem_image_of_mem _ hzA, ?_⟩
    rw [sdiff_boundary, mem_preimage, val_lift (pants.inner_subset_carrier hz)]
    exact hz

/-- The standard marking of the standard pair of pants. -/
noncomputable def standardMarking : Marking eSurface :=
  marking _ Planar.isPantsSeams_standardSeams

/-- The image of the standard marking under the half twist. -/
noncomputable def braidedMarking : Marking eSurface :=
  marking _ Planar.isPantsSeams_standardSeams.halfTwist

/-- Both markings are standard. -/
theorem isStandard_standardMarking : standardMarking.IsStandard := fun x hx =>
  ⟨lift, ⟨isPieceChart_lift, seamsIn_lift Planar.isPantsSeams_standardSeams⟩, by
    rw [show standardMarking.curves = ∅ from rfl, sdiff_boundary] at hx
    exact ⟨x, inner_eq ▸ hx, lift_val x⟩⟩

theorem isStandard_braidedMarking : braidedMarking.IsStandard := by
  intro x hx
  refine ⟨lift ∘ Planar.halfTwist, ⟨isPieceChart_lift_halfTwist, ?_⟩, ?_⟩
  · rw [image_comp, Planar.halfTwist_image_open]
    refine (seamsIn_lift Planar.isPantsSeams_standardSeams.halfTwist).trans ?_
    rw [image_image]
    exact image_congr fun s _ => (image_comp _ _ _).symm
  · rw [show braidedMarking.curves = ∅ from rfl, sdiff_boundary] at hx
    rw [image_comp, Planar.halfTwist_image_open]
    exact ⟨x, inner_eq ▸ hx, lift_val x⟩

/-- The two markings are not isotopic. -/
theorem toClass_braidedMarking_ne : standardMarking.toClass ≠ braidedMarking.toClass := by
  intro e
  obtain ⟨k, hk, -, -, hseams⟩ := Quotient.exact e
  exact twistedSeams_ne_image hk hseams

/-- Example. The standard marking of the pair of pants is standard, with no curve. -/
theorem standardMarking_isStandard :
    standardMarking.IsStandard ∧ standardMarking.curves = ∅ :=
  ⟨isStandard_standardMarking, rfl⟩

/-- Example. So is its image under the half twist, and it is another class. -/
theorem braidedMarking_isStandard :
    braidedMarking.IsStandard ∧ standardMarking.toClass ≠ braidedMarking.toClass :=
  ⟨isStandard_braidedMarking, toClass_braidedMarking_ne⟩

/-- Example. The pair of pants has a standard marking without curves. -/
theorem exists_isStandard : ∃ M : Marking eSurface, M.curves = ∅ ∧ M.IsStandard :=
  ⟨standardMarking, rfl, isStandard_standardMarking⟩

/-- Example. A class remembers more than the curves and their points: two markings without
curves have different classes. -/
theorem exists_classes_of_no_curves :
    ∃ M M' : Marking eSurface, M.curves = ∅ ∧ M'.curves = ∅ ∧ M.toClass ≠ M'.toClass :=
  ⟨standardMarking, braidedMarking, rfl, rfl, toClass_braidedMarking_ne⟩

/-- The standard seams are three. -/
theorem ncard_standardSeams : standardSeams.ncard = 3 := by
  have e : ∀ {p q r : ℂ}, IsPantsArc (segment ℝ p q) p q → r ∉ segment ℝ p q →
      ∀ s, r ∈ s → segment ℝ p q ≠ s := fun _ h s hs e => h (e ▸ hs)
  rw [standardSeams, Set.ncard_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> intro h
  · have : outerPoint ∈ segment ℝ leftPoint rightPoint := h ▸ right_mem_segment ℝ _ _
    rw [segment_eq_image_lineMap] at this
    obtain ⟨t, -, ht⟩ := this
    have := congrArg Complex.im ht
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at this
    nlinarith
  · have : outerPoint ∈ segment ℝ leftPoint rightPoint := h ▸ right_mem_segment ℝ _ _
    rw [segment_eq_image_lineMap] at this
    obtain ⟨t, -, ht⟩ := this
    have := congrArg Complex.im ht
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at this
    nlinarith
  · have : leftPoint ∈ segment ℝ rightPoint outerPoint := h ▸ left_mem_segment ℝ _ _
    rw [segment_eq_image_lineMap] at this
    obtain ⟨t, -, ht⟩ := this
    have h1 := congrArg Complex.re ht
    have h2 := congrArg Complex.im ht
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at h1 h2
    nlinarith

/-- Every set of seams of a pair of pants has one seam between each two of the circles. -/
theorem exists_seam_between {T : Set (Set ℂ)} (hT : IsPantsSeams T) :
    (∃ A ∈ T, leftPoint ∈ A ∧ rightPoint ∈ A) ∧ (∃ A ∈ T, leftPoint ∈ A ∧ outerPoint ∈ A) ∧
      ∃ A ∈ T, rightPoint ∈ A ∧ outerPoint ∈ A := by
  obtain ⟨A, B, C, hA, hB, hC, -, -, -, rfl⟩ := hT
  have ends : ∀ {A : Set ℂ} {p q}, IsPantsArc A p q → p ∈ A ∧ q ∈ A := by
    rintro A p q ⟨γ, -, rfl, h0, h1, -⟩
    exact ⟨⟨0, h0⟩, ⟨1, h1⟩⟩
  exact ⟨⟨A, by simp, ends hA⟩, ⟨B, by simp, ends hB⟩, ⟨C, by simp, ends hC⟩⟩

/-- Non-example. Two of the three standard seams are no set of seams. -/
theorem not_isPantsSeams_pair :
    ¬ IsPantsSeams {segment ℝ leftPoint rightPoint, segment ℝ leftPoint outerPoint} := by
  intro h
  obtain ⟨A, hA, hR, hO⟩ := (exists_seam_between h).2.2
  rcases hA with rfl | rfl
  · rw [segment_eq_image_lineMap] at hO
    obtain ⟨t, -, ht⟩ := hO
    have := congrArg Complex.im ht
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at this
    nlinarith
  · rw [segment_eq_image_lineMap] at hR
    obtain ⟨t, -, ht⟩ := hR
    have h1 := congrArg Complex.re ht
    have h2 := congrArg Complex.im ht
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at h1 h2
    nlinarith

/-- Non-example. A marking of the pair of pants without curves has seams. -/
theorem seams_nonempty (M : Marking eSurface) (hM : M.curves = ∅) : M.seams.Nonempty := by
  have h0 : (0 : ℂ) ∈ pants.inner := by
    simp [CircleDomain.inner, CircleDomain.defining, pants, Fin.forall_fin_succ]
    norm_num
  obtain ⟨φ, T, -, -, hT, he⟩ := M.exists_pants (lift 0) (by
    rw [hM, sdiff_boundary, mem_preimage, val_lift (pants.inner_subset_carrier h0)]
    exact h0)
  obtain ⟨A, hA, -⟩ := (exists_seam_between hT).1
  have h := mem_image_of_mem (fun s => φ '' s) hA
  rw [← he] at h
  exact ⟨_, h.1⟩

/-- The standard seams lie in the closed lower half plane. -/
theorem im_le_zero_of_mem_standardSeams {s : Set ℂ} (hs : s ∈ standardSeams) {z : ℂ}
    (hz : z ∈ s) : z.im ≤ 0 := by
  simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;>
  · rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hz
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint]
    nlinarith

/-- Non-example. The interior of the pair of pants is no curve of a marking: curves are simple
closed curves. -/
theorem interior_notMem_curves (M : Marking eSurface) : lift '' pants.inner ∉ M.curves := by
  intro hmem
  obtain ⟨γ, hγ, hrange⟩ := M.isSimpleClosedCurve _ hmem
  have hcl : IsClosed pants.inner := by
    have h : Subtype.val '' (lift '' pants.inner) = pants.inner := by
      rw [image_image]
      exact (image_congr fun z hz => val_lift (pants.inner_subset_carrier hz)).trans (image_id' _)
    rw [← h, ← hrange, ← range_comp]
    exact (isCompact_range (continuous_subtype_val.comp hγ.continuous)).isClosed
  have h0 : (0 : ℂ) ∈ pants.inner := by
    simp [CircleDomain.inner, CircleDomain.defining, pants, Fin.forall_fin_succ]
    norm_num
  rcases isClopen_iff.1 ⟨hcl, pants.isOpen_inner⟩ with h | h
  · rw [h] at h0; exact h0
  · have h1 : (1 : ℂ) ∈ pants.inner := h ▸ mem_univ _
    simp [CircleDomain.inner, CircleDomain.defining, pants, Fin.forall_fin_succ] at h1
    norm_num at h1

/-- Non-example. A boundary circle of the pair of pants is no curve of a marking. -/
theorem boundaryCircle_notMem_curves (M : Marking eSurface) {C : Set ℂ}
    (hC : C ∈ circles 2 pantsHoles) : lift '' C ∉ M.curves := fun h => by
  obtain ⟨x, hx, e⟩ := isBoundaryCircle_lift hC
  exact disjoint_left.1 (M.disjoint_boundary _ h) (e ▸ mem_connectedComponentIn hx) hx

/-- Non-example. No marking of the annulus has all the circles between the boundary circles as
its curves: there are finitely many curves. -/
theorem annulus_circles_ne (M : Marking AnnulusModel.eSurface) :
    M.curves ≠ AnnulusModel.circle '' Ioo 1 2 := by
  intro h
  refine ((Ioo_infinite (by norm_num : (1 : ℝ) < 2)).image fun r hr r' _ e => ?_)
    (h ▸ M.finite_curves)
  have hm : ((r : ℝ) : ℂ) ∈ AnnulusModel.annulus.carrier :=
    AnnulusModel.mem_carrier.2 (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
      exact ⟨hr.1.le, hr.2.le⟩)
  have h1 : (⟨(r : ℂ), hm⟩ : AnnulusModel.Annulus) ∈ AnnulusModel.circle r :=
    AnnulusModel.mem_circle.2 (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])])
  rw [e] at h1
  have h2 := AnnulusModel.mem_circle.1 h1
  rwa [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])] at h2

/-- A marking with seams around both holes is isotopic to no standard marking. -/
theorem encircling_ne_isStandard {N : Marking eSurface}
    (h : N.toClass = (marking _ Planar.isPantsSeams_encirclingSeams).toClass) :
    ¬ N.IsStandard := by
  intro hN
  obtain ⟨k, -, hcurves, -, hseams⟩ := Quotient.exact h
  have hc : N.curves = ∅ := image_eq_empty.1 hcurves.symm
  have hP : N.points = ∅ := by
    have hp := N.points_subset
    rw [hc, sUnion_empty] at hp
    exact subset_empty_iff.1 hp
  have h0 : (0 : ℂ) ∈ pants.inner := by
    simp [CircleDomain.inner, CircleDomain.defining, pants, Fin.forall_fin_succ]
    norm_num
  obtain ⟨φ, ⟨hφ, hs⟩, -⟩ := hN (lift 0) (by
    rw [hc, sdiff_boundary, mem_preimage, val_lift (pants.inner_subset_carrier h0)]
    exact h0)
  rw [hc, hP] at hφ
  have hU := eq_of_isCutComponent hφ.2.2.1
  have hall : seamsIn N.seams (φ '' Planar.openHoledDisc 2 Planar.pantsHoles) = N.seams := by
    refine subset_antisymm (fun _ hA => hA.1) fun A hA => ⟨hA, ?_⟩
    have hm := N.seam_meets A hA
    rwa [hc, sdiff_boundary, ← lift_image pants.inner_subset_carrier, ← hU] at hm
  rw [hall] at hs
  obtain ⟨hinj, hb⟩ := injOn_vertices hφ
  have hk : ∀ z ∈ vertices 2 pantsHoles, (k : Pants ≃ₜ Pants) (φ z) = φ z :=
    fun z hz => k.2 _ (hb hz)
  refine image_standardSeams_ne_encirclingSeams (χ := (k : Pants ≃ₜ Pants) ∘ φ)
    ((k : Pants ≃ₜ Pants).continuous.comp_continuousOn hφ.1)
    (fun z hz w hw e => hinj hz hw ((k : Pants ≃ₜ Pants).injective e)) (fun z hz => ?_) ?_
  · rw [Function.comp_apply, hk z hz]
    exact (hφ.2.2.2.2.2 hz).resolve_left (notMem_empty _)
  · refine Eq.trans ?_ hseams.symm
    rw [hs, image_image]
    exact image_congr fun s _ => image_comp _ _ _

/-- Non-example. Some marking of the pair of pants is not standard: its seams go around both
holes. -/
theorem exists_not_isStandard : ∃ M : Marking eSurface, ¬ M.IsStandard :=
  ⟨marking _ Planar.isPantsSeams_encirclingSeams, encircling_ne_isStandard rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S}

/-- Property. A standard marking carries the tripod of the standard sphere with three holes: each
pair of pants has a standard chart and, in the model, a vertex whose three segments to the lowest
points of the circles stay inside and meet no standard seam before their ends. -/
theorem exists_tripod_of_isStandard {M : Marking X} (hM : M.IsStandard) {x : S}
    (hx : x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ) :
    ∃ φ v, M.IsStandardChart φ ∧ x ∈ φ '' openHoledDisc 2 pantsHoles ∧
      ∀ p ∈ ({leftPoint, rightPoint, outerPoint} : Set ℂ),
        segment ℝ v p \ {p} ⊆ openHoledDisc 2 pantsHoles ∧
          ∀ A ∈ standardSeams, Disjoint (segment ℝ v p \ {p}) A := by
  obtain ⟨φ, hφ, hxφ⟩ := hM x hx
  refine ⟨φ, -Complex.I, hφ, hxφ, fun p hp => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  have hsp : ∀ z ∈ segment ℝ (-Complex.I) p \ {p}, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
      z.re = t * p.re ∧ z.im = -(1 - t) + t * p.im := by
    rintro z ⟨hz, hne⟩
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hz
    refine ⟨t, h0, lt_of_le_of_ne h1 fun e => hne (by simp [e]), ?_, ?_⟩ <;>
      simp [AffineMap.lineMap_apply_module]
  refine ⟨fun z hz => ?_, fun A hA => disjoint_left.2 fun z hz hzA => ?_⟩
  · obtain ⟨t, h0, h1, hre, him⟩ := hsp z hz
    simp only [openHoledDisc, pantsHoles, Set.mem_sdiff, mem_ball_zero_iff, mem_iUnion,
      Finset.mem_insert, Finset.mem_singleton, mem_closedBall, dist_eq_norm, not_exists]
    constructor
    · rw [← sq_lt_sq₀ (norm_nonneg z) zero_le_two, Complex.sq_norm, Complex.normSq_apply, hre, him]
      rcases hp with rfl | rfl | rfl <;> simp [leftPoint, rightPoint, outerPoint] <;> nlinarith
    · rintro c hc hle
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply] at hle
      rcases hc with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
        simp [hre, him, leftPoint, rightPoint, outerPoint] at hle <;> nlinarith
  · obtain ⟨t, h0, h1, hre, him⟩ := hsp z hz
    simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl <;>
    · rw [segment_eq_image_lineMap] at hzA
      obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := hzA
      rcases hp with rfl | rfl | rfl <;>
        simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at hre him <;>
        nlinarith

/-- Property. In a chart of a pair of pants the lowest point of each circle goes to the point of
the marking on the image of that circle: the only chosen or marked point there. -/
theorem vertices_to_the_point {M : Marking X} {φ : ℂ → S}
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ) {C : Set ℂ}
    (hC : C ∈ circles 2 pantsHoles) {v : ℂ} (hv : v ∈ vertices 2 pantsHoles) (hvC : v ∈ C) :
    (M.points ∪ X.markedPoints) ∩ φ '' C = {φ v} := by
  have hmem := hφ.2.2.2.2.2 hv
  have hbd : ∀ {p : S}, p ∈ M.points → p ∉ I.boundary S := fun hp => by
    obtain ⟨c, hc, hpc⟩ := mem_sUnion.1 (M.points_subset hp)
    exact disjoint_left.1 (M.disjoint_boundary c hc) hpc
  refine eq_singleton_iff_unique_mem.2 ⟨⟨hmem, mem_image_of_mem φ hvC⟩, fun p ⟨hp, hpC⟩ => ?_⟩
  rcases (hφ.2.2.2.2.1 C hC).2 with hc | ⟨y, hy, he⟩
  · have key : ∀ q ∈ M.points ∪ X.markedPoints, q ∈ φ '' C → q ∈ M.points := fun q hq hqC =>
      hq.resolve_right fun h =>
        disjoint_left.1 (M.disjoint_boundary _ hc) hqC (X.markedPoints_subset h)
    exact (M.existsUnique_point _ hc).unique ⟨key p hp hpC, hpC⟩
      ⟨key _ hmem (mem_image_of_mem φ hvC), mem_image_of_mem φ hvC⟩
  · have key : ∀ q ∈ M.points ∪ X.markedPoints, q ∈ φ '' C →
        q ∈ X.markedPoints ∧ q ∈ connectedComponentIn (I.boundary S) y := fun q hq hqC =>
      ⟨hq.resolve_left fun h => hbd h (connectedComponentIn_subset _ _ (he ▸ hqC)), he ▸ hqC⟩
    exact (X.existsUnique_markedPoint y hy).unique (key p hp hpC)
      (key _ hmem (mem_image_of_mem φ hvC))

/-- An isotopy fixing the boundary carries a marking to one of the same class. -/
theorem toClass_eq_of_isImage {M M' : Marking X} {h : Homeomorph.fixing (I.boundary S)}
    (hh : h ∈ Homeomorph.isotopicToOne (Homeomorph.fixing (I.boundary S)))
    (hM : Marking.IsImage (h : S ≃ₜ S) M M') : M.toClass = M'.toClass :=
  Quotient.sound ⟨h, hh, hM⟩

/-- Example. Two different markings may have one class: a turn of a small disc inside the pair of
pants moves a seam, and an isotopy fixing the boundary undoes it. -/
theorem exists_toClass_eq_ne :
    ∃ M M' : Marking eSurface, M.toClass = M'.toClass ∧ M.seams ≠ M'.seams := by
  obtain ⟨N, hN, hne⟩ :=
    BordismPresentation.InteriorTurn.exists_isotopic_ne (M := standardMarking) rfl
  exact ⟨standardMarking, N, hN.symm, hne.symm⟩

/-- Markings of one class have seams at the same boundary points. -/
theorem exists_seam_iff_of_toClass_eq {M M' : Marking X} (h : M.toClass = M'.toClass) {p : S}
    (hp : p ∈ I.boundary S) : (∃ A ∈ M.seams, p ∈ A) ↔ ∃ A ∈ M'.seams, p ∈ A := by
  obtain ⟨k, -, -, -, hs⟩ := Quotient.exact h
  have hk : (k : S ≃ₜ S) p = p := k.2 p hp
  rw [hs]
  constructor
  · rintro ⟨A, hA, hpA⟩
    exact ⟨_, mem_image_of_mem _ hA, p, hpA, hk⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, q, hqA, hq⟩
    exact ⟨A, hA, (k : S ≃ₜ S).injective (hq.trans hk.symm) ▸ hqA⟩

/-- The number of curves is an invariant of the class. -/
theorem ncard_curves_eq_of_toClass_eq {M M' : Marking X} (h : M.toClass = M'.toClass) :
    M.curves.ncard = M'.curves.ncard := by
  obtain ⟨k, -, hc, -, -⟩ := Quotient.exact h
  rw [hc, Set.ncard_image_of_injective _ (Set.image_injective.2 (k : S ≃ₜ S).injective)]

/-- Property. Being standard depends only on the class: it survives isotopies fixing the
boundary. -/
theorem isStandard_iff_of_toClass_eq [FiniteDimensional ℝ E] {M M' : Marking X}
    (h : M.toClass = M'.toClass) : M.IsStandard ↔ M'.IsStandard := by
  constructor <;> intro hM
  · obtain ⟨g, -, rfl⟩ := BordismPresentation.Markings.exists_imageMarking_eq h
    exact BordismPresentation.isStandard_imageMarking g hM
  · obtain ⟨g, -, rfl⟩ := BordismPresentation.Markings.exists_imageMarking_eq h.symm
    exact BordismPresentation.isStandard_imageMarking g hM

/-- Link. On a connected surface of genus `g` with `n` boundary circles, `2 g + n > 2`, the markings
up to isotopy are those by graphs, with a triangle as the graph of each pair of pants. -/
theorem exists_markingClassEquiv {g n : ℕ} (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    ∃ e : MarkingClass X ≃ FurtherTheory.MarkingClass X FurtherTheory.IsPantsTriangle,
      ∀ (M : Marking X) (N : FurtherTheory.Marking X FurtherTheory.IsPantsTriangle),
        N.curves = M.curves → N.points = M.points → N.edges = M.seams →
          e M.toClass = Quotient.mk _ N := by
  refine ⟨Quotient.congr (FurtherTheory.Marking.seamEquiv hS hgn) fun _ _ =>
    (FurtherTheory.Marking.seamEquiv_equiv_iff hS hgn).symm, fun M N hc hp hs => ?_⟩
  refine congrArg (Quotient.mk _) (FurtherTheory.Marking.ext hc.symm hp.symm hs.symm ?_)
  exact (N.distinguished_eq_empty fun _ _ _ _ h => h.2.2.1).symm

/-- Property. Each curve has one point and there are no others: a marking has as many points as
curves. -/
theorem ncard_points_eq {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {X : ESurface (𝓡∂ 2) S} (M : Marking X) :
    M.points.ncard = M.curves.ncard := by
  have key : ∀ p ∈ M.points, ∃ c ∈ M.curves, p ∈ c := fun p hp => mem_sUnion.1 (M.points_subset hp)
  choose f hf hmem using key
  refine Set.ncard_congr f hf (fun p q hp hq e => ?_) fun c hc => ?_
  · exact (M.existsUnique_point _ (hf p hp)).unique ⟨hp, hmem p hp⟩ ⟨hq, e ▸ hmem q hq⟩
  · obtain ⟨p, ⟨hp, hpc⟩, -⟩ := M.existsUnique_point c hc
    refine ⟨p, hp, ?_⟩
    by_contra hne
    exact disjoint_left.1 (M.pairwise_disjoint (hf p hp) hc hne) (hmem p hp) hpc

/-- Example. The one-holed torus has a standard marking with one curve, which is glued to two
circles of the one pair of pants, and with one point on it. -/
theorem exists_isStandard_with_curve :
    ∃ M : Marking BordismPresentation.OneHoledTorus.eSurface,
      M.IsStandard ∧ M.curves.ncard = 1 ∧ M.points.ncard = 1 := by
  refine ⟨BordismPresentation.OneHoledTorus.marking,
    BordismPresentation.OneHoledTorus.isStandard_marking, ncard_singleton _, ?_⟩
  rw [ncard_points_eq]
  exact ncard_singleton _

/-- Example. In the one-holed torus the two holes of the one pair of pants go, each one to one,
onto the one curve: different circles of a piece may lie over the same curve. -/
theorem exists_circles_over_one_curve :
    ∃ (φ : ℂ → BordismPresentation.OneHoledTorus.Body) (C C' : Set ℂ),
      BordismPresentation.OneHoledTorus.marking.IsStandardChart φ ∧
        C ∈ circles 2 pantsHoles ∧ C' ∈ circles 2 pantsHoles ∧ C ≠ C' ∧ φ '' C = φ '' C' ∧
          φ '' C ∈ BordismPresentation.OneHoledTorus.marking.curves := by
  refine ⟨_, sphere (-1) (1 / 2), sphere 1 (1 / 2),
    BordismPresentation.OneHoledTorus.isStandardChart_chart, ?_, ?_, fun h => ?_, ?_, ?_⟩
  · exact Or.inr ⟨-1, by simp [pantsHoles], rfl⟩
  · exact Or.inr ⟨1, by simp [pantsHoles], rfl⟩
  · have h1 : (-1 + 1 / 2 : ℂ) ∈ sphere (-1 : ℂ) (1 / 2) := by simp
    rw [h, mem_sphere_iff_norm] at h1
    norm_num at h1
  · have hl := (BordismPresentation.OneHoledTorus.chart_hole (s := -1) (Or.inr rfl)).2
    have hr := (BordismPresentation.OneHoledTorus.chart_hole (s := 1) (Or.inl rfl)).2
    push_cast at hl hr
    exact hl.trans hr.symm
  · have hl := (BordismPresentation.OneHoledTorus.chart_hole (s := -1) (Or.inr rfl)).2
    push_cast at hl
    exact hl

open BordismPresentation.TwistShift in
/-- Property. An isotopy fixes the boundary pointwise: the full turn of the inside of a circle
parallel to the outer circle, which becomes isotopic to the identity when that circle may turn,
changes the class of a marking with the standard seams. -/
theorem toClass_ne_of_turn : ∀ (M M' : Marking eSurface) (g : Pants ≃ₜ Pants),
    M.seams = (fun s => lift '' s) '' standardSeams → Marking.IsImage g M M' →
      (∀ x : Pants, (g x : ℂ) = Circle.exp (-(2 * Real.pi *
        AnnulusTwist.profile (19 - 10 * ‖(x : ℂ)‖))) * (x : ℂ)) → M.toClass ≠ M'.toClass := by
  intro M M' g hM hg hform e
  obtain ⟨k, hk, hkM⟩ := Quotient.exact e
  obtain ⟨hgf, hgv⟩ := isShift_of_turn hform
  have hk0 : IsShift (k : Pants ≃ₜ Pants) 0 :=
    isShift_one.of_isotopic le_rfl (Homeomorph.mem_isotopicToOne.1 hk).symm
  have e0 := shift_eq_of_images hgf k.2 (by rw [← hM, ← hg.2.2, hkM.2.2]) hgv hk0
  linarith [Real.pi_pos]

open BordismPresentation BordismPresentation.TwistShift in
/-- Example. There are infinitely many markings of the pair of pants up to isotopy: the boundary is
held fast, so each further turn of the seams along a boundary circle gives a new class. -/
theorem infinite_markingClass : Infinite (MarkingClass eSurface) := by
  obtain ⟨g, -, hform⟩ := TwistMoveWitness.exists_twist_turn
  obtain ⟨-, hg⟩ := isShift_of_turn hform
  have hpow : ∀ n : ℕ, IsShift ((g ^ n : homeoGroup eSurface.orientation (∅ : Set Pants)) :
      Pants ≃ₜ Pants) (n * -(2 * Real.pi)) := fun n => by
    induction n with
    | zero => simpa using isShift_one
    | succ n ih =>
      rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]
      exact hg.mul ih (g ^ n).2.2.1
  refine Infinite.of_injective
    (fun n : ℕ => (imageMarking (g ^ n) standardMarking).toClass) fun n m e => ?_
  obtain ⟨k, hk, -, -, hs⟩ := Quotient.exact e
  have hk0 : IsShift (k : Pants ≃ₜ Pants) 0 :=
    isShift_one.of_isotopic le_rfl (Homeomorph.mem_isotopicToOne.1 hk).symm
  have h := shift_eq_of_images (mul_mem k.2 (g ^ n).2.2.1) (g ^ m).2.2.1 ?_
    (hk0.mul (hpow n) (g ^ n).2.2.1) (hpow m)
  · have hp := Real.pi_pos
    have h2 : ((n : ℝ) - m) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact_mod_cast sub_eq_zero.1 h3
    · exact absurd h3 hp.ne'
  · refine Eq.trans ?_ hs.symm
    exact (image_congr fun A _ => image_comp (k : Pants ≃ₜ Pants)
      ((g ^ n : homeoGroup eSurface.orientation (∅ : Set Pants)) : Pants ≃ₜ Pants) A).trans
        (image_image _ _ _).symm

/-- A homeomorphism of the pair of pants keeps its interior. -/
theorem image_interior (ψ : Pants ≃ₜ Pants) :
    ψ '' (lift '' pants.inner) = lift '' pants.inner := by
  have key : ∀ x : Pants, x ∈ lift '' pants.inner ↔ IsPlanarAt x := fun x => by
    have h := Set.ext_iff.1 (boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) (S := Pants)
      finrank_euclideanSpace_fin) x
    rw [lift_image pants.inner_subset_carrier, mem_preimage]
    rw [boundary_eq, mem_preimage, Set.mem_sdiff, and_iff_right x.2, mem_ofPred_eq] at h
    exact not_iff_not.1 h
  ext x
  rw [ψ.image_eq_preimage_symm, mem_preimage, key, key]
  exact ⟨fun h => ψ.apply_symm_apply x ▸ h.map ψ.isOpenEmbedding,
    fun h => h.map ψ.symm.isOpenEmbedding⟩

/-- A chart of the pair of pants without curves is injective and onto. -/
theorem bijective_chart {φ : ℂ → Pants}
    (hφ : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ) :
    Function.Bijective fun x : Pants => φ x := by
  obtain ⟨hinjv, -⟩ := injOn_vertices hφ
  have himg := eq_of_isCutComponent hφ.2.2.1
  obtain ⟨-, hinj, -, -, hcirc, hv⟩ := hφ
  have hmark : ∀ z ∈ vertices 2 pantsHoles, φ z ∈ eSurface.markedPoints := fun z hz =>
    (hv hz).resolve_left (notMem_empty _)
  have hin : ∀ {x : Pants}, (x : ℂ) ∈ pants.inner →
      φ x ∈ lift '' pants.inner := fun {x} hx =>
    himg ▸ mem_image_of_mem φ (inner_eq ▸ hx)
  have hcirc' : ∀ {x : Pants}, (x : ℂ) ∉ pants.inner → ∃ C ∈ circles 2 pantsHoles,
      (x : ℂ) ∈ C ∧ ∃ v ∈ vertices 2 pantsHoles, v ∈ C ∧
        φ x ∈ (𝓡∂ 2).boundary Pants ∧
        φ '' C = connectedComponentIn ((𝓡∂ 2).boundary Pants) (φ x) := by
    intro x hx
    have hxb : x ∈ (𝓡∂ 2).boundary Pants := boundary_eq ▸ ⟨x.2, hx⟩
    obtain ⟨k, hk⟩ := pants.mem_boundary.1 hxb
    obtain ⟨v, ⟨hv1, hv2⟩, -⟩ := eSurface.existsUnique_markedPoint x hxb
    rw [pants.connectedComponentIn_boundary hk] at hv2
    have hC : sphere (pants.centre k) (pants.radius k) ∈ circles 2 pantsHoles :=
      circles_eq ▸ mem_range_self k
    obtain ⟨y, hy, he⟩ := (hcirc _ hC).2.resolve_left (notMem_empty _)
    have hxy : φ x ∈ connectedComponentIn ((𝓡∂ 2).boundary Pants) y :=
      he ▸ mem_image_of_mem φ hk
    exact ⟨_, hC, hk, v, hv1, hv2, connectedComponentIn_subset _ _ hxy,
      he.trans (connectedComponentIn_eq hxy)⟩
  have hoff : ∀ {x : Pants}, (x : ℂ) ∉ pants.inner → φ x ∉ lift '' pants.inner := by
    intro x hx h
    obtain ⟨-, -, -, -, -, -, hb, -⟩ := hcirc' hx
    rw [lift_image pants.inner_subset_carrier] at h
    rw [boundary_eq] at hb
    exact hb.2 h
  constructor
  · intro x y (e : φ x = φ y)
    by_cases hx : (x : ℂ) ∈ pants.inner <;> by_cases hy : (y : ℂ) ∈ pants.inner
    · exact Subtype.ext (hinj (inner_eq ▸ hx) (inner_eq ▸ hy) e)
    · exact absurd (e ▸ hin hx) (hoff hy)
    · exact absurd (e ▸ hin hy) (hoff hx)
    · obtain ⟨C, hC, hxC, v, hv1, hvC, hb, he⟩ := hcirc' hx
      obtain ⟨C', hC', hyC', w, hw1, hwC', -, he'⟩ := hcirc' hy
      rw [← e] at he'
      obtain ⟨r, -, hu⟩ := eSurface.existsUnique_markedPoint (φ x) hb
      have hvw : v = w := hinjv hv1 hw1
        ((hu _ ⟨hmark v hv1, he ▸ mem_image_of_mem φ hvC⟩).trans
          (hu _ ⟨hmark w hw1, he' ▸ mem_image_of_mem φ hwC'⟩).symm)
      subst hvw
      obtain ⟨k, rfl⟩ := circles_eq ▸ hC
      obtain ⟨j, rfl⟩ := circles_eq ▸ hC'
      have hk := pants.connectedComponentIn_boundary
        (x := ⟨v, pants.sphere_subset_carrier k hvC⟩) hvC
      rw [pants.connectedComponentIn_boundary
        (x := ⟨v, pants.sphere_subset_carrier k hvC⟩) hwC'] at hk
      exact Subtype.ext ((hcirc _ hC').1 (hk.symm.subset (show x ∈ _ from hxC)) hyC' e)
  · intro y
    by_cases hy : (y : ℂ) ∈ pants.inner
    · obtain ⟨z, hz, hzy⟩ : y ∈ φ '' openHoledDisc 2 pantsHoles := by
        rw [himg, lift_image pants.inner_subset_carrier]
        exact hy
      exact ⟨⟨z, pants.inner_subset_carrier (inner_eq ▸ hz)⟩, hzy⟩
    · have hyb : y ∈ (𝓡∂ 2).boundary Pants := boundary_eq ▸ ⟨y.2, hy⟩
      obtain ⟨r, ⟨hr, hry⟩, -⟩ := eSurface.existsUnique_markedPoint y hyb
      have hsurj : φ '' vertices 2 pantsHoles = eSurface.markedPoints := by
        refine Set.eq_of_subset_of_ncard_le (image_subset_iff.2 hmark) ?_ ?_
        · rw [hinjv.ncard_image, show eSurface.markedPoints = lift '' vertices 2 pantsHoles from
            (lift_image fun z hz => (vertices_subset hz).1).symm,
            (injOn_lift.mono fun z hz => (vertices_subset hz).1).ncard_image]
        · rw [show eSurface.markedPoints = lift '' vertices 2 pantsHoles from
            (lift_image fun z hz => (vertices_subset hz).1).symm, vertices_eq]
          exact (Set.toFinite _).image _
      obtain ⟨v, hv', rfl⟩ := hsurj.symm.subset hr
      obtain ⟨C, hC, hxC, -, -, -, -, he⟩ := hcirc' (x := ⟨v, (vertices_subset hv').1⟩)
        (vertices_subset hv').2
      have : y ∈ φ '' C := by
        rw [he, ← connectedComponentIn_eq hry]
        exact mem_connectedComponentIn hyb
      obtain ⟨z, hz, hzy⟩ := this
      obtain ⟨k, rfl⟩ := circles_eq ▸ hC
      exact ⟨⟨z, pants.sphere_subset_carrier k hz⟩, hzy⟩

/-- Property. The source's definition is given back: without curves a marking of the pair of
pants is standard exactly when its seams are the standard ones carried by an
orientation-preserving homeomorphism of the standard sphere with three holes which permutes the
distinguished points. -/
theorem isStandard_iff_exists_homeomorph {M : Marking eSurface} (hc : M.curves = ∅) :
    M.IsStandard ↔ ∃ ψ : Pants ≃ₜ Pants, ψ '' eSurface.markedPoints ⊆ eSurface.markedPoints ∧
      (∀ z ∈ pants.inner, PreservesOrientationAt eSurface.orientation (ψ ∘ lift) z) ∧
      M.seams = (fun s => ψ '' (lift '' s)) '' standardSeams := by
  have hP : M.points = ∅ := by
    have hp := M.points_subset
    rw [hc, sUnion_empty] at hp
    exact subset_empty_iff.1 hp
  have hall : ∀ {U : Set Pants}, U = lift '' pants.inner → seamsIn M.seams U = M.seams :=
    fun hU => subset_antisymm (fun _ hA => hA.1) fun A hA => ⟨hA, by
      have hm := M.seam_meets A hA
      rwa [hc, sdiff_boundary, ← lift_image pants.inner_subset_carrier, ← hU] at hm⟩
  constructor
  · intro hM
    have h0 : (0 : ℂ) ∈ pants.inner := by
      simp [CircleDomain.inner, CircleDomain.defining, pants, Fin.forall_fin_succ]
      norm_num
    obtain ⟨φ, ⟨hφ, hs⟩, -⟩ := hM (lift 0) (by
      rw [hc, sdiff_boundary, mem_preimage, val_lift (pants.inner_subset_carrier h0)]
      exact h0)
    rw [hc, hP] at hφ
    rw [hall (eq_of_isCutComponent hφ.2.2.1)] at hs
    have := pants.compactSpace (by simp [pants])
    let ψ : Pants ≃ₜ Pants := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ (bijective_chart hφ))
      (hφ.1.comp_continuous continuous_subtype_val fun x => carrier_eq ▸ x.2)
    have hψ : ∀ z ∈ pants.carrier, ψ (lift z) = φ z := fun z hz => by
      show φ (lift z : ℂ) = φ z
      rw [val_lift hz]
    refine ⟨ψ, ?_, fun z hz => ?_, hs.trans (image_congr fun s hs => ?_)⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hφ.2.2.2.2.2 hp).resolve_left (notMem_empty _)
    · have e : φ =ᶠ[𝓝 z] ψ ∘ lift := Filter.mem_of_superset (pants.isOpen_inner.mem_nhds hz)
        fun w hw => (hψ w (pants.inner_subset_carrier hw)).symm
      exact (hφ.2.2.2.1 z (inner_eq ▸ hz)).congr e
    · rw [image_image]
      exact image_congr fun w hw => (hψ w ((seams_subset isPantsSeams_standardSeams hs).1 hw)).symm
  · rintro ⟨ψ, hm, hor, hs⟩ x hx
    have hopen : (ψ ∘ lift) '' openHoledDisc 2 pantsHoles = lift '' pants.inner := by
      rw [image_comp, ← inner_eq, image_interior]
    refine ⟨ψ ∘ lift, ⟨⟨ψ.continuous.comp_continuousOn (carrier_eq ▸ continuousOn_lift),
      fun z hz w hw e => injOn_lift (pants.inner_subset_carrier (inner_eq ▸ hz))
        (pants.inner_subset_carrier (inner_eq ▸ hw)) (ψ.injective e), ?_,
      fun z hz => hor z (inner_eq ▸ hz), fun C hC => ⟨?_, Or.inr ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hopen, hc]
      exact isCutComponent_lift
    · obtain ⟨k, rfl⟩ := circles_eq ▸ hC
      exact fun z hz w hw e => injOn_lift (pants.sphere_subset_carrier k hz)
        (pants.sphere_subset_carrier k hw) (ψ.injective e)
    · have hb : ψ '' (𝓡∂ 2).boundary Pants = (𝓡∂ 2).boundary Pants := by
        have h := image_interior ψ
        rw [lift_image pants.inner_subset_carrier] at h
        have hbc : (𝓡∂ 2).boundary Pants = (Subtype.val ⁻¹' pants.inner : Set Pants)ᶜ := by
          rw [boundary_eq]; ext p; simp
        rw [hbc, image_compl_eq ψ.bijective, h]
      obtain ⟨y, hy, e⟩ := isBoundaryCircle_lift hC
      refine ⟨ψ y, hb ▸ mem_image_of_mem ψ hy, ?_⟩
      rw [image_comp, e, ψ.image_connectedComponentIn hy, hb]
    · intro z hz
      rw [hP]
      exact Or.inr (hm (mem_image_of_mem ψ (by
        show (lift z : ℂ) ∈ vertices 2 pantsHoles
        rwa [val_lift (vertices_subset hz).1])))
    · rw [hopen, hall rfl, hs]
      exact image_congr fun s _ => (image_comp _ _ _).symm
    · rw [hopen, hc, sdiff_boundary] at *
      rw [lift_image pants.inner_subset_carrier]
      exact hx

open BordismPresentation

/-- Property. Three seams prefer no circle: whatever circle of a pair of pants is to be the first,
some standard chart with the same seams and the same pair of pants puts the first circle of the
standard pair of pants, its left hole, over it. -/
theorem every_circle_can_be_first {M : Marking X} {φ : ℂ → S} (hφ : M.IsStandardChart φ) {v : ℂ}
    (hv : v ∈ vertices 2 pantsHoles) :
    ∃ φ', M.IsStandardChart φ' ∧
      φ' '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles ∧
      φ' leftPoint = φ v := by
  obtain ⟨σ, h, hb, hl⟩ := FurtherTheory.DistinguishedCircle.exists_chart_first hφ hv
  exact ⟨φ ∘ σ, h, by rw [image_comp, hb.image_eq], congrArg φ hl⟩

/-- Property. Standard charts of one pair of pants differ by a turn only: lowest points and seams
are carried cyclically and no two of them are exchanged. -/
theorem charts_differ_cyclically [FiniteDimensional ℝ E] {M : Marking X} {φ φ' : ℂ → S}
    (hφ : M.IsStandardChart φ) (hφ' : M.IsStandardChart φ')
    (he : φ' '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles) :
    ∃ j : Fin 3, ∀ k, φ' (SeamOrientation.corner k) = φ (SeamOrientation.corner (k + j)) ∧
      φ' '' SeamOrientation.edge k = φ '' SeamOrientation.edge (k + j) := by
  obtain ⟨g, j, -, -, heq, -, -, hc, hs⟩ :=
    FurtherTheory.DistinguishedCircle.exists_cyclic_change hφ hφ' he
  refine ⟨j, fun k => ?_⟩
  have hsub : SeamOrientation.edge k ⊆ holedDisc 2 pantsHoles := fun z hz => by
    rcases BordismPresentation.PantsParity.triangle_subset
      (BordismPresentation.SeamOrientation.edge_subset k hz) with h | h
    · exact BordismPresentation.openHoledDisc_subset 2 _ h
    · exact carrier_eq.subset
        (vertices_subset (BordismPresentation.PantsParity.range_corner ▸ h)).1
  refine ⟨?_, ?_⟩
  · rw [← hc]
    exact (heq (carrier_eq.subset
      (vertices_subset (BordismPresentation.PantsParity.range_corner ▸ mem_range_self k)).1)).symm
  · rw [← image_congr fun z hz => heq (hsub hz), image_comp, hs]

/-- Property. The first circle orders the others: if the three circles of a pair of pants have
three points, two standard charts of it with one first point have the same second and third
point and the same seams between them. -/
theorem first_determines_order [FiniteDimensional ℝ E] {M : Marking X} {φ φ' : ℂ → S}
    (hφ : M.IsStandardChart φ) (hφ' : M.IsStandardChart φ')
    (he : φ' '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles)
    (hfirst : φ' leftPoint = φ leftPoint) (hinj : InjOn φ (vertices 2 pantsHoles)) :
    φ' rightPoint = φ rightPoint ∧ φ' outerPoint = φ outerPoint ∧
      ∀ s ∈ standardSeams, φ' '' s = φ '' s := by
  obtain ⟨h1, h2⟩ := FurtherTheory.DistinguishedCircle.eqOn_vertices_of_first hφ hφ' he hfirst hinj
  exact ⟨h1 (by simp [vertices_eq]), h1 (by simp [vertices_eq]), h2⟩

/-- Property. The marked graph is given back: the graph of a standard chart has the legs from the
middle of the triangle of seams to the three lowest points, the leg to the left hole marked.  Two
standard charts of one pair of pants with one first point have graphs that move into one another
with their ends on the circles held fast and the middle vertex common to the three legs. -/
theorem marked_graph_determined [FiniteDimensional ℝ E] {M : Marking X} {φ φ' : ℂ → S}
    (hφ : M.IsStandardChart φ) (hφ' : M.IsStandardChart φ')
    (he : φ' '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles)
    (hfirst : φ' leftPoint = φ leftPoint) (hinj : InjOn φ (vertices 2 pantsHoles)) :
    ∃ F : Fin 3 → unitInterval × unitInterval → S, ∀ k, Continuous (F k) ∧
      (∀ t : unitInterval, F k (0, t) =
        φ' (AffineMap.lineMap SeamOrientation.centre (SeamOrientation.corner k) (t : ℝ))) ∧
      (∀ t : unitInterval, F k (1, t) =
        φ (AffineMap.lineMap SeamOrientation.centre (SeamOrientation.corner k) (t : ℝ))) ∧
      (∀ s, F k (s, 1) = φ (SeamOrientation.corner k)) ∧
      ∀ s l, F k (s, 0) = F l (s, 0) := by
  obtain ⟨g, j, -, -, heq, -, hpos, hc, hs⟩ :=
    FurtherTheory.DistinguishedCircle.exists_cyclic_change hφ hφ' he
  have hv : ∀ k, SeamOrientation.corner k ∈ vertices 2 pantsHoles := fun k =>
    BordismPresentation.PantsParity.range_corner ▸ mem_range_self k
  have hj : j = 0 := by
    have h1 : φ (g (SeamOrientation.corner 0)) = φ (SeamOrientation.corner 0) :=
      (heq (carrier_eq.subset (vertices_subset (hv 0)).1)).trans hfirst
    rw [hc] at h1
    simpa using BordismPresentation.PantsParity.corner_injective (hinj (hv _) (hv _) h1)
  subst hj
  obtain ⟨F, hF⟩ := FurtherTheory.DistinguishedCircle.exists_graph_homotopy hpos
    (fun k => by simpa using hc k) (fun k => by simpa using hs k)
    BordismPresentation.SeamOrientation.centre_mem
  have htri : BordismPresentation.SeamOrientation.triangle ⊆ holedDisc 2 pantsHoles := fun z hz =>
    (BordismPresentation.PantsParity.triangle_subset hz).elim
      (fun h => BordismPresentation.openHoledDisc_subset 2 _ h)
      fun h => carrier_eq.subset
        (vertices_subset (BordismPresentation.PantsParity.range_corner ▸ h)).1
  refine ⟨fun k => φ ∘ F k, fun k => ?_⟩
  obtain ⟨hcont, hmem, h0, h1, he1, hz⟩ := hF k
  refine ⟨hφ.1.1.comp_continuous hcont fun p => htri (hmem p), fun t => ?_,
    fun t => congrArg φ (h1 t), fun s => congrArg φ (he1 s), fun s l => congrArg φ (hz s l)⟩
  refine (congrArg φ (h0 t)).trans (heq (htri ?_))
  have ht := h1 t ▸ hmem (1, t)
  exact ht

/-- Example. The one marking of the pair of pants without curves with the standard seams has
three standard charts with three different first points: the three marked edges all have this one
seam marking, and a turn of the marked edge does not change it. -/
theorem standardMarking_three_firsts :
    ∀ p ∈ ({leftPoint, rightPoint, outerPoint} : Set ℂ), ∃ φ,
      standardMarking.IsStandardChart φ ∧ φ leftPoint = lift p := by
  intro p hp
  obtain ⟨φ, h, -, hl⟩ := every_circle_can_be_first (M := standardMarking)
    ⟨isPieceChart_lift, seamsIn_lift Planar.isPantsSeams_standardSeams⟩ (v := p)
    (by rw [vertices_eq]; rcases hp with rfl | rfl | rfl <;> simp)
  exact ⟨φ, h, hl⟩

end Surface.MarkingSanity
