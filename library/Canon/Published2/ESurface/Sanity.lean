/-
Tests for automorphisms of extended surfaces and their action on markings.
-/
import Canon.Published2.ESurface
import Canon.Lemmas.Links2.PlaneChartOrientation
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Surface.Marking.Sanity

/-!
# Tests for automorphisms of extended surfaces

* Examples: homeomorphisms that fix the boundary are automorphisms; the standard pair of pants has
  automorphisms that carry any boundary circle to any other and keep the standard marking, and one
  that carries the standard marking to any other standard marking without curves.
* Non-examples: the reflection of the pair of pants exchanges two marked points but reverses
  orientation, and the half turn preserves orientation but moves marked points.
* Properties: the image of a marking agrees with the image under a homeomorphism fixing the
  boundary; markings that are isotopic with the boundary fixed are isotopic; the action on markings
  is not trivial, as a twist along a boundary circle moves classes.
-/

namespace Published2.ESurface

open scoped Manifold ContDiff Topology ComplexConjugate
open Metric Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : Surface.ESurface I S}

/-- Example. Orientation-preserving homeomorphisms that fix the boundary are automorphisms. -/
theorem homeoGroup_le : Surface.homeoGroup X.orientation (∅ : Set S) ≤ automorphismGroup X :=
  fun h hh => by
    have hfix : ∀ A : Set S, A ⊆ I.boundary S → h '' A = A := fun A hA =>
      (image_congr fun x hx => hh.2.1 x (hA hx)).trans (image_id' A)
    exact ⟨hh.1, hfix _ subset_rfl, hfix _ X.markedPoints_subset⟩

/-- Property. For homeomorphisms that fix the boundary the image of a marking is the known one. -/
theorem mapMarking_eq_imageMarking (h : Surface.homeoGroup X.orientation (∅ : Set S))
    (M : Surface.Marking X) :
    mapMarking ⟨h, homeoGroup_le h.2⟩ M = BordismPresentation.imageMarking h M :=
  eq_of_isImage (isImage_mapMarking _ M) (BordismPresentation.isImage_imageMarking h M)

/-- Property. Two automorphisms are the same in the mapping class group exactly when an isotopy
through automorphisms joins them. -/
theorem mk_eq_mk_iff {h k : automorphismGroup X} :
    (QuotientGroup.mk h : MappingClassGroup X) = QuotientGroup.mk k ↔
      Homeomorph.IsotopicThrough (automorphismGroup X) h k :=
  Homeomorph.mk_eq_mk_iff_isotopicThrough

/-- Property. Markings joined by an isotopy that fixes the boundary pointwise are the same modulo
isotopy: the classes of `Surface.MarkingClass` map onto those of the extended surface. -/
theorem toClass_eq_toClass {M M' : Surface.Marking X} (e : M.toClass = M'.toClass) :
    toClass M = toClass M' := by
  have := X.t2Space
  obtain ⟨⟨g, hg⟩, hi, hM⟩ := (Quotient.exact e : Surface.Marking.Isotopic M M')
  obtain ⟨P, h0, h1, hP⟩ :=
    Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hi).symm
  choose k hk hkP using hP
  have hk0 : k 0 = 1 := Homeomorph.ext fun x => (hkP 0 x).trans (h0 x)
  have hmem : ∀ t, k t ∈ automorphismGroup X := fun t => homeoGroup_le (X := X)
    (Surface.mem_homeoGroup_of_isotopy (F := k)
      (by convert P.continuous using 1; exact funext fun p => hkP p.1 p.2) hk0 hk t)
  have hk1 : k 1 = g := Homeomorph.ext fun x => (hkP 1 x).trans (h1 x)
  refine Quotient.sound ⟨⟨g, hk1 ▸ hmem 1⟩, Homeomorph.mem_isotopicToOne.2 (.symm ?_),
    eq_of_isImage (isImage_mapMarking _ M) hM⟩
  exact Homeomorph.isotopicThrough_iff.2 ⟨P, h0, h1, fun t => ⟨k t, hmem t, hkP t⟩⟩

/-- Property. The image of a marking has as many curves as the marking. -/
theorem ncard_curves_mapMarking (h : automorphismGroup X) (M : Surface.Marking X) :
    (mapMarking h M).curves.ncard = M.curves.ncard :=
  Set.ncard_image_of_injective _ (Set.image_injective.2 (h : S ≃ₜ S).injective)

end General

open Surface.PantsModel Surface.Planar

/-- A marking of the pair of pants without curves has no points, and its seams meet the interior. -/
private theorem seamsIn_eq {M : Surface.Marking eSurface} (hM : M.curves = ∅) {U : Set Pants}
    (hU : U = lift '' pants.inner) : M.points = ∅ ∧ Surface.seamsIn M.seams U = M.seams := by
  refine ⟨?_, subset_antisymm (fun _ hA => hA.1) fun A hA => ⟨hA, ?_⟩⟩
  · have hp := M.points_subset
    rw [hM, sUnion_empty] at hp
    exact subset_empty_iff.1 hp
  · have hm := M.seam_meets A hA
    rwa [hM, sdiff_boundary, ← lift_image pants.inner_subset_carrier, ← hU] at hm

/-- The interior points of the pair of pants. -/
private theorem isInteriorPoint_iff {x : Pants} :
    (𝓡∂ 2).IsInteriorPoint x ↔ (x : ℂ) ∈ pants.inner := by
  have hb : x ∈ (𝓡∂ 2).boundary Pants ↔ (x : ℂ) ∈ pants.carrier \ pants.inner := by
    rw [boundary_eq]
    rfl
  rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
  exact (not_congr hb).trans ⟨fun h => by_contra fun h' => h ⟨x.2, h'⟩, fun h h' => h'.2 h⟩

/-- A chart of the standard pair of pants without curves is an automorphism. -/
private theorem exists_automorphism {φ : ℂ → Pants}
    (hφ : Surface.IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles φ) :
    ∃ h : automorphismGroup eSurface, ∀ z ∈ pants.carrier, (h : Pants ≃ₜ Pants) (lift z) = φ z := by
  have := pants.compactSpace (by simp [pants])
  let ψ : Pants ≃ₜ Pants := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (Surface.MarkingSanity.bijective_chart hφ))
    (hφ.1.comp_continuous continuous_subtype_val fun x => carrier_eq ▸ x.2)
  have hψ : ∀ z ∈ pants.carrier, ψ (lift z) = φ z := fun z hz => by
    show φ (lift z : ℂ) = φ z
    rw [val_lift hz]
  refine ⟨⟨ψ, ?_, ?_, ?_⟩, hψ⟩
  · refine Surface.homeomorphPreserves_of_preservesOrientationAt fun x hx => ?_
    have hx' := isInteriorPoint_iff.1 hx
    refine ⟨lift, Subtype.val, lift_val x, preservesOrientationAt_lift hx', ?_,
      .of_forall fun y => ⟨continuous_subtype_val.continuousAt, lift_val y⟩⟩
    refine (hφ.2.2.2.1 x (inner_eq ▸ hx')).congr ?_
    filter_upwards [pants.isOpen_inner.mem_nhds hx'] with w hw
    exact (hψ w (pants.inner_subset_carrier hw)).symm
  · have h := Surface.MarkingSanity.image_interior ψ
    rw [lift_image pants.inner_subset_carrier] at h
    have hb : (𝓡∂ 2).boundary Pants = (Subtype.val ⁻¹' pants.inner : Set Pants)ᶜ := by
      rw [boundary_eq]
      ext p
      simp
    show ψ '' (𝓡∂ 2).boundary Pants = _
    rw [hb, image_compl_eq ψ.bijective, h]
  · have hv : eSurface.markedPoints = lift '' vertices 2 pantsHoles :=
      (lift_image fun z hz => (vertices_subset hz).1).symm
    have hfin : eSurface.markedPoints.Finite := by
      rw [hv, vertices_eq]
      exact (toFinite _).image _
    refine Set.eq_of_subset_of_ncard_le ?_ (Set.ncard_image_of_injective _ ψ.injective).ge hfin
    rw [hv]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [← hv, hψ z (vertices_subset hz).1]
    exact (hφ.2.2.2.2.2 hz).resolve_left (notMem_empty _)

open Surface.MarkingSanity

/-- A standard chart of a marking without curves is an automorphism from the standard marking. -/
private theorem exists_mapMarking_eq_of_chart {M : Surface.Marking eSurface} (hM : M.curves = ∅)
    {φ : ℂ → Pants} (hφ : M.IsStandardChart φ) :
    ∃ h : automorphismGroup eSurface, mapMarking h standardMarking = M ∧
      ∀ z ∈ pants.carrier, (h : Pants ≃ₜ Pants) (lift z) = φ z := by
  obtain ⟨hc, hs⟩ := hφ
  rw [hM] at hc
  obtain ⟨hp, hseams⟩ := seamsIn_eq hM (eq_of_isCutComponent hc.2.2.1)
  rw [hp] at hc
  obtain ⟨h, hh⟩ := exists_automorphism hc
  refine ⟨h, Surface.Marking.ext ((image_empty _).trans hM.symm) ((image_empty _).trans hp.symm) ?_,
    hh⟩
  refine Eq.trans ?_ (hs.symm.trans hseams)
  refine (image_image _ _ _).trans (image_congr fun s hs' => ?_)
  refine (image_image _ _ _).trans (image_congr fun z hz => ?_)
  exact hh z ((seams_subset isPantsSeams_standardSeams hs').1 hz)

/-- Example. The automorphisms of the standard pair of pants carry its standard marking to every
standard marking without curves. -/
theorem exists_mapMarking_eq {M : Surface.Marking eSurface} (hM : M.curves = ∅)
    (hs : M.IsStandard) : ∃ h : automorphismGroup eSurface, mapMarking h standardMarking = M := by
  have h0 : (0 : ℂ) ∈ pants.inner := by
    simp [Surface.CircleDomain.inner, Surface.CircleDomain.defining, pants, Fin.forall_fin_succ]
    norm_num
  obtain ⟨φ, hφ, -⟩ := hs (lift 0) (by
    rw [hM, sdiff_boundary, mem_preimage, val_lift (pants.inner_subset_carrier h0)]
    exact h0)
  obtain ⟨h, hh, -⟩ := exists_mapMarking_eq_of_chart hM hφ
  exact ⟨h, hh⟩

/-- Example. Boundary circles may be permuted: some automorphism of the standard pair of pants keeps
the standard marking and carries the marked point of the left hole to any given marked point. -/
theorem exists_mapMarking_eq_self {v : ℂ} (hv : v ∈ vertices 2 pantsHoles) :
    ∃ h : automorphismGroup eSurface, mapMarking h standardMarking = standardMarking ∧
      (h : Pants ≃ₜ Pants) (lift leftPoint) = lift v := by
  obtain ⟨φ, hφ, -, hl⟩ := every_circle_can_be_first (M := standardMarking)
    ⟨isPieceChart_lift, seamsIn_lift isPantsSeams_standardSeams⟩ hv
  obtain ⟨h, hh, hz⟩ := exists_mapMarking_eq_of_chart rfl hφ
  exact ⟨h, hh, (hz _ (vertices_subset (by simp [vertices_eq])).1).trans hl⟩

/-- Example. The boundary circles of the pair of pants are permuted transitively. -/
theorem exists_apply_eq {v : ℂ} (hv : v ∈ vertices 2 pantsHoles) :
    ∃ h : automorphismGroup eSurface, (h : Pants ≃ₜ Pants) (lift leftPoint) = lift v := by
  obtain ⟨h, -, hh⟩ := exists_mapMarking_eq_self hv
  exact ⟨h, hh⟩

/-- The marked points of the pair of pants are the lowest points of its circles. -/
private theorem mem_markedPoints {x : Pants} : x ∈ eSurface.markedPoints ↔
    (x : ℂ) = outerPoint ∨ (x : ℂ) = leftPoint ∨ (x : ℂ) = rightPoint := by
  show (x : ℂ) ∈ vertices 2 pantsHoles ↔ _
  rw [vertices_eq]
  rfl

/-- An automorphism isotopic to the identity is joined to it by an isotopy that keeps the marked
points of the pair of pants. -/
private theorem exists_isotopy {k : automorphismGroup eSurface}
    (hk : k ∈ Homeomorph.isotopicToOne (automorphismGroup eSurface)) :
    ∃ P : C(unitInterval × Pants, Pants), (∀ x, P (0, x) = x) ∧
      (∀ x, P (1, x) = (k : Pants ≃ₜ Pants) x) ∧
        ∀ t, ∀ x ∈ eSurface.markedPoints, P (t, x) = x := by
  obtain ⟨P, h0, h1, hP⟩ :=
    Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hk).symm
  refine ⟨P, h0, h1, fun t x hx => ?_⟩
  have hfin : eSurface.markedPoints.Finite := by
    refine Finite.of_finite_image ((toFinite {outerPoint, leftPoint, rightPoint}).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨y, hy, rfl⟩
    exact vertices_eq.subset hy
  have hm : ∀ t, P (t, x) ∈ eSurface.markedPoints := fun t => by
    obtain ⟨j, hj, hjP⟩ := hP t
    exact hjP x ▸ hj.2.2.subset (mem_image_of_mem j hx)
  have hr : (range fun t => P (t, x)).Subsingleton :=
    hfin.countable.isTotallyDisconnected _ (range_subset_iff.2 hm)
      (isPreconnected_range (by fun_prop))
  exact (hr (mem_range_self t) (mem_range_self 0)).trans (h0 x)

open BordismPresentation.TwistShift in
/-- Isotopies that keep the two marked points do not turn the seam between them. -/
private theorem isShift_zero {k : Pants ≃ₜ Pants} {P : C(unitInterval × Pants, Pants)}
    (h0 : ∀ x, P (0, x) = x) (h1 : ∀ x, P (1, x) = k x)
    (hl : ∀ t, P (t, lift leftPoint) = lift leftPoint)
    (ho : ∀ t, P (t, lift outerPoint) = lift outerPoint) : IsShift k 0 := by
  let H : C(unitInterval × Pants, Circle) :=
    ⟨fun p => Jordan.dir ((P p : ℂ) + 1) / Jordan.dir ((p.2 : ℂ) + 1),
      (Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun _ => add_one_ne_zero _).div'
        (Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun _ => add_one_ne_zero _)⟩
  have H0 : ∀ x, H (0, x) = Circle.exp ((0 : C(Pants, ℝ)) x) := fun x => by simp [H, h0]
  let L := Circle.isCoveringMap_exp.liftHomotopy H 0 H0
  have hL : ∀ p, Circle.exp (L p) = H p :=
    fun p => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H 0 H0) p
  have hend : ∀ x, (∀ t, P (t, x) = x) → L (1, x) = 0 := fun x hx =>
    (Circle.isCoveringMap_exp.const_of_comp (g := fun t => L (t, x)) (by fun_prop)
      (fun t t' => by simp [hL, H, hx]) 1 0).trans
        (Circle.isCoveringMap_exp.liftHomotopy_zero H 0 H0 _)
  exact ⟨⟨fun x => L (1, x), by fun_prop⟩, fun x => by simp [hL, H, h1],
    by simp [hend _ hl, hend _ ho]⟩

open BordismPresentation.TwistShift in
/-- Two homeomorphisms that keep the marked points and carry the standard seams to the same sets
turn the seam from the left hole to the outer circle equally often. -/
private theorem shift_eq_zero {g k : Pants ≃ₜ Pants} {v : ℝ}
    (hg : ∀ x ∈ eSurface.markedPoints, g x = x) (hk : ∀ x ∈ eSurface.markedPoints, k x = x)
    (e : (fun A => k '' A) '' standardMarking.seams = (fun A => g '' A) '' standardMarking.seams)
    (hk0 : IsShift k 0) (hv : IsShift g v) : v = 0 := by
  have hseam : segment ℝ leftPoint outerPoint ∈ standardSeams := by simp [standardSeams]
  have hsub := (seams_subset isPantsSeams_standardSeams hseam).1
  let A : Set Pants := lift '' segment ℝ leftPoint outerPoint
  have hml : lift leftPoint ∈ eSurface.markedPoints :=
    mem_markedPoints.2 (.inr (.inl (val_lift (vertices_subset (by simp [vertices_eq])).1)))
  have hmo : lift outerPoint ∈ eSurface.markedPoints :=
    mem_markedPoints.2 (.inl (val_lift (vertices_subset (by simp [vertices_eq])).1))
  have hl : lift leftPoint ∈ A := mem_image_of_mem _ (left_mem_segment ℝ _ _)
  have ho : lift outerPoint ∈ A := mem_image_of_mem _ (right_mem_segment ℝ _ _)
  obtain ⟨_, ⟨s, hs, rfl⟩, hsA⟩ := e.subset (mem_image_of_mem _ (mem_image_of_mem _ hseam))
  have hend : ∀ u ∈ eSurface.markedPoints, u ∈ A → u ∈ lift '' s := fun u hu huA => by
    obtain ⟨x, hx, hxu⟩ := hsA.symm.subset (mem_image_of_mem k huA)
    rwa [← g.injective (hxu.trans ((hk u hu).trans (hg u hu).symm))]
  have hsA' : lift '' s = A := by
    have hssub := (seams_subset isPantsSeams_standardSeams hs).1
    obtain ⟨z, hz, hzl⟩ := hend _ hml hl
    obtain ⟨w, hw, hwo⟩ := hend _ hmo ho
    rw [injOn_lift (hssub hz) (vertices_subset (by simp [vertices_eq])).1 hzl] at hz
    rw [injOn_lift (hssub hw) (vertices_subset (by simp [vertices_eq])).1 hwo] at hw
    simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · obtain ⟨a, b, ha, hb, hab, e⟩ := hw
      have := congrArg Complex.im e
      simp [leftPoint, rightPoint, outerPoint] at this
      linarith
    · rfl
    · obtain ⟨a, b, ha, hb, hab, e⟩ := hz
      have := congrArg Complex.re e
      simp [leftPoint, rightPoint, outerPoint] at this
      linarith
  change g '' (lift '' s) = k '' A at hsA
  rw [hsA'] at hsA
  obtain ⟨G, hG, rfl⟩ := hv
  have hmaps : ∀ x ∈ A, g.symm (k x) ∈ A := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hsA.symm.subset (mem_image_of_mem k hx)
    rwa [← hyx, g.symm_apply_apply]
  have hlow : ∀ x ∈ A, ((x : ℂ) + 1).im < 0 := by
    rintro _ ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    rw [val_lift (hsub ⟨a, b, ha, hb, hab, rfl⟩)]
    simp [leftPoint, outerPoint]
    linarith
  have harg : ∀ x ∈ A, ContinuousAt (fun y : Pants => Complex.arg ((y : ℂ) + 1)) x :=
    fun x hx => ContinuousAt.comp (g := Complex.arg)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (hlow x hx).ne)))
      (continuous_subtype_val.add continuous_const).continuousAt
  have h := hk0.eq_of_continuousOn ((convex_segment leftPoint outerPoint).isPreconnected.image lift
    (continuousOn_lift.mono hsub)) hl ho (Φ := fun x => G (g.symm (k x)) +
      (Complex.arg ((g.symm (k x) : ℂ) + 1) - Complex.arg ((x : ℂ) + 1)))
    (fun x hx => (((G.continuous.comp (g.symm.continuous.comp k.continuous)).continuousAt).add
      ((ContinuousAt.comp (f := fun x => g.symm (k x)) (harg _ (hmaps x hx))
        (g.symm.continuous.comp k.continuous).continuousAt).sub (harg x hx))).continuousWithinAt)
    fun x _ => by
      rw [Circle.exp_add, Circle.exp_sub, hG, exp_arg (add_one_ne_zero _),
        exp_arg (add_one_ne_zero _), g.apply_symm_apply, div_mul_div_cancel]
  have hfix : ∀ u ∈ eSurface.markedPoints, g.symm (k u) = u := fun u hu => by
    rw [hk u hu, g.symm_apply_eq, hg u hu]
  simp only [hfix _ hml, hfix _ hmo, sub_self, add_zero] at h
  exact h.symm

open BordismPresentation.TwistShift in
/-- Example. A twist along a boundary circle fixes the boundary but moves the class of the standard
marking: its class in the mapping class group acts, and is not trivial. -/
theorem exists_markingAction_ne_one :
    ∃ h : automorphismGroup eSurface, (∀ x ∈ (𝓡∂ 2).boundary Pants, (h : Pants ≃ₜ Pants) x = x) ∧
      markingAction eSurface (QuotientGroup.mk h) ≠ 1 := by
  obtain ⟨g, -, hform⟩ := Surface.TwistMoveWitness.exists_twist_turn
  let h : automorphismGroup eSurface := ⟨g, homeoGroup_le g.2⟩
  refine ⟨h, g.2.2.1, fun e => ?_⟩
  obtain ⟨k, hk, hkM⟩ := Quotient.exact (DFunLike.congr_fun e (toClass standardMarking)).symm
  obtain ⟨P, h0, h1, hP⟩ := exists_isotopy hk
  have hml : lift leftPoint ∈ eSurface.markedPoints :=
    mem_markedPoints.2 (.inr (.inl (val_lift (vertices_subset (by simp [vertices_eq])).1)))
  have hmo : lift outerPoint ∈ eSurface.markedPoints :=
    mem_markedPoints.2 (.inl (val_lift (vertices_subset (by simp [vertices_eq])).1))
  have hv := shift_eq_zero (fun x hx => g.2.2.1 x (eSurface.markedPoints_subset hx))
    (fun x hx => (h1 x).symm.trans (hP 1 x hx)) (congrArg Surface.Marking.seams hkM)
    (isShift_zero h0 h1 (fun t => hP t _ hml) fun t => hP t _ hmo) (isShift_of_turn hform).2
  linarith [Real.pi_pos]

/-- The pair of pants in coordinates. -/
private theorem mem_carrier {z : ℂ} :
    z ∈ pants.carrier ↔ ‖z‖ ≤ 2 ∧ 1 / 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 1‖ := by
  rw [carrier_eq]
  simp [holedDisc, pantsHoles, dist_eq_norm]

/-- The half turn of the plane preserves orientation. -/
private theorem isOrientationPreservingAt_neg {z : ℂ} (hz : ‖z‖ < 2) :
    IsOrientationPreservingAt (fun w : ℂ => -w) z := by
  refine (isOrientationPreservingAt_turn 0 Real.pi 2 3 z).congr ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
  rw [turn_of_le (by norm_num) (by simpa using (mem_ball_zero_iff.1 hw).le), Complex.exp_pi_mul_I]
  ring

/-- The half turn exchanges the distances to the centres of the holes. -/
private theorem norm_neg_add_one (z : ℂ) : ‖-z + 1‖ = ‖z - 1‖ ∧ ‖-z - 1‖ = ‖z + 1‖ :=
  ⟨by rw [← norm_neg]; ring_nf, by rw [← norm_neg]; ring_nf⟩

/-- The half turn of the standard pair of pants. -/
private noncomputable def halfTurn : Pants ≃ₜ Pants :=
  (Homeomorph.neg ℂ).subtype fun z => by
    show z ∈ pants.carrier ↔ -z ∈ pants.carrier
    rw [mem_carrier, mem_carrier, norm_neg, (norm_neg_add_one z).1, (norm_neg_add_one z).2]
    tauto

/-- The reflection of the standard pair of pants that exchanges the holes. -/
private noncomputable def reflection : Pants ≃ₜ Pants :=
  (Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)).subtype fun z => by
    have h1 : ‖conj z - 1‖ = ‖z - 1‖ := by rw [← Complex.norm_conj]; simp
    have h2 : ‖conj z + 1‖ = ‖z + 1‖ := by rw [← Complex.norm_conj]; simp
    show z ∈ pants.carrier ↔ -conj z ∈ pants.carrier
    rw [mem_carrier, mem_carrier, norm_neg, Complex.norm_conj, (norm_neg_add_one _).1,
      (norm_neg_add_one _).2, h1, h2]
    tauto

/-- Non-example. An orientation-preserving homeomorphism may move the marked points: the half turn
of the standard pair of pants does. -/
theorem exists_notMem_of_preserves : ∃ f : Pants ≃ₜ Pants,
    eSurface.orientation.HomeomorphPreserves eSurface.orientation f ∧
      f ∉ automorphismGroup eSurface := by
  refine ⟨halfTurn, Surface.homeomorphPreserves_of_preservesOrientationAt fun x hx => ?_,
    fun h => ?_⟩
  · have hx' := isInteriorPoint_iff.1 hx
    have hneg : ∀ z ∈ pants.inner, -z ∈ pants.inner := fun z hz => by
      rw [inner_eq, mem_openHoledDisc_pants] at hz ⊢
      rw [norm_neg, (norm_neg_add_one z).1, (norm_neg_add_one z).2]
      tauto
    refine ⟨lift, Subtype.val, lift_val x, preservesOrientationAt_lift hx', ?_,
      .of_forall fun y => ⟨continuous_subtype_val.continuousAt, lift_val y⟩⟩
    have h2 : ‖(x : ℂ)‖ < 2 := (mem_openHoledDisc_pants.1 (inner_eq ▸ hx')).1
    refine ((preservesOrientationAt_lift (hneg _ hx')).comp_right
      (isOrientationPreservingAt_neg h2)).congr ?_
    filter_upwards [pants.isOpen_inner.mem_nhds hx'] with w hw
    refine Subtype.ext ((val_lift (pants.inner_subset_carrier (hneg w hw))).trans ?_)
    exact congrArg Neg.neg (val_lift (pants.inner_subset_carrier hw)).symm
  · have hm : lift outerPoint ∈ eSurface.markedPoints :=
      mem_markedPoints.2 (.inl (val_lift (vertices_subset (by simp [vertices_eq])).1))
    have h1 := h.2.2.subset (mem_image_of_mem halfTurn hm)
    have h2 : (halfTurn (lift outerPoint) : ℂ) = -outerPoint :=
      congrArg Neg.neg (val_lift (vertices_subset (by simp [vertices_eq])).1)
    rw [mem_markedPoints, h2] at h1
    rcases h1 with h1 | h1 | h1 <;> have h3 := congrArg Complex.im h1 <;>
      norm_num [outerPoint, leftPoint, rightPoint] at h3

/-- Non-example. A homeomorphism that keeps the set of marked points may reverse orientation: the
reflection of the standard pair of pants does. -/
theorem exists_notMem_of_markedPoints : ∃ f : Pants ≃ₜ Pants,
    f '' eSurface.markedPoints = eSurface.markedPoints ∧ f ∉ automorphismGroup eSurface := by
  refine ⟨reflection, ?_, fun h => ?_⟩
  · have hf : ∀ x : Pants, (reflection x : ℂ) = -conj (x : ℂ) := fun x => rfl
    have hm : ∀ x ∈ eSurface.markedPoints, reflection x ∈ eSurface.markedPoints := fun x hx => by
      rw [mem_markedPoints] at hx ⊢
      rw [hf]
      have h2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
      rcases hx with hx | hx | hx <;> rw [hx]
      · exact .inl (by simp [outerPoint, h2])
      · exact .inr (.inr (by simp [leftPoint, rightPoint, h2]; ring))
      · exact .inr (.inl (by simp [leftPoint, rightPoint, h2]; ring))
    refine subset_antisymm (image_subset_iff.2 hm) fun x hx => ⟨reflection x, hm x hx, ?_⟩
    exact Subtype.ext (by simp [hf])
  · have h0 : (0 : ℂ) ∈ pants.inner := by
      rw [inner_eq, mem_openHoledDisc_pants]
      norm_num
    have hl := preservesOrientationAt_lift h0
    have h1 := BordismPresentation.PreservesOrientationAt.comp_homeomorph_interior hl
      (continuousOn_lift.continuousAt (Filter.mem_of_superset (pants.isOpen_inner.mem_nhds h0)
        pants.inner_subset_carrier))
      (isInteriorPoint_iff.2 (by rwa [val_lift (pants.inner_subset_carrier h0)])) h.1
    have h2 := (show Surface.PreservesOrientationAt eSurface.orientation lift (-0) by
      rwa [neg_zero]).comp_right (isOrientationPreservingAt_neg (z := 0) (by simp))
    refine BordismPresentation.not_preservesOrientationAt_conj h2 ?_
    rw [map_zero]
    refine h1.congr ?_
    filter_upwards [pants.isOpen_inner.mem_nhds h0] with w hw
    have hw' := pants.inner_subset_carrier hw
    refine Subtype.ext (Eq.trans ?_ (val_lift ?_).symm)
    · exact congrArg (fun z => -conj z) (val_lift hw')
    · have h := (reflection ⟨w, hw'⟩).2
      exact h

end Published2.ESurface
